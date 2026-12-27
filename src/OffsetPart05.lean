import OffsetRules
set_option autoImplicit false
set_option maxHeartbeats 80000000
set_option maxRecDepth 8192
namespace WildCycles.Offset
variable (G : Game 12)

theorem b910_103 (r0_2 : G.red 0 2) (r4_6 : G.red 4 6) (b1_5 : G.blue 1 5) (b3_7 : G.blue 3 7) (r8_10 : G.red 8 10) (r0_9 : G.red 0 9) (b5_11 : G.blue 5 11) (b7_11 : G.blue 7 11) (r2_9 : G.red 2 9) (b1_7 : G.blue 1 7) (r2_4 : G.red 2 4) (b7_10 : G.blue 7 10) (b6_11 : G.blue 6 11) (r3_9 : G.red 3 9) (b5_10 : G.blue 5 10) (r0_4 : G.red 0 4) (b1_11 : G.blue 1 11) (r6_9 : G.red 6 9) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e35 G with r3_11|b3_11
  · exact Or.inl (fast9 76373243277825 0 2 3 11 10 8 9 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_6 G r6_9) (r6_4 G r4_6) (r4_0 G r0_4))
  · rcases e24 G with r2_8|b2_8
    · rcases e43 G with r5_7|b5_7
      · rcases e16 G with r1_8|b1_8
        · exact Or.inl (fast9 633380078625 0 1 8 2 4 5 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) r2_4 (r4_5 G) r5_7 (r7_6 G) r6_9 (r9_0 G r0_9))
        · rcases e11 G with r1_3|b1_3
          · exact Or.inl (fast9 620495189025 0 1 3 2 4 5 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_4 (r4_5 G) r5_7 (r7_6 G) r6_9 (r9_0 G r0_9))
          · rcases e22 G with r2_6|b2_6
            · rcases e41 G with r4_11|b4_11
              · exact Or.inl (fast9 113903376072960 2 6 7 5 4 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_6 (r6_7 G) (r7_5 G r5_7) (r5_4 G) r4_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9))
              · rcases e6 G with r0_8|b0_8
                · exact Or.inl (fast9 589571454465 0 4 5 7 6 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) r5_7 (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_9 (r9_8 G) (r8_0 G r0_8))
                · rcases e39 G with r4_9|b4_9
                  · rcases e45 G with r5_9|b5_9
                    · rcases e18 G with r1_10|b1_10
                      · exact Or.inl (fast9 3796760093985 0 1 10 8 2 3 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_2 G r2_8) (r2_3 G) r3_9 (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
                      · rcases e9 G with r0_11|b0_11
                        · exact Or.inl (fast9 167568204890625 0 2 6 4 5 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_6 (r6_4 G r4_6) (r4_5 G) r5_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                        · rcases e26 G with r2_10|b2_10
                          · exact Or.inl (fast9 3661300826625 0 2 10 8 9 6 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_10 (r10_8 G r8_10) (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_5 G r5_7) (r5_4 G) (r4_0 G r0_4))
                          · rcases e59 G with r9_11|b9_11
                            · exact Or.inl (fast9 132393527804160 2 4 5 7 6 9 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_4 (r4_5 G) r5_7 (r7_6 G) r6_9 r9_11 (r11_10 G) (r10_8 G r8_10) (r8_2 G r2_8))
                            · exact Or.inr (fast10 146896478221345 0 1 3 2 10 5 4 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_10 (b10_5 G b5_10) (b5_4 G) b4_11 (b11_9 G b9_11) (b9_8 G) (b8_0 G b0_8))
                    · exact Or.inr (fast10 106215707717665 0 1 3 7 6 11 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_7 (b7_6 G) b6_11 (b11_4 G b4_11) (b4_5 G) b5_9 (b9_8 G) (b8_0 G b0_8))
                  · exact Or.inr (fast10 106215706734625 0 1 3 7 6 11 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_7 (b7_6 G) b6_11 (b11_5 G b5_11) (b5_4 G) b4_9 (b9_8 G) (b8_0 G b0_8))
            · rcases e39 G with r4_9|b4_9
              · rcases e6 G with r0_8|b0_8
                · exact Or.inl (fast9 452132501505 0 4 5 7 6 9 3 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) r5_7 (r7_6 G) r6_9 (r9_3 G r3_9) (r3_2 G) r2_8 (r8_0 G r0_8))
                · rcases e44 G with r5_8|b5_8
                  · exact Or.inl (fast9 298372903425 0 2 3 9 8 5 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_9 (r9_8 G) (r8_5 G r5_8) r5_7 (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
                  · exact Or.inr (fast10 148478723372065 0 1 3 2 6 7 10 11 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_6 (b6_7 G) b7_10 (b10_11 G) (b11_5 G b5_11) b5_8 (b8_0 G b0_8))
              · exact Or.inr (fast10 7259911889680 1 3 2 6 7 10 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_6 (b6_7 G) b7_10 (b10_5 G b5_10) (b5_4 G) b4_9 (b9_8 G) (b8_1 G b1_8))
      · rcases e41 G with r4_11|b4_11
        · rcases e18 G with r1_10|b1_10
          · exact Or.inl (fast9 74148416424225 0 1 10 11 4 6 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_4 G r4_11) r4_6 r6_9 (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
          · rcases e11 G with r1_3|b1_3
            · exact Or.inl (fast9 113902533030945 0 1 3 2 4 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_4 r4_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
            · rcases e23 G with r2_7|b2_7
              · exact Or.inl (fast9 113903405433345 0 2 7 6 4 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_7 (r7_6 G) (r6_4 G r4_6) r4_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
              · rcases e4 G with r0_6|b0_6
                · exact Or.inl (fast9 130038876353025 0 2 3 9 8 10 11 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_9 (r9_8 G) r8_10 (r10_11 G) (r11_4 G r4_11) r4_6 (r6_0 G r0_6))
                · rcases e12 G with r1_4|b1_4
                  · exact Or.inl (fast9 76510547642145 0 1 4 11 10 8 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_11 (r11_10 G) (r10_8 G r8_10) (r8_2 G r2_8) (r2_3 G) r3_9 (r9_0 G r0_9))
                  · exact Or.inr (fast10 111053262518305 0 1 4 5 10 11 3 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_7 (b7_6 G) (b6_0 G b0_6))
        · rcases e10 G with r1_2|b1_2
          · rcases e52 G with r7_8|b7_8
            · exact Or.inl (fast9 371381060385 0 1 2 3 9 8 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
            · rcases e8 G with r0_10|b0_10
              · rcases e29 G with r3_5|b3_5
                · exact Or.inl (fast9 10411006255905 0 1 2 4 5 3 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_4 (r4_5 G) (r5_3 G r3_5) r3_9 (r9_8 G) r8_10 (r10_0 G r0_10))
                · rcases e22 G with r2_6|b2_6
                  · rcases e1 G with r0_3|b0_3
                    · rcases e44 G with r5_8|b5_8
                      · exact Or.inl (fast9 579894350625 0 1 2 6 4 5 8 9 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_6 (r6_4 G r4_6) (r4_5 G) r5_8 (r8_9 G) (r9_3 G r3_9) (r3_0 G r0_3))
                      · rcases e27 G with r2_11|b2_11
                        · exact Or.inl (fast9 76373243265825 0 1 2 11 10 8 9 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_6 G r6_9) (r6_4 G r4_6) (r4_0 G r0_4))
                        · rcases e53 G with r7_9|b7_9
                          · exact Or.inl (fast9 10412695487265 0 1 2 4 6 7 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_4 r4_6 (r6_7 G) r7_9 (r9_8 G) r8_10 (r10_0 G r0_10))
                          · rcases e11 G with r1_3|b1_3
                            · exact Or.inl (fast9 10411101729825 0 1 3 2 4 6 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_4 r4_6 r6_9 (r9_8 G) r8_10 (r10_0 G r0_10))
                            · rcases e3 G with r0_5|b0_5
                              · exact Or.inl (fast9 10411070153985 0 5 4 6 2 3 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) r4_6 (r6_2 G r2_6) (r2_3 G) r3_9 (r9_8 G) r8_10 (r10_0 G r0_10))
                              · exact Or.inr (fast10 88551330952225 0 1 3 2 11 6 7 9 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_11 (b11_6 G b6_11) (b6_7 G) b7_9 (b9_8 G) (b8_5 G b5_8) (b5_0 G b0_5))
                    · rcases e45 G with r5_9|b5_9
                      · exact Or.inl (fast9 10411074454305 0 1 2 6 4 5 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_6 (r6_4 G r4_6) (r4_5 G) r5_9 (r9_8 G) r8_10 (r10_0 G r0_10))
                      · rcases e27 G with r2_11|b2_11
                        · exact Or.inl (fast9 76373243265825 0 1 2 11 10 8 9 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_6 G r6_9) (r6_4 G r4_6) (r4_0 G r0_4))
                        · exact Or.inr (fast10 141035572341025 0 1 5 9 8 7 6 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) b6_11 (b11_2 G b2_11) (b2_3 G) (b3_0 G b0_3))
                  · rcases e59 G with r9_11|b9_11
                    · rcases e44 G with r5_8|b5_8
                      · exact Or.inl (fast9 151139904652065 0 1 2 4 5 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_4 (r4_5 G) r5_8 (r8_9 G) r9_11 (r11_10 G) (r10_0 G r0_10))
                      · rcases e16 G with r1_8|b1_8
                        · exact Or.inl (fast9 92784179116065 0 1 8 10 11 9 3 2 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_10 (r10_11 G) (r11_9 G r9_11) (r9_3 G r3_9) (r3_2 G) r2_4 (r4_0 G r0_4))
                        · rcases e5 G with r0_7|b0_7
                          · exact Or.inl (fast9 111551440749345 0 1 2 8 10 11 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_8 r8_10 (r10_11 G) (r11_9 G r9_11) (r9_6 G r6_9) (r6_7 G) (r7_0 G r0_7))
                          · exact Or.inr (fast10 105568841070625 0 1 8 5 4 11 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_5 G b5_8) (b5_4 G) b4_11 (b11_3 G b3_11) (b3_2 G) b2_6 (b6_7 G) (b7_0 G b0_7))
                    · rcases e6 G with r0_8|b0_8
                      · rcases e28 G with r3_4|b3_4
                        · exact Or.inl (fast9 10411101733665 0 1 2 3 4 6 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_4 r4_6 r6_9 (r9_8 G) r8_10 (r10_0 G r0_10))
                        · exact Or.inr (fast10 176576677496080 1 5 4 3 2 6 7 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_6 (b6_7 G) b7_8 (b8_9 G) b9_11 (b11_1 G b1_11))
                      · exact Or.inr (fast10 141400896193825 0 1 5 3 2 6 7 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_3 G b3_5) (b3_2 G) b2_6 (b6_7 G) b7_11 (b11_9 G b9_11) (b9_8 G) (b8_0 G b0_8))
              · rcases e27 G with r2_11|b2_11
                · exact Or.inl (fast9 76373243265825 0 1 2 11 10 8 9 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_6 G r6_9) (r6_4 G r4_6) (r4_0 G r0_4))
                · rcases e30 G with r3_6|b3_6
                  · rcases e45 G with r5_9|b5_9
                    · rcases e32 G with r3_8|b3_8
                      · rcases e9 G with r0_11|b0_11
                        · exact Or.inl (fast9 167568232956705 0 1 2 3 6 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_6 r6_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                        · rcases e48 G with r6_8|b6_8
                          · exact Or.inl (fast9 506899022625 0 1 2 3 6 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_6 r6_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
                          · rcases e39 G with r4_9|b4_9
                            · rcases e59 G with r9_11|b9_11
                              · exact Or.inl (fast9 130313603334945 0 1 2 3 8 10 11 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_8 r8_10 (r10_11 G) (r11_9 G r9_11) (r9_4 G r4_9) (r4_0 G r0_4))
                              · exact Or.inr (fast10 99400981676065 0 1 5 4 11 9 8 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_9 G b9_11) (b9_8 G) (b8_6 G b6_8) (b6_7 G) b7_10 (b10_0 G b0_10))
                            · exact Or.inr (fast10 176293496000545 0 1 5 4 9 8 6 7 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_3 G b3_7) b3_11 (b11_0 G b0_11))
                      · rcases e39 G with r4_9|b4_9
                        · rcases e53 G with r7_9|b7_9
                          · exact Or.inl (fast9 482739831585 0 1 2 3 6 7 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_6 (r6_7 G) r7_9 (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
                          · exact Or.inr (fast10 169695234783265 0 1 5 7 9 8 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_7 b7_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_11 (b11_10 G) (b10_0 G b0_10))
                        · exact Or.inr (fast10 169694161303585 0 1 5 4 9 8 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_11 (b11_10 G) (b10_0 G b0_10))
                    · exact Or.inr (fast10 169622757210145 0 1 5 9 8 7 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_9 (b9_8 G) (b8_7 G b7_8) (b7_3 G b3_7) (b3_2 G) b2_11 (b11_10 G) (b10_0 G b0_10))
                  · exact Or.inr (fast10 98958600074785 0 1 5 4 11 2 3 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_2 G b2_11) (b2_3 G) b3_6 (b6_7 G) b7_10 (b10_0 G b0_10))
          · rcases e16 G with r1_8|b1_8
            · rcases e52 G with r7_8|b7_8
              · exact Or.inl (fast9 632518248225 0 1 8 7 6 4 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_7 G r7_8) (r7_6 G) (r6_4 G r4_6) (r4_2 G r2_4) (r2_3 G) r3_9 (r9_0 G r0_9))
              · rcases e45 G with r5_9|b5_9
                · rcases e4 G with r0_6|b0_6
                  · exact Or.inl (fast9 425360643105 0 1 8 2 3 9 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) (r2_3 G) r3_9 (r9_5 G r5_9) (r5_4 G) r4_6 (r6_0 G r0_6))
                  · exact Or.inr (fast10 96759614685985 0 1 2 3 11 4 5 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_11 (b11_4 G b4_11) (b4_5 G) b5_10 (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
                · rcases e3 G with r0_5|b0_5
                  · exact Or.inl (fast9 425329185825 0 1 8 2 3 9 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) (r2_3 G) r3_9 (r9_6 G r6_9) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                  · exact Or.inr (fast10 88615755465505 0 1 2 3 11 6 7 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_11 (b11_6 G b6_11) (b6_7 G) b7_8 (b8_9 G) (b9_5 G b5_9) (b5_0 G b0_5))
            · rcases e39 G with r4_9|b4_9
              · rcases e45 G with r5_9|b5_9
                · rcases e8 G with r0_10|b0_10
                  · rcases e4 G with r0_6|b0_6
                    · rcases e27 G with r2_11|b2_11
                      · exact Or.inl (fast9 57608555201025 0 2 11 10 8 9 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_6 (r6_0 G r0_6))
                      · rcases e53 G with r7_9|b7_9
                        · rcases e11 G with r1_3|b1_3
                          · exact Or.inl (fast9 483341448225 0 1 3 2 4 5 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_4 (r4_5 G) r5_9 (r9_7 G r7_9) (r7_6 G) (r6_0 G r0_6))
                          · rcases e34 G with r3_10|b3_10
                            · exact Or.inl (fast9 4831997080065 0 2 3 10 8 9 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_10 (r10_8 G r8_10) (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_6 (r6_0 G r0_6))
                            · rcases e59 G with r9_11|b9_11
                              · rcases e48 G with r6_8|b6_8
                                · rcases e29 G with r3_5|b3_5
                                  · exact Or.inl (fast9 10411105923585 0 2 3 5 4 6 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_5 (r5_4 G) r4_6 r6_9 (r9_8 G) r8_10 (r10_0 G r0_10))
                                  · rcases e5 G with r0_7|b0_7
                                    · exact Or.inl (fast9 94865492816385 0 2 3 9 11 10 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_9 r9_11 (r11_10 G) (r10_8 G r8_10) (r8_6 G r6_8) (r6_7 G) (r7_0 G r0_7))
                                    · exact Or.inr (fast10 146237888611105 0 1 2 3 10 5 4 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_10 (b10_5 G b5_10) (b5_4 G) b4_11 (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
                                · exact Or.inr (fast10 92404232630800 1 2 3 10 11 4 5 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_7 (b7_6 G) b6_8 (b8_1 G b1_8))
                              · rcases e30 G with r3_6|b3_6
                                · exact Or.inl (fast9 10411074466305 0 2 3 6 4 5 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_6 (r6_4 G r4_6) (r4_5 G) r5_9 (r9_8 G) r8_10 (r10_0 G r0_10))
                                · exact Or.inr (fast10 141400329368080 1 2 3 6 7 5 4 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_11 (b11_9 G b9_11) (b9_8 G) (b8_1 G b1_8))
                        · rcases e29 G with r3_5|b3_5
                          · exact Or.inl (fast9 10411105923585 0 2 3 5 4 6 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_5 (r5_4 G) r4_6 r6_9 (r9_8 G) r8_10 (r10_0 G r0_10))
                          · exact Or.inr (fast10 106216810689040 1 2 3 5 4 11 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_5 (b5_4 G) b4_11 (b11_6 G b6_11) (b6_7 G) b7_9 (b9_8 G) (b8_1 G b1_8))
                    · exact Or.inr (fast10 96759614685985 0 1 2 3 11 4 5 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_11 (b11_4 G b4_11) (b4_5 G) b5_10 (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
                  · exact Or.inr (fast10 134141871407905 0 1 2 3 7 6 11 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 (b7_6 G) b6_11 (b11_4 G b4_11) (b4_5 G) b5_10 (b10_0 G b0_10))
                · exact Or.inr (fast10 106215707718160 1 2 3 7 6 11 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_7 (b7_6 G) b6_11 (b11_4 G b4_11) (b4_5 G) b5_9 (b9_8 G) (b8_1 G b1_8))
              · exact Or.inr (fast10 106215706735120 1 2 3 7 6 11 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_7 (b7_6 G) b6_11 (b11_5 G b5_11) (b5_4 G) b4_9 (b9_8 G) (b8_1 G b1_8))
    · rcases e39 G with r4_9|b4_9
      · rcases e3 G with r0_5|b0_5
        · rcases e17 G with r1_9|b1_9
          · rcases e50 G with r6_10|b6_10
            · exact Or.inl (fast9 6893549924865 0 2 3 9 8 10 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_9 (r9_8 G) r8_10 (r10_6 G r6_10) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
            · rcases e38 G with r4_8|b4_8
              · rcases e27 G with r2_11|b2_11
                · exact Or.inl (fast9 94794233152545 0 1 9 2 11 10 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) r2_11 (r11_10 G) (r10_8 G r8_10) (r8_4 G r4_8) (r4_5 G) (r5_0 G r0_5))
                · rcases e52 G with r7_8|b7_8
                  · exact Or.inl (fast9 306647151105 0 2 3 9 6 7 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_9 (r9_6 G r6_9) (r6_7 G) r7_8 (r8_4 G r4_8) (r4_5 G) (r5_0 G r0_5))
                  · rcases e9 G with r0_11|b0_11
                    · exact Or.inl (fast9 167361991034145 0 1 9 3 2 4 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) (r3_2 G) r2_4 r4_8 r8_10 (r10_11 G) (r11_0 G r0_11))
                    · rcases e28 G with r3_4|b3_4
                      · rcases e45 G with r5_9|b5_9
                        · rcases e43 G with r5_7|b5_7
                          · exact Or.inl (fast9 208433206305 0 1 9 2 3 4 6 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) (r2_3 G) r3_4 r4_6 (r6_7 G) (r7_5 G r5_7) (r5_0 G r0_5))
                          · rcases e41 G with r4_11|b4_11
                            · exact Or.inl (fast9 111274013198625 0 1 9 8 10 11 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_11 G) (r11_4 G r4_11) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
                            · rcases e59 G with r9_11|b9_11
                              · exact Or.inl (fast9 76098231044385 0 1 9 11 10 8 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 r9_11 (r11_10 G) (r10_8 G r8_10) (r8_4 G r4_8) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
                              · exact Or.inr (fast10 146897350631680 2 3 7 6 10 5 4 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 (b7_6 G) b6_10 (b10_5 G b5_10) (b5_4 G) b4_11 (b11_9 G b9_11) (b9_8 G) (b8_2 G b2_8))
                        · exact Or.inr (fast10 176220514842145 0 1 5 9 8 2 3 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_7 (b7_6 G) b6_11 (b11_0 G b0_11))
                      · exact Or.inr (fast10 175954227123745 0 1 5 4 3 2 8 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_8 (b8_7 G b7_8) (b7_6 G) b6_11 (b11_0 G b0_11))
              · exact Or.inr (fast10 185836660548880 1 5 4 8 2 3 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_8 (b8_2 G b2_8) (b2_3 G) b3_7 (b7_6 G) b6_10 (b10_11 G) (b11_1 G b1_11))
          · exact Or.inr (fast10 74394825160720 1 5 10 11 6 7 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 b5_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_8 (b8_9 G) (b9_1 G b1_9))
        · rcases e17 G with r1_9|b1_9
          · rcases e45 G with r5_9|b5_9
            · rcases e38 G with r4_8|b4_8
              · rcases e59 G with r9_11|b9_11
                · rcases e16 G with r1_8|b1_8
                  · exact Or.inl (fast9 92784179116065 0 1 8 10 11 9 3 2 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_10 (r10_11 G) (r11_9 G r9_11) (r9_3 G r3_9) (r3_2 G) r2_4 (r4_0 G r0_4))
                  · exact Or.inr (fast10 150647716467745 0 1 8 2 3 7 6 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_2 G b2_8) (b2_3 G) b3_7 (b7_6 G) b6_11 (b11_10 G) (b10_5 G b5_10) (b5_0 G b0_5))
                · exact Or.inr (fast10 151140714956065 0 1 7 3 2 8 9 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_3 G b3_7) (b3_2 G) b2_8 (b8_9 G) b9_11 (b11_10 G) (b10_5 G b5_10) (b5_0 G b0_5))
              · exact Or.inr (fast10 87996173477665 0 1 7 6 11 3 2 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_11 (b11_3 G b3_11) (b3_2 G) b2_8 (b8_4 G b4_8) (b4_5 G) (b5_0 G b0_5))
            · exact Or.inr (fast10 88614648178465 0 1 7 6 11 3 2 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_11 (b11_3 G b3_11) (b3_2 G) b2_8 (b8_9 G) (b9_5 G b5_9) (b5_0 G b0_5))
          · exact Or.inr (fast10 158555036476705 0 1 9 8 2 3 7 6 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_7 (b7_6 G) b6_11 (b11_5 G b5_11) (b5_0 G b0_5))
      · exact Or.inr (fast10 176220513990160 1 5 4 9 8 2 3 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_7 (b7_6 G) b6_11 (b11_1 G b1_11))

theorem b910_104 (r0_2 : G.red 0 2) (r4_6 : G.red 4 6) (b1_5 : G.blue 1 5) (b3_7 : G.blue 3 7) (r8_10 : G.red 8 10) (r0_9 : G.red 0 9) (_b5_11 : G.blue 5 11) (b7_11 : G.blue 7 11) (r2_9 : G.red 2 9) (b1_7 : G.blue 1 7) (r2_4 : G.red 2 4) (b7_10 : G.blue 7 10) (b6_11 : G.blue 6 11) (r3_9 : G.red 3 9) (b5_10 : G.blue 5 10) (r0_4 : G.red 0 4) (b1_11 : G.blue 1 11) (b6_9 : G.blue 6 9) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e27 G with r2_11|b2_11
  · rcases e28 G with r3_4|b3_4
    · rcases e6 G with r0_8|b0_8
      · rcases e50 G with r6_10|b6_10
        · exact Or.inl (fast9 92947437745665 0 4 6 10 11 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 r4_6 r6_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) r3_9 (r9_8 G) (r8_0 G r0_8))
        · rcases e5 G with r0_7|b0_7
          · exact Or.inl (fast9 113903120155905 0 7 6 4 2 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_6 G) (r6_4 G r4_6) (r4_2 G r2_4) r2_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
          · rcases e38 G with r4_8|b4_8
            · rcases e18 G with r1_10|b1_10
              · exact Or.inl (fast9 74320114574625 0 1 10 11 2 3 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) r3_4 r4_8 (r8_9 G) (r9_0 G r0_9))
              · rcases e12 G with r1_4|b1_4
                · exact Or.inl (fast9 113902532904225 0 1 4 3 2 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) (r3_2 G) r2_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                · rcases e44 G with r5_8|b5_8
                  · exact Or.inl (fast9 111686332876545 0 4 5 8 10 11 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) r5_8 r8_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) r3_9 (r9_0 G r0_9))
                  · exact Or.inr (fast10 167562365304865 0 1 4 5 8 9 6 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 (b8_9 G) (b9_6 G b6_9) b6_10 (b10_11 G) (b11_7 G b7_11) (b7_0 G b0_7))
            · exact Or.inr (fast10 167562364321825 0 1 5 4 8 9 6 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_9 G) (b9_6 G b6_9) b6_10 (b10_11 G) (b11_7 G b7_11) (b7_0 G b0_7))
      · rcases e12 G with r1_4|b1_4
        · exact Or.inl (fast9 113902532904225 0 1 4 3 2 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) (r3_2 G) r2_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
        · exact Or.inr (fast10 111714117025825 0 1 4 5 10 11 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) b6_9 (b9_8 G) (b8_0 G b0_8))
    · rcases e16 G with r1_8|b1_8
      · rcases e24 G with r2_8|b2_8
        · rcases e23 G with r2_7|b2_7
          · exact Or.inl (fast9 289776686625 0 1 8 9 3 2 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_7 (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
          · rcases e4 G with r0_6|b0_6
            · rcases e8 G with r0_10|b0_10
              · rcases e44 G with r5_8|b5_8
                · exact Or.inl (fast9 150993873561345 0 4 5 8 9 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) r5_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_11 (r11_10 G) (r10_0 G r0_10))
                · exact Or.inr (fast10 151069690896640 2 3 4 5 8 9 6 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 (b4_5 G) b5_8 (b8_9 G) (b9_6 G b6_9) b6_11 (b11_10 G) (b10_7 G b7_10) (b7_2 G b2_7))
              · exact Or.inr (fast10 169326807373345 0 1 5 4 3 2 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_7 (b7_6 G) b6_11 (b11_10 G) (b10_0 G b0_10))
            · exact Or.inr (fast10 167127817672225 0 1 5 4 3 2 7 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_7 b7_10 (b10_11 G) (b11_6 G b6_11) (b6_0 G b0_6))
        · exact Or.inr (fast10 176431219033360 1 5 4 3 2 8 9 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) b7_11 (b11_1 G b1_11))
      · exact Or.inr (fast10 186033631617040 1 8 9 6 7 3 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_3 G b3_7) b3_4 (b4_5 G) b5_10 (b10_11 G) (b11_1 G b1_11))
  · rcases e44 G with r5_8|b5_8
    · rcases e16 G with r1_8|b1_8
      · rcases e1 G with r0_3|b0_3
        · rcases e23 G with r2_7|b2_7
          · exact Or.inl (fast9 14869174305 0 1 8 5 4 6 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_5 G r5_8) (r5_4 G) r4_6 (r6_7 G) (r7_2 G r2_7) (r2_3 G) (r3_0 G r0_3))
          · rcases e28 G with r3_4|b3_4
            · rcases e5 G with r0_7|b0_7
              · exact Or.inl (fast9 290313430305 0 1 8 9 2 3 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_4 r4_6 (r6_7 G) (r7_0 G r0_7))
              · rcases e59 G with r9_11|b9_11
                · exact Or.inl (fast9 92784179119905 0 1 8 10 11 9 2 3 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_10 (r10_11 G) (r11_9 G r9_11) (r9_2 G r2_9) (r2_3 G) r3_4 (r4_0 G r0_4))
                · rcases e29 G with r3_5|b3_5
                  · rcases e41 G with r4_11|b4_11
                    · exact Or.inl (fast9 92990337353505 0 1 8 10 11 4 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_10 (r10_11 G) (r11_4 G r4_11) (r4_2 G r2_4) (r2_3 G) r3_9 (r9_0 G r0_9))
                    · rcases e32 G with r3_8|b3_8
                      · rcases e53 G with r7_9|b7_9
                        · exact Or.inl (fast9 633625527585 0 1 8 3 2 4 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_3 G r3_8) (r3_2 G) r2_4 r4_6 (r6_7 G) r7_9 (r9_0 G r0_9))
                        · rcases e14 G with r1_6|b1_6
                          · exact Or.inl (fast9 652892988705 0 1 6 4 2 3 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_2 G r2_4) (r2_3 G) r3_5 r5_8 (r8_9 G) (r9_0 G r0_9))
                          · rcases e38 G with r4_8|b4_8
                            · rcases e6 G with r0_8|b0_8
                              · rcases e43 G with r5_7|b5_7
                                · exact Or.inl (fast9 14587037985 0 1 8 4 6 7 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_4 G r4_8) r4_6 (r6_7 G) (r7_5 G r5_7) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
                                · rcases e9 G with r0_11|b0_11
                                  · exact Or.inl (fast9 167568153465345 0 2 4 5 3 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_4 (r4_5 G) (r5_3 G r3_5) r3_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                                  · rcases e24 G with r2_8|b2_8
                                    · rcases e52 G with r7_8|b7_8
                                      · exact Or.inl (fast9 632518248225 0 1 8 7 6 4 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_7 G r7_8) (r7_6 G) (r6_4 G r4_6) (r4_2 G r2_4) (r2_3 G) r3_9 (r9_0 G r0_9))
                                      · rcases e40 G with r4_10|b4_10
                                        · exact Or.inl (fast9 5029413353505 0 1 8 10 4 5 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_10 (r10_4 G r4_10) (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_9 (r9_0 G r0_9))
                                        · exact Or.inr (fast10 111641890127905 0 1 5 4 10 11 6 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_11 G) (b11_6 G b6_11) b6_9 (b9_8 G) (b8_7 G b7_8) (b7_0 G b0_7))
                                    · exact Or.inr (fast10 88543589565985 0 1 5 4 11 2 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_2 G b2_11) b2_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
                              · exact Or.inr (fast10 88624506107425 0 1 5 4 11 2 3 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_2 G b2_11) (b2_3 G) b3_7 b7_9 (b9_8 G) (b8_0 G b0_8))
                            · exact Or.inr (fast10 151069689905185 0 1 5 4 8 9 6 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_9 G) (b9_6 G b6_9) b6_11 (b11_10 G) (b10_7 G b7_10) (b7_0 G b0_7))
                      · exact Or.inr (fast10 88405999651105 0 1 5 4 11 9 8 3 2 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_9 G b9_11) (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_7 (b7_0 G b0_7))
                  · rcases e38 G with r4_8|b4_8
                    · rcases e6 G with r0_8|b0_8
                      · rcases e53 G with r7_9|b7_9
                        · exact Or.inl (fast9 495616038945 0 1 8 4 6 7 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_4 G r4_8) r4_6 (r6_7 G) r7_9 (r9_2 G r2_9) (r2_3 G) (r3_0 G r0_3))
                        · rcases e24 G with r2_8|b2_8
                          · rcases e12 G with r1_4|b1_4
                            · rcases e43 G with r5_7|b5_7
                              · exact Or.inl (fast9 31480584225 0 1 4 6 7 5 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) (r7_5 G r5_7) r5_8 (r8_2 G r2_8) (r2_3 G) (r3_0 G r0_3))
                              · rcases e35 G with r3_11|b3_11
                                · exact Or.inl (fast9 113902532908065 0 1 4 2 3 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) (r2_3 G) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                                · rcases e41 G with r4_11|b4_11
                                  · exact Or.inl (fast9 76510547642145 0 1 4 11 10 8 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_11 (r11_10 G) (r10_8 G r8_10) (r8_2 G r2_8) (r2_3 G) r3_9 (r9_0 G r0_9))
                                  · rcases e32 G with r3_8|b3_8
                                    · rcases e57 G with r8_11|b8_11
                                      · rcases e58 G with r9_10|b9_10
                                        · exact Or.inl (fast9 132585640645665 0 1 4 2 3 8 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) (r2_3 G) r3_8 r8_11 (r11_10 G) (r10_9 G r9_10) (r9_0 G r0_9))
                                        · exact Or.inr (fast10 113802291987745 0 1 5 3 2 11 10 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_3 G b3_5) (b3_2 G) b2_11 (b11_10 G) (b10_9 G b9_10) (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
                                      · exact Or.inr (fast10 106135775364385 0 1 5 3 2 11 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_3 G b3_5) (b3_2 G) b2_11 (b11_8 G b8_11) (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
                                    · exact Or.inr (fast10 88616453043745 0 1 5 4 11 2 3 8 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_2 G b2_11) (b2_3 G) b3_8 (b8_9 G) (b9_7 G b7_9) (b7_0 G b0_7))
                            · exact Or.inr (fast10 123697897887265 0 1 4 5 3 2 11 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_11 (b11_9 G b9_11) (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
                          · exact Or.inr (fast10 141247133009185 0 1 5 3 2 8 9 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_3 G b3_5) (b3_2 G) b2_8 (b8_9 G) b9_11 (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
                      · exact Or.inr (fast10 141400644535585 0 1 5 3 2 7 6 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_3 G b3_5) (b3_2 G) b2_7 (b7_6 G) b6_11 (b11_9 G b9_11) (b9_8 G) (b8_0 G b0_8))
                    · exact Or.inr (fast10 151069689905185 0 1 5 4 8 9 6 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_9 G) (b9_6 G b6_9) b6_11 (b11_10 G) (b10_7 G b7_10) (b7_0 G b0_7))
            · rcases e4 G with r0_6|b0_6
              · rcases e8 G with r0_10|b0_10
                · rcases e57 G with r8_11|b8_11
                  · exact Or.inl (fast9 151075508409345 0 6 4 2 3 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_4 G r4_6) (r4_2 G r2_4) (r2_3 G) r3_9 (r9_8 G) r8_11 (r11_10 G) (r10_0 G r0_10))
                  · exact Or.inr (fast10 176512001328400 1 5 4 3 2 7 6 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_7 (b7_6 G) b6_9 (b9_8 G) b8_11 (b11_1 G b1_11))
                · exact Or.inr (fast10 169326807373345 0 1 5 4 3 2 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_7 (b7_6 G) b6_11 (b11_10 G) (b10_0 G b0_10))
              · exact Or.inr (fast10 167127817672225 0 1 5 4 3 2 7 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_7 b7_10 (b10_11 G) (b11_6 G b6_11) (b6_0 G b0_6))
        · rcases e38 G with r4_8|b4_8
          · rcases e40 G with r4_10|b4_10
            · rcases e45 G with r5_9|b5_9
              · exact Or.inl (fast9 4891974404385 0 1 8 10 4 5 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_10 (r10_4 G r4_10) (r4_5 G) r5_9 (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
              · exact Or.inr (fast10 148710645344545 0 1 5 9 6 7 10 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_9 (b9_6 G b6_9) (b6_7 G) b7_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) (b3_0 G b0_3))
            · exact Or.inr (fast10 146236777998625 0 1 5 4 10 7 6 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_7 G b7_10) (b7_6 G) b6_11 (b11_2 G b2_11) (b2_3 G) (b3_0 G b0_3))
          · exact Or.inr (fast10 141171400943905 0 1 5 4 8 9 6 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_9 G) (b9_6 G b6_9) b6_11 (b11_2 G b2_11) (b2_3 G) (b3_0 G b0_3))
      · exact Or.inr (fast10 74330719413520 1 5 10 11 2 3 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 b5_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_7 (b7_6 G) b6_9 (b9_8 G) (b8_1 G b1_8))
    · rcases e11 G with r1_3|b1_3
      · rcases e41 G with r4_11|b4_11
        · exact Or.inl (fast9 113902533030945 0 1 3 2 4 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_4 r4_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
        · rcases e1 G with r0_3|b0_3
          · rcases e6 G with r0_8|b0_8
            · rcases e3 G with r0_5|b0_5
              · rcases e26 G with r2_10|b2_10
                · exact Or.inl (fast9 6893432485665 0 1 3 9 8 10 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_9 (r9_8 G) r8_10 (r10_2 G r2_10) r2_4 (r4_5 G) (r5_0 G r0_5))
                · exact Or.inr (fast10 186106924529680 1 5 8 9 6 7 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 b5_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_10 (b10_11 G) (b11_1 G b1_11))
              · exact Or.inr (fast10 53366707213345 0 1 11 2 3 7 6 9 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_2 G b2_11) (b2_3 G) b3_7 (b7_6 G) b6_9 (b9_8 G) (b8_5 G b5_8) (b5_0 G b0_5))
            · exact Or.inr (fast10 95221441626145 0 1 5 4 11 10 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) b6_9 (b9_8 G) (b8_0 G b0_8))
          · exact Or.inr (fast10 141100248508705 0 1 5 8 9 6 7 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) b7_11 (b11_2 G b2_11) (b2_3 G) (b3_0 G b0_3))
      · exact Or.inr (fast10 76448964551440 1 3 2 11 10 5 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_11 (b11_10 G) (b10_5 G b5_10) b5_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_1 G b1_7))

theorem b910_105 (r0_2 : G.red 0 2) (r4_6 : G.red 4 6) (b1_5 : G.blue 1 5) (b3_7 : G.blue 3 7) (r8_10 : G.red 8 10) (r0_9 : G.red 0 9) (b5_11 : G.blue 5 11) (b7_11 : G.blue 7 11) (r2_9 : G.red 2 9) (b1_7 : G.blue 1 7) (r2_4 : G.red 2 4) (b7_10 : G.blue 7 10) (b6_11 : G.blue 6 11) (r3_9 : G.red 3 9) (b5_10 : G.blue 5 10) (b0_4 : G.blue 0 4) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e16 G with r1_8|b1_8
  · rcases e22 G with r2_6|b2_6
    · rcases e41 G with r4_11|b4_11
      · exact Or.inl (fast9 92990337353505 0 1 8 10 11 4 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_10 (r10_11 G) (r11_4 G r4_11) (r4_2 G r2_4) (r2_3 G) r3_9 (r9_0 G r0_9))
      · rcases e44 G with r5_8|b5_8
        · exact Or.inl (fast9 631465412385 0 1 8 5 4 6 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_5 G r5_8) (r5_4 G) r4_6 (r6_2 G r2_6) (r2_3 G) r3_9 (r9_0 G r0_9))
        · rcases e49 G with r6_9|b6_9
          · rcases e1 G with r0_3|b0_3
            · rcases e39 G with r4_9|b4_9
              · rcases e19 G with r1_11|b1_11
                · exact Or.inl (fast9 57608396838945 0 1 11 10 8 9 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_4 G r4_9) (r4_2 G r2_4) (r2_3 G) (r3_0 G r0_3))
                · rcases e52 G with r7_8|b7_8
                  · exact Or.inl (fast9 632518248225 0 1 8 7 6 4 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_7 G r7_8) (r7_6 G) (r6_4 G r4_6) (r4_2 G r2_4) (r2_3 G) r3_9 (r9_0 G r0_9))
                  · rcases e26 G with r2_10|b2_10
                    · rcases e29 G with r3_5|b3_5
                      · exact Or.inl (fast9 287872357665 0 1 8 9 2 6 4 5 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_2 G r2_9) r2_6 (r6_4 G r4_6) (r4_5 G) (r5_3 G r3_5) (r3_0 G r0_3))
                      · rcases e59 G with r9_11|b9_11
                        · exact Or.inl (fast9 92784178993185 0 1 8 10 11 9 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_10 (r10_11 G) (r11_9 G r9_11) (r9_4 G r4_9) (r4_2 G r2_4) (r2_3 G) (r3_0 G r0_3))
                        · rcases e50 G with r6_10|b6_10
                          · exact Or.inl (fast9 7984445233185 0 1 8 9 4 6 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_4 G r4_9) r4_6 r6_10 (r10_2 G r2_10) (r2_3 G) (r3_0 G r0_3))
                          · exact Or.inr (fast10 111566952988705 0 1 7 6 10 11 9 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_5 G b5_8) (b5_4 G) (b4_0 G b0_4))
                    · exact Or.inr (fast10 61574070560545 0 1 11 6 7 3 2 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_6 G b6_11) (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_10 (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
              · exact Or.inr (fast10 95211715428385 0 1 7 6 11 10 5 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_11 (b11_10 G) (b10_5 G b5_10) b5_8 (b8_9 G) (b9_4 G b4_9) (b4_0 G b0_4))
            · rcases e27 G with r2_11|b2_11
              · rcases e53 G with r7_9|b7_9
                · exact Or.inl (fast9 92992601851425 0 1 8 10 11 2 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_10 (r10_11 G) (r11_2 G r2_11) r2_6 (r6_7 G) r7_9 (r9_0 G r0_9))
                · rcases e24 G with r2_8|b2_8
                  · rcases e14 G with r1_6|b1_6
                    · exact Or.inl (fast9 113902583285025 0 1 6 4 2 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_2 G r2_4) r2_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                    · exact Or.inr (fast10 167496266678305 0 1 6 7 9 8 5 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_9 (b9_8 G) (b8_5 G b5_8) b5_10 (b10_11 G) (b11_4 G b4_11) (b4_0 G b0_4))
                  · exact Or.inr (fast10 88477940361505 0 1 5 4 11 7 9 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_7 G b7_11) b7_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) (b3_0 G b0_3))
              · rcases e53 G with r7_9|b7_9
                · rcases e50 G with r6_10|b6_10
                  · exact Or.inl (fast9 4893662284065 0 1 8 10 6 7 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_10 (r10_6 G r6_10) (r6_7 G) r7_9 (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
                  · exact Or.inr (fast10 146235925702945 0 1 7 6 10 5 4 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_10 (b10_5 G b5_10) (b5_4 G) b4_11 (b11_2 G b2_11) (b2_3 G) (b3_0 G b0_3))
                · exact Or.inr (fast10 141099996850465 0 1 5 8 9 7 6 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) b6_11 (b11_2 G b2_11) (b2_3 G) (b3_0 G b0_3))
          · exact Or.inr (fast10 167488528187425 0 1 5 8 9 6 7 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) b7_10 (b10_11 G) (b11_4 G b4_11) (b4_0 G b0_4))
    · exact Or.inr (fast10 131942311413025 0 1 7 3 2 6 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_3 G b3_7) (b3_2 G) b2_6 b6_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
  · rcases e24 G with r2_8|b2_8
    · rcases e53 G with r7_9|b7_9
      · rcases e59 G with r9_11|b9_11
        · rcases e32 G with r3_8|b3_8
          · exact Or.inl (fast9 92786192359680 2 3 8 10 11 9 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 r8_10 (r10_11 G) (r11_9 G r9_11) (r9_7 G r7_9) (r7_6 G) (r6_4 G r4_6) (r4_2 G r2_4))
          · exact Or.inr (fast10 131955733184545 0 1 8 3 7 6 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_3 G b3_8) b3_7 (b7_6 G) b6_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
        · exact Or.inr (fast10 97046775857185 0 1 8 9 11 6 7 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_11 (b11_6 G b6_11) (b6_7 G) b7_10 (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
      · exact Or.inr (fast10 132230611075105 0 1 8 9 7 6 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) b6_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
    · exact Or.inr (fast10 140752111424545 0 1 8 2 3 7 6 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_2 G b2_8) (b2_3 G) b3_7 (b7_6 G) b6_11 (b11_5 G b5_11) (b5_4 G) (b4_0 G b0_4))

theorem b910_106 (r0_2 : G.red 0 2) (r4_6 : G.red 4 6) (b1_5 : G.blue 1 5) (b3_7 : G.blue 3 7) (r8_10 : G.red 8 10) (r0_9 : G.red 0 9) (b5_11 : G.blue 5 11) (b7_11 : G.blue 7 11) (r2_9 : G.red 2 9) (b1_7 : G.blue 1 7) (r2_4 : G.red 2 4) (b7_10 : G.blue 7 10) (b6_11 : G.blue 6 11) (b3_9 : G.blue 3 9) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e44 G with r5_8|b5_8
  · rcases e16 G with r1_8|b1_8
    · rcases e26 G with r2_10|b2_10
      · rcases e41 G with r4_11|b4_11
        · exact Or.inl (fast9 113881062377505 0 1 8 5 4 11 10 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_5 G r5_8) (r5_4 G) r4_11 (r11_10 G) (r10_2 G r2_10) r2_9 (r9_0 G r0_9))
        · rcases e1 G with r0_3|b0_3
          · rcases e50 G with r6_10|b6_10
            · exact Or.inl (fast9 7709571520545 0 1 8 5 4 6 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_5 G r5_8) (r5_4 G) r4_6 r6_10 (r10_2 G r2_10) (r2_3 G) (r3_0 G r0_3))
            · rcases e5 G with r0_7|b0_7
              · exact Or.inl (fast9 298909639425 0 3 2 9 8 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) r4_6 (r6_7 G) (r7_0 G r0_7))
              · rcases e22 G with r2_6|b2_6
                · rcases e19 G with r1_11|b1_11
                  · exact Or.inl (fast9 57827447407905 0 1 11 10 2 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_2 G r2_10) r2_4 (r4_5 G) r5_8 (r8_9 G) (r9_0 G r0_9))
                  · rcases e39 G with r4_9|b4_9
                    · rcases e9 G with r0_11|b0_11
                      · exact Or.inl (fast9 167138757510945 0 1 8 5 4 6 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_5 G r5_8) (r5_4 G) r4_6 (r6_2 G r2_6) r2_10 (r10_11 G) (r11_0 G r0_11))
                      · rcases e23 G with r2_7|b2_7
                        · exact Or.inl (fast9 14869174305 0 1 8 5 4 6 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_5 G r5_8) (r5_4 G) r4_6 (r6_7 G) (r7_2 G r2_7) (r2_3 G) (r3_0 G r0_3))
                        · rcases e38 G with r4_8|b4_8
                          · rcases e45 G with r5_9|b5_9
                            · exact Or.inl (fast9 287885924385 0 1 8 9 5 4 6 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_6 (r6_2 G r2_6) (r2_3 G) (r3_0 G r0_3))
                            · exact Or.inr (fast10 186094359434785 0 1 5 9 3 2 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_9 (b9_3 G b3_9) (b3_2 G) b2_7 (b7_6 G) b6_10 (b10_11 G) (b11_0 G b0_11))
                          · exact Or.inr (fast10 176358071498785 0 1 5 4 8 9 3 2 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_7 b7_11 (b11_0 G b0_11))
                    · rcases e23 G with r2_7|b2_7
                      · exact Or.inl (fast9 14869174305 0 1 8 5 4 6 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_5 G r5_8) (r5_4 G) r4_6 (r6_7 G) (r7_2 G r2_7) (r2_3 G) (r3_0 G r0_3))
                      · exact Or.inr (fast10 186094358582800 1 5 4 9 3 2 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_9 (b9_3 G b3_9) (b3_2 G) b2_7 (b7_6 G) b6_10 (b10_11 G) (b11_1 G b1_11))
                · exact Or.inr (fast10 94560805230625 0 1 5 4 11 10 6 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_10 G) (b10_6 G b6_10) (b6_2 G b2_6) (b2_3 G) b3_7 (b7_0 G b0_7))
          · rcases e52 G with r7_8|b7_8
            · rcases e22 G with r2_6|b2_6
              · rcases e19 G with r1_11|b1_11
                · exact Or.inl (fast9 57827447407905 0 1 11 10 2 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_2 G r2_10) r2_4 (r4_5 G) r5_8 (r8_9 G) (r9_0 G r0_9))
                · rcases e9 G with r0_11|b0_11
                  · exact Or.inl (fast9 167138757510945 0 1 8 5 4 6 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_5 G r5_8) (r5_4 G) r4_6 (r6_2 G r2_6) r2_10 (r10_11 G) (r11_0 G r0_11))
                  · rcases e49 G with r6_9|b6_9
                    · rcases e39 G with r4_9|b4_9
                      · rcases e35 G with r3_11|b3_11
                        · exact Or.inl (fast9 92990337476385 0 1 8 10 11 3 2 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_4 r4_9 (r9_0 G r0_9))
                        · rcases e29 G with r3_5|b3_5
                          · exact Or.inl (fast9 14050298145 0 1 8 7 6 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_7 G r7_8) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
                          · rcases e59 G with r9_11|b9_11
                            · exact Or.inl (fast9 149065434465825 0 1 8 5 4 2 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_5 G r5_8) (r5_4 G) (r4_2 G r2_4) r2_10 (r10_11 G) (r11_9 G r9_11) (r9_0 G r0_9))
                            · rcases e21 G with r2_5|b2_5
                              · exact Or.inl (fast9 632525686305 0 1 8 7 6 2 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_7 G r7_8) (r7_6 G) (r6_2 G r2_6) r2_5 (r5_4 G) r4_9 (r9_0 G r0_9))
                              · rcases e14 G with r1_6|b1_6
                                · exact Or.inl (fast9 641080952865 0 1 6 7 8 5 4 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_8 (r8_5 G r5_8) (r5_4 G) (r4_2 G r2_4) r2_9 (r9_0 G r0_9))
                                · exact Or.inr (fast10 111051807369505 0 1 6 7 10 11 4 5 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_2 G b2_5) (b2_3 G) (b3_0 G b0_3))
                      · rcases e23 G with r2_7|b2_7
                        · exact Or.inl (fast9 633377981985 0 1 8 5 4 2 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_5 G r5_8) (r5_4 G) (r4_2 G r2_4) r2_7 (r7_6 G) r6_9 (r9_0 G r0_9))
                        · exact Or.inr (fast10 176267759740705 0 1 5 4 9 3 2 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_3 G b3_9) (b3_2 G) b2_7 (b7_6 G) b6_11 (b11_0 G b0_11))
                    · exact Or.inr (fast10 95178491994145 0 1 5 4 11 10 7 6 9 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) b6_9 (b9_3 G b3_9) (b3_0 G b0_3))
              · exact Or.inr (fast10 94560016705825 0 1 5 4 11 10 7 6 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_2 G b2_6) (b2_3 G) (b3_0 G b0_3))
            · exact Or.inr (fast10 88615748411425 0 1 5 4 11 6 7 8 9 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_6 G b6_11) (b6_7 G) b7_8 (b8_9 G) (b9_3 G b3_9) (b3_0 G b0_3))
      · rcases e4 G with r0_6|b0_6
        · rcases e39 G with r4_9|b4_9
          · rcases e35 G with r3_11|b3_11
            · exact Or.inl (fast9 92372013180705 0 1 8 10 11 3 2 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_4 r4_6 (r6_0 G r0_6))
            · rcases e19 G with r1_11|b1_11
              · exact Or.inl (fast9 57814561523745 0 1 11 10 8 5 4 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_8 G r8_10) (r8_5 G r5_8) (r5_4 G) (r4_2 G r2_4) r2_9 (r9_0 G r0_9))
              · rcases e38 G with r4_8|b4_8
                · rcases e43 G with r5_7|b5_7
                  · exact Or.inl (fast9 290069021985 0 1 8 9 2 4 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_2 G r2_9) r2_4 (r4_5 G) r5_7 (r7_6 G) (r6_0 G r0_6))
                  · rcases e6 G with r0_8|b0_8
                    · rcases e30 G with r3_6|b3_6
                      · exact Or.inl (fast9 631465408545 0 1 8 5 4 6 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_5 G r5_8) (r5_4 G) r4_6 (r6_3 G r3_6) (r3_2 G) r2_9 (r9_0 G r0_9))
                      · rcases e52 G with r7_8|b7_8
                        · rcases e11 G with r1_3|b1_3
                          · exact Or.inl (fast9 32369882145 0 1 3 2 4 5 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_4 (r4_5 G) r5_8 (r8_7 G r7_8) (r7_6 G) (r6_0 G r0_6))
                          · rcases e29 G with r3_5|b3_5
                            · exact Or.inl (fast9 14050298145 0 1 8 7 6 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_7 G r7_8) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
                            · rcases e2 G with r0_4|b0_4
                              · rcases e34 G with r3_10|b3_10
                                · rcases e9 G with r0_11|b0_11
                                  · exact Or.inl (fast9 167482249999905 0 1 8 4 9 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_4 G r4_8) r4_9 (r9_2 G r2_9) (r2_3 G) r3_10 (r10_11 G) (r11_0 G r0_11))
                                  · rcases e40 G with r4_10|b4_10
                                    · exact Or.inl (fast9 7228434511905 0 1 8 5 4 10 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_5 G r5_8) (r5_4 G) r4_10 (r10_3 G r3_10) (r3_2 G) r2_9 (r9_0 G r0_9))
                                    · exact Or.inr (fast10 181421724808225 0 1 3 2 10 4 5 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_10 (b10_4 G b4_10) (b4_5 G) b5_7 (b7_6 G) b6_11 (b11_0 G b0_11))
                                · rcases e17 G with r1_9|b1_9
                                  · exact Or.inl (fast9 238528300065 0 1 9 2 4 5 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) r2_4 (r4_5 G) r5_8 (r8_7 G r7_8) (r7_6 G) (r6_0 G r0_6))
                                  · rcases e41 G with r4_11|b4_11
                                    · rcases e28 G with r3_4|b3_4
                                      · exact Or.inl (fast9 632518244385 0 1 8 7 6 4 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_7 G r7_8) (r7_6 G) (r6_4 G r4_6) (r4_3 G r3_4) (r3_2 G) r2_9 (r9_0 G r0_9))
                                      · rcases e8 G with r0_10|b0_10
                                        · exact Or.inl (fast9 150857874604545 0 2 9 8 7 6 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_4 G r4_6) r4_11 (r11_10 G) (r10_0 G r0_10))
                                        · exact Or.inr (fast10 98956925700385 0 1 7 6 11 5 4 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_11 (b11_5 G b5_11) (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_10 (b10_0 G b0_10))
                                    · rcases e48 G with r6_8|b6_8
                                      · rcases e24 G with r2_8|b2_8
                                        · rcases e32 G with r3_8|b3_8
                                          · rcases e3 G with r0_5|b0_5
                                            · exact Or.inl (fast9 645656705025 0 5 4 6 7 8 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) r4_6 (r6_7 G) r7_8 (r8_3 G r3_8) (r3_2 G) r2_9 (r9_0 G r0_9))
                                            · exact Or.inr (fast10 146236785636385 0 1 3 2 10 7 6 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_10 (b10_7 G b7_10) (b7_6 G) b6_11 (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
                                          · exact Or.inr (fast10 76593882169360 1 5 4 11 10 7 6 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_3 G b3_6) b3_8 (b8_9 G) (b9_1 G b1_9))
                                        · exact Or.inr (fast10 71096290474000 1 5 4 11 6 7 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_11 (b11_6 G b6_11) (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_8 (b8_9 G) (b9_1 G b1_9))
                                      · exact Or.inr (fast10 93086845772560 1 3 2 10 11 5 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_10 (b10_11 G) (b11_5 G b5_11) b5_7 (b7_6 G) b6_8 (b8_9 G) (b9_1 G b1_9))
                              · exact Or.inr (fast10 146236784653345 0 1 3 2 10 7 6 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_10 (b10_7 G b7_10) (b7_6 G) b6_11 (b11_5 G b5_11) (b5_4 G) (b4_0 G b0_4))
                        · rcases e9 G with r0_11|b0_11
                          · rcases e40 G with r4_10|b4_10
                            · rcases e34 G with r3_10|b3_10
                              · exact Or.inl (fast9 167482249999905 0 1 8 4 9 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_4 G r4_8) r4_9 (r9_2 G r2_9) (r2_3 G) r3_10 (r10_11 G) (r11_0 G r0_11))
                              · rcases e17 G with r1_9|b1_9
                                · exact Or.inl (fast9 167361997243425 0 1 9 2 4 5 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) r2_4 (r4_5 G) r5_8 r8_10 (r10_11 G) (r11_0 G r0_11))
                                · exact Or.inr (fast10 57902721164560 1 5 11 10 2 3 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 b5_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_6 (b6_7 G) b7_8 (b8_9 G) (b9_1 G b1_9))
                            · exact Or.inr (fast10 134365208715520 2 3 9 8 7 6 11 5 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) b6_11 (b11_5 G b5_11) (b5_4 G) b4_10 (b10_2 G b2_10))
                          · exact Or.inr (fast10 186252333709345 0 1 5 7 8 9 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_7 b7_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_10 (b10_11 G) (b11_0 G b0_11))
                    · exact Or.inr (fast10 95220501874465 0 1 5 7 11 10 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_7 b7_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_9 (b9_8 G) (b8_0 G b0_8))
                · exact Or.inr (fast10 167489231349520 1 5 4 8 9 3 2 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_10 (b10_11 G) (b11_7 G b7_11) (b7_1 G b1_7))
          · exact Or.inr (fast10 148711785322000 1 5 4 9 3 2 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_9 (b9_3 G b3_9) (b3_2 G) b2_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_1 G b1_7))
        · rcases e41 G with r4_11|b4_11
          · rcases e28 G with r3_4|b3_4
            · exact Or.inl (fast9 92990337349665 0 1 8 10 11 4 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_10 (r10_11 G) (r11_4 G r4_11) (r4_3 G r3_4) (r3_2 G) r2_9 (r9_0 G r0_9))
            · exact Or.inr (fast10 148436656870945 0 1 5 4 3 2 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
          · exact Or.inr (fast10 94560587122465 0 1 5 4 11 10 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_7 (b7_6 G) (b6_0 G b0_6))
    · rcases e23 G with r2_7|b2_7
      · rcases e40 G with r4_10|b4_10
        · rcases e19 G with r1_11|b1_11
          · exact Or.inl (fast9 57754431850785 0 1 11 10 4 5 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) r5_8 (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
          · rcases e2 G with r0_4|b0_4
            · rcases e14 G with r1_6|b1_6
              · exact Or.inl (fast9 653966837025 0 1 6 7 2 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_2 G r2_7) r2_4 (r4_5 G) r5_8 (r8_9 G) (r9_0 G r0_9))
              · rcases e35 G with r3_11|b3_11
                · exact Or.inl (fast9 76519145091585 0 2 3 11 10 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) r5_8 (r8_9 G) (r9_0 G r0_9))
                · rcases e27 G with r2_11|b2_11
                  · exact Or.inl (fast9 113903656895745 0 4 6 7 2 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 r4_6 (r6_7 G) (r7_2 G r2_7) r2_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                  · rcases e4 G with r0_6|b0_6
                    · rcases e28 G with r3_4|b3_4
                      · exact Or.inl (fast9 653681644545 0 6 7 2 3 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_4 (r4_5 G) r5_8 (r8_9 G) (r9_0 G r0_9))
                      · exact Or.inr (fast10 93021247340560 1 6 7 10 11 5 4 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_7 G) b7_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_3 G b3_4) b3_9 (b9_8 G) (b8_1 G b1_8))
                    · exact Or.inr (fast10 132231741855265 0 1 8 9 3 2 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
            · exact Or.inr (fast10 141026989330465 0 1 8 9 3 7 6 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_3 G b3_9) b3_7 (b7_6 G) b6_11 (b11_5 G b5_11) (b5_4 G) (b4_0 G b0_4))
        · exact Or.inr (fast10 93022383734800 1 5 4 10 11 6 7 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_3 G b3_7) b3_9 (b9_8 G) (b8_1 G b1_8))
      · rcases e50 G with r6_10|b6_10
        · rcases e12 G with r1_4|b1_4
          · rcases e41 G with r4_11|b4_11
            · rcases e4 G with r0_6|b0_6
              · exact Or.inl (fast9 132164890264065 0 2 9 8 5 4 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) r4_11 (r11_10 G) (r10_6 G r6_10) (r6_0 G r0_6))
              · exact Or.inr (fast10 167415577073185 0 1 8 9 3 2 7 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_7 b7_10 (b10_11 G) (b11_6 G b6_11) (b6_0 G b0_6))
            · exact Or.inr (fast10 71031865968400 1 5 4 11 6 7 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_11 (b11_6 G b6_11) (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_9 (b9_8 G) (b8_1 G b1_8))
          · exact Or.inr (fast10 71031866951440 1 4 5 11 6 7 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_5 G) b5_11 (b11_6 G b6_11) (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_9 (b9_8 G) (b8_1 G b1_8))
        · exact Or.inr (fast10 57837726238480 1 5 11 10 6 7 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 b5_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_9 (b9_8 G) (b8_1 G b1_8))
  · rcases e41 G with r4_11|b4_11
    · rcases e4 G with r0_6|b0_6
      · rcases e10 G with r1_2|b1_2
        · exact Or.inl (fast9 130038876341025 0 1 2 9 8 10 11 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_9 (r9_8 G) r8_10 (r10_11 G) (r11_4 G r4_11) r4_6 (r6_0 G r0_6))
        · rcases e5 G with r0_7|b0_7
          · exact Or.inl (fast9 111276563300865 0 2 9 8 10 11 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_9 (r9_8 G) r8_10 (r10_11 G) (r11_4 G r4_11) r4_6 (r6_7 G) (r7_0 G r0_7))
          · exact Or.inr (fast10 141109698249505 0 1 2 3 9 8 5 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_9 (b9_8 G) (b8_5 G b5_8) b5_11 (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
      · rcases e11 G with r1_3|b1_3
        · exact Or.inl (fast9 113902533030945 0 1 3 2 4 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_4 r4_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
        · exact Or.inr (fast10 132240338071585 0 1 3 9 8 5 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_9 (b9_8 G) (b8_5 G b5_8) b5_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
    · rcases e26 G with r2_10|b2_10
      · rcases e5 G with r0_7|b0_7
        · rcases e9 G with r0_11|b0_11
          · exact Or.inl (fast9 167568736519425 0 7 6 4 2 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_6 G) (r6_4 G r4_6) (r4_2 G r2_4) r2_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
          · rcases e30 G with r3_6|b3_6
            · rcases e12 G with r1_4|b1_4
              · exact Or.inl (fast9 8349483750945 0 1 4 6 3 2 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_3 G r3_6) (r3_2 G) r2_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
              · exact Or.inr (fast10 176357955039265 0 1 4 5 8 9 3 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 (b8_9 G) (b9_3 G b3_9) b3_7 (b7_6 G) b6_11 (b11_0 G b0_11))
            · exact Or.inr (fast10 186180510441505 0 1 5 8 9 3 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_8 (b8_9 G) (b9_3 G b3_9) b3_6 (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
        · rcases e10 G with r1_2|b1_2
          · rcases e50 G with r6_10|b6_10
            · rcases e11 G with r1_3|b1_3
              · exact Or.inl (fast9 8349517427745 0 1 3 2 4 6 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_4 r4_6 r6_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
              · exact Or.inr (fast10 141036683210785 0 1 3 9 8 5 4 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_11 (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
            · rcases e11 G with r1_3|b1_3
              · rcases e9 G with r0_11|b0_11
                · rcases e23 G with r2_7|b2_7
                  · rcases e38 G with r4_8|b4_8
                    · exact Or.inl (fast9 167156990214945 0 1 2 7 6 4 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_7 (r7_6 G) (r6_4 G r4_6) r4_8 r8_10 (r10_11 G) (r11_0 G r0_11))
                    · rcases e49 G with r6_9|b6_9
                      · exact Or.inl (fast9 167568233202465 0 1 2 4 6 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_4 r4_6 r6_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                      · exact Or.inr (fast10 167562364321825 0 1 5 4 8 9 6 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_9 G) (b9_6 G b6_9) b6_10 (b10_11 G) (b11_7 G b7_11) (b7_0 G b0_7))
                  · exact Or.inr (fast10 132167574626560 2 3 9 8 5 4 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_2 G b2_7))
                · exact Or.inr (fast10 186180258783265 0 1 5 8 9 3 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_8 (b8_9 G) (b9_3 G b3_9) b3_7 (b7_6 G) b6_10 (b10_11 G) (b11_0 G b0_11))
              · exact Or.inr (fast10 141036683210785 0 1 3 9 8 5 4 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_11 (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
          · exact Or.inr (fast10 158701733823265 0 1 2 3 9 8 5 4 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_11 (b11_7 G b7_11) (b7_0 G b0_7))
      · exact Or.inr (fast10 148724670027280 1 5 8 9 3 2 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 b5_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_1 G b1_7))

theorem b910_107 (r0_2 : G.red 0 2) (r4_6 : G.red 4 6) (b1_5 : G.blue 1 5) (b3_7 : G.blue 3 7) (r8_10 : G.red 8 10) (r0_9 : G.red 0 9) (b5_11 : G.blue 5 11) (b7_11 : G.blue 7 11) (r2_9 : G.red 2 9) (b1_7 : G.blue 1 7) (b2_4 : G.blue 2 4) (r6_10 : G.red 6 10) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e29 G with r3_5|b3_5
  · exact Or.inl (fast9 8349521621505 0 2 3 5 4 6 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_5 (r5_4 G) r4_6 r6_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
  · rcases e16 G with r1_8|b1_8
    · rcases e4 G with r0_6|b0_6
      · rcases e35 G with r3_11|b3_11
        · exact Or.inl (fast9 132229309162785 0 1 8 9 2 3 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_11 (r11_10 G) (r10_6 G r6_10) (r6_0 G r0_6))
        · rcases e58 G with r9_10|b9_10
          · rcases e28 G with r3_4|b3_4
            · exact Or.inl (fast9 5785422104865 0 1 8 9 10 6 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) r9_10 (r10_6 G r6_10) (r6_4 G r4_6) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
            · rcases e21 G with r2_5|b2_5
              · exact Or.inl (fast9 5785430460705 0 1 8 9 10 6 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) r9_10 (r10_6 G r6_10) (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5) (r2_0 G r0_2))
              · rcases e59 G with r9_11|b9_11
                · rcases e30 G with r3_6|b3_6
                  · exact Or.inl (fast9 94845880273185 0 1 8 9 11 10 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) r9_11 (r11_10 G) (r10_6 G r6_10) (r6_3 G r3_6) (r3_2 G) (r2_0 G r0_2))
                  · rcases e45 G with r5_9|b5_9
                    · exact Or.inl (fast9 92784337354785 0 1 8 10 11 9 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_10 (r10_11 G) (r11_9 G r9_11) (r9_5 G r5_9) (r5_4 G) r4_6 (r6_0 G r0_6))
                    · rcases e52 G with r7_8|b7_8
                      · exact Or.inl (fast9 130306170423585 0 1 8 7 6 10 11 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_7 G r7_8) (r7_6 G) r6_10 (r10_11 G) (r11_9 G r9_11) (r9_2 G r2_9) (r2_0 G r0_2))
                      · rcases e8 G with r0_10|b0_10
                        · rcases e40 G with r4_10|b4_10
                          · rcases e23 G with r2_7|b2_7
                            · exact Or.inl (fast9 10185096037665 0 1 8 9 2 7 6 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_2 G r2_9) r2_7 (r7_6 G) (r6_4 G r4_6) r4_10 (r10_0 G r0_10))
                            · rcases e34 G with r3_10|b3_10
                              · exact Or.inl (fast9 7984495748385 0 1 8 9 2 3 10 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_10 (r10_4 G r4_10) r4_6 (r6_0 G r0_6))
                              · rcases e6 G with r0_8|b0_8
                                · rcases e19 G with r1_11|b1_11
                                  · rcases e48 G with r6_8|b6_8
                                    · exact Or.inl (fast9 57754526222625 0 1 11 10 4 6 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_4 G r4_10) r4_6 r6_8 (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
                                    · exact Or.inr (fast10 74248552587520 2 3 10 11 7 6 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) b6_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_2 G b2_4))
                                  · exact Or.inr (fast10 186105770444560 1 7 8 9 5 4 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 b7_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_10 (b10_11 G) (b11_1 G b1_11))
                                · exact Or.inr (fast10 148479438775585 0 1 5 4 2 3 10 11 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_10 (b10_11 G) (b11_7 G b7_11) b7_8 (b8_0 G b0_8))
                          · exact Or.inr (fast10 151068016779520 2 3 6 7 8 9 5 11 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_6 (b6_7 G) b7_8 (b8_9 G) (b9_5 G b5_9) b5_11 (b11_10 G) (b10_4 G b4_10) (b4_2 G b2_4))
                        · exact Or.inr (fast10 169327059035425 0 1 5 4 2 3 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_6 (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
                · rcases e52 G with r7_8|b7_8
                  · rcases e34 G with r3_10|b3_10
                    · exact Or.inl (fast9 7229587617825 0 1 8 7 6 10 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_7 G r7_8) (r7_6 G) r6_10 (r10_3 G r3_10) (r3_2 G) r2_9 (r9_0 G r0_9))
                    · rcases e6 G with r0_8|b0_8
                      · rcases e3 G with r0_5|b0_5
                        · rcases e41 G with r4_11|b4_11
                          · exact Or.inl (fast9 132573913546785 0 1 8 7 6 4 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_7 G r7_8) (r7_6 G) (r6_4 G r4_6) r4_11 (r11_10 G) (r10_9 G r9_10) (r9_0 G r0_9))
                          · rcases e1 G with r0_3|b0_3
                            · exact Or.inl (fast9 7092148672545 0 1 8 7 6 10 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_7 G r7_8) (r7_6 G) r6_10 (r10_9 G r9_10) (r9_2 G r2_9) (r2_3 G) (r3_0 G r0_3))
                            · rcases e48 G with r6_8|b6_8
                              · rcases e22 G with r2_6|b2_6
                                · rcases e19 G with r1_11|b1_11
                                  · exact Or.inl (fast9 57756119730465 0 1 11 10 6 7 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) r7_8 (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
                                  · rcases e27 G with r2_11|b2_11
                                    · exact Or.inl (fast9 132573913155105 0 1 8 7 6 2 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_7 G r7_8) (r7_6 G) (r6_2 G r2_6) r2_11 (r11_10 G) (r10_9 G r9_10) (r9_0 G r0_9))
                                    · rcases e51 G with r6_11|b6_11
                                      · exact Or.inl (fast9 113813496006945 0 1 8 7 6 11 10 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_7 G r7_8) (r7_6 G) r6_11 (r11_10 G) (r10_9 G r9_10) (r9_2 G r2_9) (r2_0 G r0_2))
                                      · rcases e26 G with r2_10|b2_10
                                        · exact Or.inl (fast9 6884959978785 0 1 8 9 2 10 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_2 G r2_9) r2_10 (r10_6 G r6_10) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                                        · exact Or.inr (fast10 129744925664545 0 1 5 4 2 10 11 6 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) b2_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_3 G b3_7) (b3_0 G b0_3))
                                · exact Or.inr (fast10 150635076166945 0 1 5 4 2 6 7 11 10 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) b2_6 (b6_7 G) b7_11 (b11_10 G) (b10_3 G b3_10) (b3_0 G b0_3))
                              · exact Or.inr (fast10 88405865439265 0 1 5 4 11 9 8 6 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_9 G b9_11) (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_3 G b3_7) (b3_0 G b0_3))
                        · rcases e32 G with r3_8|b3_8
                          · rcases e14 G with r1_6|b1_6
                            · rcases e27 G with r2_11|b2_11
                              · exact Or.inl (fast9 148868985522465 0 1 6 7 8 9 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_8 (r8_9 G) r9_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
                              · rcases e51 G with r6_11|b6_11
                                · exact Or.inl (fast9 76510597773345 0 1 6 11 10 8 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_11 (r11_10 G) (r10_8 G r8_10) (r8_3 G r3_8) (r3_2 G) r2_9 (r9_0 G r0_9))
                                · exact Or.inr (fast10 94558883510305 0 1 7 6 11 10 3 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_4 (b4_5 G) (b5_0 G b0_5))
                            · exact Or.inr (fast10 94559135168545 0 1 6 7 11 10 3 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_4 (b4_5 G) (b5_0 G b0_5))
                          · exact Or.inr (fast10 70738927777825 0 1 7 11 9 8 3 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_11 (b11_9 G b9_11) (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_4 (b4_5 G) (b5_0 G b0_5))
                      · exact Or.inr (fast10 141400795800865 0 1 5 4 2 3 7 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_7 b7_11 (b11_9 G b9_11) (b9_8 G) (b8_0 G b0_8))
                  · rcases e3 G with r0_5|b0_5
                    · rcases e34 G with r3_10|b3_10
                      · rcases e48 G with r6_8|b6_8
                        · exact Or.inl (fast9 4767541113345 0 2 3 10 9 8 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_10 (r10_9 G r9_10) (r9_8 G) (r8_6 G r6_8) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                        · exact Or.inr (fast10 106071350006800 1 5 4 2 3 11 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_11 (b11_9 G b9_11) (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_1 G b1_7))
                      · exact Or.inr (fast10 130333469266960 1 5 4 2 3 10 11 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_7 G b7_8) (b7_1 G b1_7))
                    · exact Or.inr (fast10 105914709932065 0 1 7 8 9 11 3 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_8 (b8_9 G) b9_11 (b11_3 G b3_11) (b3_2 G) b2_4 (b4_5 G) (b5_0 G b0_5))
          · rcases e52 G with r7_8|b7_8
            · rcases e32 G with r3_8|b3_8
              · rcases e19 G with r1_11|b1_11
                · exact Or.inl (fast9 57206363949345 0 1 11 10 6 7 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) r7_8 (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                · rcases e44 G with r5_8|b5_8
                  · rcases e49 G with r6_9|b6_9
                    · rcases e41 G with r4_11|b4_11
                      · exact Or.inl (fast9 113881196593185 0 1 8 5 4 11 10 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_5 G r5_8) (r5_4 G) r4_11 (r11_10 G) (r10_6 G r6_10) r6_9 (r9_0 G r0_9))
                      · rcases e27 G with r2_11|b2_11
                        · exact Or.inl (fast9 113881192088865 0 1 8 3 2 11 10 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_3 G r3_8) (r3_2 G) r2_11 (r11_10 G) (r10_6 G r6_10) r6_9 (r9_0 G r0_9))
                        · rcases e28 G with r3_4|b3_4
                          · exact Or.inl (fast9 562796259105 0 1 8 5 4 3 2 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_5 G r5_8) (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_9 (r9_6 G r6_9) (r6_0 G r0_6))
                          · rcases e6 G with r0_8|b0_8
                            · rcases e9 G with r0_11|b0_11
                              · exact Or.inl (fast9 167551086642465 0 1 8 3 2 9 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_3 G r3_8) (r3_2 G) r2_9 (r9_6 G r6_9) r6_10 (r10_11 G) (r11_0 G r0_11))
                              · rcases e48 G with r6_8|b6_8
                                · rcases e53 G with r7_9|b7_9
                                  · exact Or.inl (fast9 564624951585 0 1 8 5 4 6 7 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_5 G r5_8) (r5_4 G) r4_6 (r6_7 G) r7_9 (r9_2 G r2_9) (r2_0 G r0_2))
                                  · exact Or.inr (fast10 186369103389985 0 1 5 4 2 3 7 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_7 b7_9 b9_10 (b10_11 G) (b11_0 G b0_11))
                                · exact Or.inr (fast10 186398731681825 0 1 5 3 7 6 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_3 G b3_5) b3_7 (b7_6 G) b6_8 (b8_9 G) b9_10 (b10_11 G) (b11_0 G b0_11))
                            · exact Or.inr (fast10 132602823853345 0 1 5 3 2 4 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_3 G b3_5) (b3_2 G) b2_4 b4_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_0 G b0_8))
                    · exact Or.inr (fast10 186368951276560 1 5 4 2 3 7 6 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_7 (b7_6 G) b6_9 b9_10 (b10_11 G) (b11_1 G b1_11))
                  · exact Or.inr (fast10 186397829182480 1 7 3 2 4 5 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_3 G b3_7) (b3_2 G) b2_4 (b4_5 G) b5_8 (b8_9 G) b9_10 (b10_11 G) (b11_1 G b1_11))
              · exact Or.inr (fast10 167635260232720 1 5 4 2 3 8 9 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_8 (b8_9 G) b9_10 (b10_11 G) (b11_7 G b7_11) (b7_1 G b1_7))
            · exact Or.inr (fast10 113840794850320 1 5 4 2 3 11 10 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_7 G b7_8) (b7_1 G b1_7))
      · rcases e34 G with r3_10|b3_10
        · rcases e40 G with r4_10|b4_10
          · rcases e52 G with r7_8|b7_8
            · exact Or.inl (fast9 7710624352545 0 1 8 7 6 4 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_7 G r7_8) (r7_6 G) (r6_4 G r4_6) r4_10 (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
            · rcases e33 G with r3_9|b3_9
              · rcases e44 G with r5_8|b5_8
                · exact Or.inl (fast9 7709571516705 0 1 8 5 4 6 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_5 G r5_8) (r5_4 G) r4_6 r6_10 (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
                · rcases e39 G with r4_9|b4_9
                  · exact Or.inl (fast9 7984445229345 0 1 8 9 4 6 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_4 G r4_9) r4_6 r6_10 (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
                  · exact Or.inr (fast10 517983323425 0 1 5 3 2 4 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_3 G b3_5) (b3_2 G) b2_4 b4_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
              · exact Or.inr (fast10 517983200545 0 1 5 4 2 3 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
          · exact Or.inr (fast10 148436656997665 0 1 5 3 2 4 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_3 G b3_5) (b3_2 G) b2_4 b4_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
        · exact Or.inr (fast10 148436656874785 0 1 5 4 2 3 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
    · rcases e58 G with r9_10|b9_10
      · rcases e34 G with r3_10|b3_10
        · rcases e4 G with r0_6|b0_6
          · rcases e44 G with r5_8|b5_8
            · exact Or.inl (fast9 5050973172225 0 2 3 10 6 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_10 (r10_6 G r6_10) (r6_4 G r4_6) (r4_5 G) r5_8 (r8_9 G) (r9_0 G r0_9))
            · rcases e59 G with r9_11|b9_11
              · rcases e21 G with r2_5|b2_5
                · exact Or.inl (fast9 8349454394625 0 6 4 5 2 3 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                · rcases e45 G with r5_9|b5_9
                  · exact Or.inl (fast9 4831997080065 0 2 3 10 8 9 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_10 (r10_8 G r8_10) (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_6 (r6_0 G r0_6))
                  · rcases e40 G with r4_10|b4_10
                    · rcases e52 G with r7_8|b7_8
                      · exact Or.inl (fast9 5052861592065 0 2 3 10 4 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_10 (r10_4 G r4_10) r4_6 (r6_7 G) r7_8 (r8_9 G) (r9_0 G r0_9))
                      · rcases e1 G with r0_3|b0_3
                        · rcases e14 G with r1_6|b1_6
                          · exact Or.inl (fast9 6004414912545 0 1 6 4 10 8 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) r4_10 (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9) (r2_3 G) (r3_0 G r0_3))
                          · rcases e35 G with r3_11|b3_11
                            · rcases e3 G with r0_5|b0_5
                              · exact Or.inl (fast9 78434702733825 0 2 3 11 9 8 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_9 G r9_11) (r9_8 G) r8_10 (r10_4 G r4_10) (r4_5 G) (r5_0 G r0_5))
                              · rcases e39 G with r4_9|b4_9
                                · exact Or.inl (fast9 76373259989505 0 2 3 11 10 8 9 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_4 G r4_9) r4_6 (r6_0 G r0_6))
                                · exact Or.inr (fast10 589545559585 0 1 6 7 3 2 4 9 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_4 b4_9 (b9_8 G) (b8_5 G b5_8) (b5_0 G b0_5))
                            · exact Or.inr (fast10 71031016871440 1 6 7 11 3 2 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_7 G) b7_11 (b11_3 G b3_11) (b3_2 G) b2_4 (b4_5 G) b5_9 (b9_8 G) (b8_1 G b1_8))
                        · rcases e48 G with r6_8|b6_8
                          · rcases e18 G with r1_10|b1_10
                            · rcases e51 G with r6_11|b6_11
                              · rcases e28 G with r3_4|b3_4
                                · exact Or.inl (fast9 3814082237985 0 1 10 4 3 2 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_4 G r4_10) (r4_3 G r3_4) (r3_2 G) r2_9 (r9_8 G) (r8_6 G r6_8) (r6_0 G r0_6))
                                · rcases e22 G with r2_6|b2_6
                                  · rcases e3 G with r0_5|b0_5
                                    · exact Or.inl (fast9 3659439539745 0 1 10 8 9 2 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9) r2_6 (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                                    · rcases e11 G with r1_3|b1_3
                                      · exact Or.inl (fast9 8349500716065 0 1 3 2 6 4 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_6 (r6_4 G r4_6) r4_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                                      · rcases e9 G with r0_11|b0_11
                                        · exact Or.inl (fast9 162208130549025 0 1 10 3 2 6 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_3 G r3_10) (r3_2 G) r2_6 r6_8 (r8_9 G) r9_11 (r11_0 G r0_11))
                                        · exact Or.inr (fast10 176439679071265 0 1 3 2 4 5 9 8 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_4 (b4_5 G) b5_9 (b9_8 G) (b8_7 G b7_8) b7_11 (b11_0 G b0_11))
                                  · exact Or.inr (fast10 290318624545 0 1 8 9 5 4 2 6 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_2 G b2_4) b2_6 (b6_7 G) (b7_3 G b3_7) (b3_0 G b0_3))
                              · exact Or.inr (fast10 105567166703905 0 1 8 7 6 11 5 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_7 G b7_8) (b7_6 G) b6_11 (b11_5 G b5_11) (b5_4 G) (b4_2 G b2_4) (b2_3 G) (b3_0 G b0_3))
                            · exact Or.inr (fast10 73694398949665 0 1 10 11 7 8 5 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_7 G b7_11) b7_8 (b8_5 G b5_8) (b5_4 G) (b4_2 G b2_4) (b2_3 G) (b3_0 G b0_3))
                          · exact Or.inr (fast10 434672019745 0 1 7 6 8 9 5 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_2 G b2_4) (b2_3 G) (b3_0 G b0_3))
                    · rcases e48 G with r6_8|b6_8
                      · rcases e9 G with r0_11|b0_11
                        · rcases e1 G with r0_3|b0_3
                          · rcases e23 G with r2_7|b2_7
                            · exact Or.inl (fast9 132376059482625 0 2 7 6 8 9 11 10 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_7 (r7_6 G) r6_8 (r8_9 G) r9_11 (r11_10 G) (r10_3 G r3_10) (r3_0 G r0_3))
                            · rcases e51 G with r6_11|b6_11
                              · rcases e3 G with r0_5|b0_5
                                · exact Or.inl (fast9 4767541113345 0 2 3 10 9 8 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_10 (r10_9 G r9_10) (r9_8 G) (r8_6 G r6_8) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                                · rcases e14 G with r1_6|b1_6
                                  · exact Or.inl (fast9 167486595036705 0 1 6 8 9 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_10 (r10_11 G) (r11_0 G r0_11))
                                  · exact Or.inr (fast10 167126902461985 0 1 6 7 3 2 4 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_4 b4_10 (b10_11 G) (b11_5 G b5_11) (b5_0 G b0_5))
                              · rcases e5 G with r0_7|b0_7
                                · exact Or.inl (fast9 92803908514305 0 2 3 10 11 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_10 (r10_11 G) (r11_9 G r9_11) (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_0 G r0_7))
                                · exact Or.inr (fast10 148436908655905 0 1 5 3 2 4 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_3 G b3_5) (b3_2 G) b2_4 b4_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
                          · exact Or.inr (fast10 148724254154785 0 1 8 9 5 4 10 11 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_10 (b10_11 G) (b11_7 G b7_11) (b7_3 G b3_7) (b3_0 G b0_3))
                        · exact Or.inr (fast10 186105233696545 0 1 8 9 5 3 2 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) (b5_3 G b3_5) (b3_2 G) b2_4 b4_10 (b10_11 G) (b11_0 G b0_11))
                      · exact Or.inr (fast10 150931429269760 2 3 5 9 8 6 7 11 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 b5_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) b7_11 (b11_10 G) (b10_4 G b4_10) (b4_2 G b2_4))
              · rcases e14 G with r1_6|b1_6
                · rcases e46 G with r5_10|b5_10
                  · exact Or.inl (fast9 7215600924705 0 1 6 4 5 10 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) r5_10 (r10_3 G r3_10) (r3_2 G) r2_9 (r9_0 G r0_9))
                  · exact Or.inr (fast10 149096038216720 1 7 3 2 4 5 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_3 G b3_7) (b3_2 G) b2_4 (b4_5 G) b5_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_1 G b1_8))
                · exact Or.inr (fast10 141399759930640 1 6 7 3 2 4 5 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_4 (b4_5 G) b5_11 (b11_9 G b9_11) (b9_8 G) (b8_1 G b1_8))
          · rcases e45 G with r5_9|b5_9
            · rcases e18 G with r1_10|b1_10
              · rcases e33 G with r3_9|b3_9
                · exact Or.inl (fast9 3779644983585 0 1 10 6 4 5 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_6 G r6_10) (r6_4 G r4_6) (r4_5 G) r5_9 (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
                · rcases e54 G with r7_10|b7_10
                  · exact Or.inl (fast9 3849456060705 0 1 10 7 6 4 5 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_7 G r7_10) (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_9 (r9_2 G r2_9) (r2_0 G r0_2))
                  · exact Or.inr (fast10 132231748145185 0 1 8 9 3 5 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_3 G b3_9) b3_5 b5_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
              · exact Or.inr (fast10 73669868422945 0 1 10 11 5 4 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_7 (b7_6 G) (b6_0 G b0_6))
            · exact Or.inr (fast10 290352170785 0 1 8 9 5 4 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_7 (b7_6 G) (b6_0 G b0_6))
        · rcases e3 G with r0_5|b0_5
          · rcases e53 G with r7_9|b7_9
            · rcases e48 G with r6_8|b6_8
              · rcases e35 G with r3_11|b3_11
                · exact Or.inl (fast9 75892199535105 0 2 3 11 10 8 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_6 G r6_8) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                · rcases e19 G with r1_11|b1_11
                  · exact Or.inl (fast9 57747815008545 0 1 11 10 8 6 7 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_8 G r8_10) (r8_6 G r6_8) (r6_7 G) r7_9 (r9_2 G r2_9) (r2_0 G r0_2))
                  · rcases e59 G with r9_11|b9_11
                    · rcases e8 G with r0_10|b0_10
                      · rcases e28 G with r3_4|b3_4
                        · exact Or.inl (fast9 10412695499265 0 2 3 4 6 7 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_4 r4_6 (r6_7 G) r7_9 (r9_8 G) r8_10 (r10_0 G r0_10))
                        · rcases e32 G with r3_8|b3_8
                          · exact Or.inl (fast9 151133003723265 0 2 3 8 6 7 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 (r8_6 G r6_8) (r6_7 G) r7_9 r9_11 (r11_10 G) (r10_0 G r0_10))
                          · rcases e49 G with r6_9|b6_9
                            · rcases e11 G with r1_3|b1_3
                              · exact Or.inl (fast9 345335411745 0 1 3 2 9 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_9 (r9_7 G r7_9) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                              · rcases e22 G with r2_6|b2_6
                                · rcases e41 G with r4_11|b4_11
                                  · exact Or.inl (fast9 130087103496705 0 2 6 7 9 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_6 (r6_7 G) r7_9 r9_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) (r5_0 G r0_5))
                                  · rcases e39 G with r4_9|b4_9
                                    · rcases e27 G with r2_11|b2_11
                                      · exact Or.inl (fast9 57657345442305 0 2 11 10 6 7 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) r7_9 (r9_4 G r4_9) (r4_5 G) (r5_0 G r0_5))
                                      · rcases e54 G with r7_10|b7_10
                                        · exact Or.inl (fast9 6005498315265 0 2 6 7 10 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_6 (r6_7 G) r7_10 (r10_8 G r8_10) (r8_9 G) (r9_4 G r4_9) (r4_5 G) (r5_0 G r0_5))
                                        · rcases e33 G with r3_9|b3_9
                                          · exact Or.inl (fast9 6893549924865 0 2 3 9 8 10 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_9 (r9_8 G) r8_10 (r10_6 G r6_10) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                                          · exact Or.inr (fast10 74329246566160 1 7 10 11 5 4 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 b7_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_9 (b9_8 G) (b8_1 G b1_8))
                                    · rcases e26 G with r2_10|b2_10
                                      · exact Or.inl (fast9 3661050151425 0 2 10 8 9 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_10 (r10_8 G r8_10) (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                                      · exact Or.inr (fast10 167424806840080 1 5 4 9 8 3 2 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_10 (b10_11 G) (b11_7 G b7_11) (b7_1 G b1_7))
                                · rcases e9 G with r0_11|b0_11
                                  · exact Or.inl (fast9 167569560633345 0 5 4 6 7 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) r4_6 (r6_7 G) r7_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                                  · exact Or.inr (fast10 185819448247585 0 1 5 4 2 6 7 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) b2_6 (b6_7 G) (b7_3 G b3_7) b3_10 (b10_11 G) (b11_0 G b0_11))
                            · exact Or.inr (fast10 176431219037200 1 5 4 2 3 8 9 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) b7_11 (b11_1 G b1_11))
                      · rcases e51 G with r6_11|b6_11
                        · exact Or.inl (fast9 111274140107265 0 2 9 8 10 11 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_9 (r9_8 G) r8_10 (r10_11 G) (r11_6 G r6_11) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                        · exact Or.inr (fast10 169326807377185 0 1 5 4 2 3 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_7 (b7_6 G) b6_11 (b11_10 G) (b10_0 G b0_10))
                    · rcases e30 G with r3_6|b3_6
                      · rcases e8 G with r0_10|b0_10
                        · exact Or.inl (fast9 10411070150145 0 5 4 6 3 2 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) r4_6 (r6_3 G r3_6) (r3_2 G) r2_9 (r9_8 G) r8_10 (r10_0 G r0_10))
                        · exact Or.inr (fast10 99243816097825 0 1 8 9 11 5 4 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_11 (b11_5 G b5_11) (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_10 (b10_0 G b0_10))
                      · exact Or.inr (fast10 141400895345680 1 5 4 2 3 6 7 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_6 (b6_7 G) b7_11 (b11_9 G b9_11) (b9_8 G) (b8_1 G b1_8))
              · exact Or.inr (fast10 129787622544400 1 5 4 2 3 10 11 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) b6_8 (b8_1 G b1_8))
            · exact Or.inr (fast10 130405946840080 1 5 4 2 3 10 11 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_10 (b10_11 G) (b11_7 G b7_11) b7_9 (b9_8 G) (b8_1 G b1_8))
          · rcases e49 G with r6_9|b6_9
            · rcases e52 G with r7_8|b7_8
              · rcases e14 G with r1_6|b1_6
                · rcases e59 G with r9_11|b9_11
                  · exact Or.inl (fast9 130314726803745 0 1 6 7 8 10 11 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_8 r8_10 (r10_11 G) (r11_9 G r9_11) (r9_2 G r2_9) (r2_0 G r0_2))
                  · exact Or.inr (fast10 88250314749985 0 1 8 9 11 7 3 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_11 (b11_7 G b7_11) (b7_3 G b3_7) (b3_2 G) b2_4 (b4_5 G) (b5_0 G b0_5))
                · exact Or.inr (fast10 94559135168545 0 1 6 7 11 10 3 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_4 (b4_5 G) (b5_0 G b0_5))
              · exact Or.inr (fast10 94571969738785 0 1 8 7 11 10 3 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_7 G b7_8) b7_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_4 (b4_5 G) (b5_0 G b0_5))
            · exact Or.inr (fast10 289468413985 0 1 8 9 6 7 3 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_4 (b4_5 G) (b5_0 G b0_5))
      · exact Or.inr (fast10 132604433224720 1 5 4 2 3 7 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_7 b7_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_1 G b1_8))

theorem b910_108 (r0_2 : G.red 0 2) (r4_6 : G.red 4 6) (b1_5 : G.blue 1 5) (b3_7 : G.blue 3 7) (r8_10 : G.red 8 10) (_r0_9 : G.red 0 9) (b5_11 : G.blue 5 11) (b7_11 : G.blue 7 11) (r2_9 : G.red 2 9) (b1_7 : G.blue 1 7) (b2_4 : G.blue 2 4) (b6_10 : G.blue 6 10) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e4 G with r0_6|b0_6
  · rcases e9 G with r0_11|b0_11
    · rcases e32 G with r3_8|b3_8
      · rcases e2 G with r0_4|b0_4
        · rcases e45 G with r5_9|b5_9
          · exact Or.inl (fast9 167430713402625 0 4 5 9 2 3 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) r5_9 (r9_2 G r2_9) (r2_3 G) r3_8 r8_10 (r10_11 G) (r11_0 G r0_11))
          · rcases e57 G with r8_11|b8_11
            · rcases e46 G with r5_10|b5_10
              · exact Or.inl (fast9 94575338729985 0 2 3 8 11 10 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 r8_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) r4_6 (r6_0 G r0_6))
              · rcases e54 G with r7_10|b7_10
                · exact Or.inl (fast9 94577193726465 0 2 3 8 11 10 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 r8_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
                · rcases e23 G with r2_7|b2_7
                  · exact Or.inl (fast9 167156956423425 0 4 6 7 2 3 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 r4_6 (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_8 r8_10 (r10_11 G) (r11_0 G r0_11))
                  · rcases e30 G with r3_6|b3_6
                    · exact Or.inl (fast9 167568199533825 0 4 6 3 2 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 r4_6 (r6_3 G r3_6) (r3_2 G) r2_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                    · rcases e52 G with r7_8|b7_8
                      · rcases e59 G with r9_11|b9_11
                        · rcases e8 G with r0_10|b0_10
                          · exact Or.inl (fast9 151132148094465 0 6 7 8 3 2 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_7 G) r7_8 (r8_3 G r3_8) (r3_2 G) r2_9 r9_11 (r11_10 G) (r10_0 G r0_10))
                          · exact Or.inr (fast10 169327059035425 0 1 5 4 2 3 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_6 (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
                        · rcases e11 G with r1_3|b1_3
                          · exact Or.inl (fast9 371381056545 0 1 3 2 9 8 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
                          · exact Or.inr (fast10 132356553057040 1 3 2 4 5 9 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_4 (b4_5 G) b5_9 b9_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_1 G b1_7))
                      · exact Or.inr (fast10 92940468363520 2 3 6 10 11 7 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_6 b6_10 (b10_11 G) (b11_7 G b7_11) b7_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_2 G b2_4))
            · exact Or.inr (fast10 111631377506560 2 3 7 6 10 11 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 (b7_6 G) b6_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_2 G b2_4))
        · exact Or.inr (fast10 75868285864225 0 1 5 11 10 6 7 3 2 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_4 (b4_0 G b0_4))
      · rcases e53 G with r7_9|b7_9
        · rcases e58 G with r9_10|b9_10
          · rcases e1 G with r0_3|b0_3
            · rcases e46 G with r5_10|b5_10
              · exact Or.inl (fast9 167333091213825 0 2 9 7 6 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_9 (r9_7 G r7_9) (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_10 (r10_11 G) (r11_0 G r0_11))
              · rcases e2 G with r0_4|b0_4
                · rcases e29 G with r3_5|b3_5
                  · exact Or.inl (fast9 167608501673985 0 3 5 4 6 7 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 r3_5 (r5_4 G) r4_6 (r6_7 G) r7_9 r9_10 (r10_11 G) (r11_0 G r0_11))
                  · rcases e35 G with r3_11|b3_11
                    · exact Or.inl (fast9 76375406948865 0 2 3 11 10 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_0 G r0_6))
                    · rcases e3 G with r0_5|b0_5
                      · exact Or.inl (fast9 167569560633345 0 5 4 6 7 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) r4_6 (r6_7 G) r7_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                      · exact Or.inr (fast10 111051557926945 0 1 7 6 10 11 3 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_4 (b4_5 G) (b5_0 G b0_5))
                · exact Or.inr (fast10 75868285864225 0 1 5 11 10 6 7 3 2 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_4 (b4_0 G b0_4))
            · exact Or.inr (fast10 111051554728225 0 1 7 6 10 11 5 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_2 G b2_4) (b2_3 G) (b3_0 G b0_3))
          · exact Or.inr (fast10 9305736827920 1 5 4 2 3 8 9 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_8 (b8_9 G) b9_10 (b10_6 G b6_10) (b6_7 G) (b7_1 G b1_7))
        · exact Or.inr (fast10 148723285500160 2 3 8 9 7 6 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) b6_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_2 G b2_4))
    · exact Or.inr (fast10 185819481793825 0 1 5 4 2 3 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_7 (b7_6 G) b6_10 (b10_11 G) (b11_0 G b0_11))
  · exact Or.inr (fast10 150635143259425 0 1 5 4 2 3 7 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_7 b7_11 (b11_10 G) (b10_6 G b6_10) (b6_0 G b0_6))

theorem b910_109 (r0_2 : G.red 0 2) (r4_6 : G.red 4 6) (b1_5 : G.blue 1 5) (b3_7 : G.blue 3 7) (r8_10 : G.red 8 10) (r0_9 : G.red 0 9) (b5_11 : G.blue 5 11) (b7_11 : G.blue 7 11) (b2_9 : G.blue 2 9) (r6_10 : G.red 6 10) (r4_8 : G.red 4 8) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e29 G with r3_5|b3_5
  · exact Or.inl (fast9 8349521621505 0 2 3 5 4 6 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_5 (r5_4 G) r4_6 r6_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
  · rcases e16 G with r1_8|b1_8
    · rcases e35 G with r3_11|b3_11
      · exact Or.inl (fast9 129755341162785 0 1 8 4 6 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_4 G r4_8) r4_6 r6_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
      · rcases e15 G with r1_7|b1_7
        · rcases e28 G with r3_4|b3_4
          · exact Or.inl (fast9 5524200851745 0 1 7 6 10 8 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_10 (r10_8 G r8_10) (r8_4 G r4_8) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
          · rcases e8 G with r0_10|b0_10
            · rcases e21 G with r2_5|b2_5
              · exact Or.inl (fast9 5524209207585 0 1 7 6 10 8 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_10 (r10_8 G r8_10) (r8_4 G r4_8) (r4_5 G) (r5_2 G r2_5) (r2_0 G r0_2))
              · rcases e46 G with r5_10|b5_10
                · exact Or.inl (fast9 8350295457825 0 1 7 6 4 5 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                · rcases e59 G with r9_11|b9_11
                  · exact Or.inl (fast9 151140771889185 0 1 7 6 4 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) r4_8 (r8_9 G) r9_11 (r11_10 G) (r10_0 G r0_10))
                  · rcases e4 G with r0_6|b0_6
                    · rcases e41 G with r4_11|b4_11
                      · exact Or.inl (fast9 113903405432865 0 1 7 6 4 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) r4_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                      · rcases e6 G with r0_8|b0_8
                        · rcases e27 G with r2_11|b2_11
                          · exact Or.inl (fast9 148460712298785 0 1 7 6 4 8 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) r4_8 r8_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
                          · rcases e48 G with r6_8|b6_8
                            · rcases e33 G with r3_9|b3_9
                              · exact Or.inl (fast9 507678918945 0 1 7 6 4 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) r4_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
                              · rcases e34 G with r3_10|b3_10
                                · exact Or.inl (fast9 7723223976225 0 1 7 6 4 8 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) r4_8 r8_10 (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
                                · rcases e57 G with r8_11|b8_11
                                  · rcases e45 G with r5_9|b5_9
                                    · exact Or.inl (fast9 10411879759905 0 1 7 6 4 5 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_9 (r9_8 G) r8_10 (r10_0 G r0_10))
                                    · rcases e43 G with r5_7|b5_7
                                      · exact Or.inl (fast9 150664068268065 0 1 7 5 4 6 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) (r5_4 G) r4_6 r6_8 r8_11 (r11_10 G) (r10_0 G r0_10))
                                      · rcases e3 G with r0_5|b0_5
                                        · exact Or.inl (fast9 111081621553185 0 1 7 6 10 11 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_10 (r10_11 G) (r11_8 G r8_11) (r8_4 G r4_8) (r4_5 G) (r5_0 G r0_5))
                                        · rcases e14 G with r1_6|b1_6
                                          · rcases e11 G with r1_3|b1_3
                                            · exact Or.inl (fast9 130395291005505 0 2 3 1 6 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) (r3_1 G r1_3) r1_6 r6_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_0 G r0_9))
                                            · rcases e30 G with r3_6|b3_6
                                              · exact Or.inl (fast9 150664567075425 0 2 3 6 7 1 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_6 (r6_7 G) (r7_1 G r1_7) r1_8 r8_11 (r11_10 G) (r10_0 G r0_10))
                                              · rcases e52 G with r7_8|b7_8
                                                · rcases e44 G with r5_8|b5_8
                                                  · exact Or.inl (fast9 150664036810785 0 1 7 6 4 5 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_8 r8_11 (r11_10 G) (r10_0 G r0_10))
                                                  · rcases e5 G with r0_7|b0_7
                                                    · rcases e40 G with r4_10|b4_10
                                                      · exact Or.inl (fast9 130396079849505 0 1 7 6 4 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) r4_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_0 G r0_9))
                                                      · exact Or.inr (fast10 95284982391040 2 3 6 7 11 10 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_6 (b6_7 G) b7_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_8 (b8_9 G) (b9_2 G b2_9))
                                                    · exact Or.inr (fast10 158701733819425 0 1 3 2 9 8 5 4 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_11 (b11_7 G b7_11) (b7_0 G b0_7))
                                                · exact Or.inr (fast10 141108745679905 0 1 3 2 9 8 7 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_9 (b9_8 G) (b8_7 G b7_8) b7_11 (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
                                          · exact Or.inr (fast10 141219659863585 0 1 6 7 3 2 9 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_9 b9_11 (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
                                  · rcases e5 G with r0_7|b0_7
                                    · rcases e14 G with r1_6|b1_6
                                      · rcases e42 G with r5_6|b5_6
                                        · rcases e19 G with r1_11|b1_11
                                          · exact Or.inl (fast9 57827530309665 0 1 11 10 6 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_6 G r6_10) (r6_5 G r5_6) (r5_4 G) r4_8 (r8_9 G) (r9_0 G r0_9))
                                          · rcases e11 G with r1_3|b1_3
                                            · exact Or.inl (fast9 652925678145 0 2 3 1 6 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) (r3_1 G r1_3) r1_6 (r6_5 G r5_6) (r5_4 G) r4_8 (r8_9 G) (r9_0 G r0_9))
                                            · rcases e37 G with r4_7|b4_7
                                              · exact Or.inl (fast9 8350327898145 0 1 7 4 5 6 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_4 G r4_7) (r4_5 G) r5_6 r6_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                                              · rcases e9 G with r0_11|b0_11
                                                · exact Or.inl (fast9 167156710244385 0 1 7 6 5 4 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_5 G r5_6) (r5_4 G) r4_8 r8_10 (r10_11 G) (r11_0 G r0_11))
                                                · exact Or.inr (fast10 176511616575265 0 1 5 4 7 3 2 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_7 (b7_3 G b3_7) (b3_2 G) b2_9 (b9_8 G) b8_11 (b11_0 G b0_11))
                                        · rcases e40 G with r4_10|b4_10
                                          · rcases e45 G with r5_9|b5_9
                                            · exact Or.inl (fast9 10411879759905 0 1 7 6 4 5 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_9 (r9_8 G) r8_10 (r10_0 G r0_10))
                                            · rcases e9 G with r0_11|b0_11
                                              · exact Or.inl (fast9 167277534576705 0 9 8 1 7 6 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_9 (r9_8 G) (r8_1 G r1_8) r1_7 (r7_6 G) (r6_4 G r4_6) r4_10 (r10_11 G) (r11_0 G r0_11))
                                              · exact Or.inr (fast10 176511683421985 0 1 5 6 7 3 2 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_9 (b9_8 G) b8_11 (b11_0 G b0_11))
                                          · exact Or.inr (fast10 149160797282560 2 3 7 6 5 4 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_2 G b2_9))
                                      · exact Or.inr (fast10 141182455989520 1 5 4 3 2 9 8 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_9 (b9_8 G) b8_11 (b11_7 G b7_11) (b7_6 G) (b6_1 G b1_6))
                                    · exact Or.inr (fast10 158847758259745 0 1 5 4 3 2 9 8 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_9 (b9_8 G) b8_11 (b11_7 G b7_11) (b7_0 G b0_7))
                            · exact Or.inr (fast10 111778541543680 2 3 4 5 10 11 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 (b4_5 G) b5_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) b6_8 (b8_9 G) (b9_2 G b2_9))
                        · exact Or.inr (fast10 88623969237025 0 1 5 4 11 7 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_7 G b7_11) (b7_3 G b3_7) (b3_2 G) b2_9 (b9_8 G) (b8_0 G b0_8))
                    · exact Or.inr (fast10 141221111813665 0 1 5 4 3 2 9 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_9 b9_11 (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
            · rcases e44 G with r5_8|b5_8
              · rcases e39 G with r4_9|b4_9
                · exact Or.inl (fast9 6142683512865 0 1 7 6 10 8 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_10 (r10_8 G r8_10) (r8_5 G r5_8) (r5_4 G) r4_9 (r9_0 G r0_9))
                · exact Or.inr (fast10 169670538982945 0 1 5 4 9 2 3 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_2 G b2_9) (b2_3 G) b3_7 b7_11 (b11_10 G) (b10_0 G b0_10))
              · exact Or.inr (fast10 169687718589985 0 1 5 8 9 2 3 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_7 b7_11 (b11_10 G) (b10_0 G b0_10))
        · rcases e39 G with r4_9|b4_9
          · rcases e34 G with r3_10|b3_10
            · exact Or.inl (fast9 7984445229345 0 1 8 9 4 6 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_4 G r4_9) r4_6 r6_10 (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
            · rcases e52 G with r7_8|b7_8
              · rcases e41 G with r4_11|b4_11
                · exact Or.inl (fast9 130374890422305 0 1 8 7 6 10 11 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_7 G r7_8) (r7_6 G) r6_10 (r10_11 G) (r11_4 G r4_11) r4_9 (r9_0 G r0_9))
                · rcases e6 G with r0_8|b0_8
                  · rcases e19 G with r1_11|b1_11
                    · exact Or.inl (fast9 57824839729185 0 1 11 10 6 7 8 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) r7_8 (r8_4 G r4_8) r4_9 (r9_0 G r0_9))
                    · rcases e48 G with r6_8|b6_8
                      · rcases e44 G with r5_8|b5_8
                        · rcases e27 G with r2_11|b2_11
                          · exact Or.inl (fast9 148447059839265 0 1 8 5 4 6 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_5 G r5_8) (r5_4 G) r4_6 r6_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
                          · rcases e49 G with r6_9|b6_9
                            · rcases e9 G with r0_11|b0_11
                              · exact Or.inl (fast9 167551091146785 0 1 8 5 4 9 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_5 G r5_8) (r5_4 G) r4_9 (r9_6 G r6_9) r6_10 (r10_11 G) (r11_0 G r0_11))
                              · rcases e28 G with r3_4|b3_4
                                · exact Or.inl (fast9 426359884065 0 1 8 7 6 9 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_7 G r7_8) (r7_6 G) r6_9 (r9_4 G r4_9) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
                                · rcases e57 G with r8_11|b8_11
                                  · rcases e53 G with r7_9|b7_9
                                    · rcases e18 G with r1_10|b1_10
                                      · exact Or.inl (fast9 3944197128225 0 1 10 6 7 8 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_6 G r6_10) (r6_7 G) r7_8 (r8_5 G r5_8) (r5_4 G) r4_9 (r9_0 G r0_9))
                                      · rcases e22 G with r2_6|b2_6
                                        · exact Or.inl (fast9 427219552545 0 1 8 5 4 9 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_5 G r5_8) (r5_4 G) r4_9 (r9_7 G r7_9) (r7_6 G) (r6_2 G r2_6) (r2_0 G r0_2))
                                        · rcases e3 G with r0_5|b0_5
                                          · exact Or.inl (fast9 4893672210465 0 1 8 10 6 7 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_10 (r10_6 G r6_10) (r6_7 G) r7_9 (r9_4 G r4_9) (r4_5 G) (r5_0 G r0_5))
                                          · exact Or.inr (fast10 148434953266465 0 1 7 6 2 3 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
                                    · rcases e14 G with r1_6|b1_6
                                      · exact Or.inl (fast9 93003280023585 0 1 6 10 11 8 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_10 (r10_11 G) (r11_8 G r8_11) (r8_5 G r5_8) (r5_4 G) r4_9 (r9_0 G r0_9))
                                      · exact Or.inr (fast10 176266591893025 0 1 6 7 9 2 3 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_9 (b9_2 G b2_9) (b2_3 G) b3_4 (b4_5 G) b5_11 (b11_0 G b0_11))
                                  · rcases e3 G with r0_5|b0_5
                                    · rcases e53 G with r7_9|b7_9
                                      · exact Or.inl (fast9 4893672210465 0 1 8 10 6 7 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_10 (r10_6 G r6_10) (r6_7 G) r7_9 (r9_4 G r4_9) (r4_5 G) (r5_0 G r0_5))
                                      · rcases e30 G with r3_6|b3_6
                                        · exact Or.inl (fast9 425323759905 0 1 8 5 4 9 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_5 G r5_8) (r5_4 G) r4_9 (r9_6 G r6_9) (r6_3 G r3_6) (r3_2 G) (r2_0 G r0_2))
                                        · exact Or.inr (fast10 176512254103585 0 1 5 4 3 6 7 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) b3_6 (b6_7 G) b7_9 (b9_8 G) b8_11 (b11_0 G b0_11))
                                    · exact Or.inr (fast10 141180686386465 0 1 7 3 2 9 8 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_3 G b3_7) (b3_2 G) b2_9 (b9_8 G) b8_11 (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
                            · exact Or.inr (fast10 76418895800080 1 5 4 11 10 3 2 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_9 (b9_6 G b6_9) (b6_7 G) (b7_1 G b1_7))
                        · rcases e9 G with r0_11|b0_11
                          · rcases e30 G with r3_6|b3_6
                            · exact Or.inl (fast9 167568216502785 0 2 3 6 4 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_6 (r6_4 G r4_6) r4_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                            · exact Or.inr (fast10 176364838274320 1 7 6 3 2 9 8 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_11 (b11_1 G b1_11))
                          · exact Or.inr (fast10 176365056378145 0 1 7 3 2 9 8 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_3 G b3_7) (b3_2 G) b2_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_11 (b11_0 G b0_11))
                      · exact Or.inr (fast10 70886977918480 1 5 4 11 3 2 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_11 (b11_3 G b3_11) (b3_2 G) b2_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_1 G b1_7))
                  · exact Or.inr (fast10 88623969237025 0 1 5 4 11 7 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_7 G b7_11) (b7_3 G b3_7) (b3_2 G) b2_9 (b9_8 G) (b8_0 G b0_8))
              · rcases e41 G with r4_11|b4_11
                · rcases e5 G with r0_7|b0_7
                  · exact Or.inl (fast9 113540010934305 0 1 8 9 4 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_4 G r4_9) r4_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_0 G r0_7))
                  · exact Or.inr (fast10 76457400362785 0 1 5 11 10 3 2 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_9 (b9_8 G) (b8_7 G b7_8) (b7_0 G b0_7))
                · exact Or.inr (fast10 76457399510800 1 5 4 11 10 3 2 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_9 (b9_8 G) (b8_7 G b7_8) (b7_1 G b1_7))
          · rcases e9 G with r0_11|b0_11
            · rcases e54 G with r7_10|b7_10
              · rcases e48 G with r6_8|b6_8
                · rcases e28 G with r3_4|b3_4
                  · exact Or.inl (fast9 4412374747425 0 1 8 10 7 6 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_10 (r10_7 G r7_10) (r7_6 G) (r6_4 G r4_6) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
                  · rcases e21 G with r2_5|b2_5
                    · exact Or.inl (fast9 4412383103265 0 1 8 10 7 6 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_10 (r10_7 G r7_10) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5) (r2_0 G r0_2))
                    · rcases e18 G with r1_10|b1_10
                      · rcases e43 G with r5_7|b5_7
                        · exact Or.inl (fast9 167140385882145 0 1 8 4 5 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_4 G r4_8) (r4_5 G) r5_7 (r7_6 G) r6_10 (r10_11 G) (r11_0 G r0_11))
                        · rcases e30 G with r3_6|b3_6
                          · exact Or.inl (fast9 7251314094705 0 2 3 6 7 10 1 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_6 (r6_7 G) r7_10 (r10_1 G r1_10) r1_8 (r8_9 G) (r9_0 G r0_9))
                          · rcases e6 G with r0_8|b0_8
                            · rcases e45 G with r5_9|b5_9
                              · exact Or.inl (fast9 167413653307425 0 1 8 9 5 4 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_6 r6_10 (r10_11 G) (r11_0 G r0_11))
                              · rcases e8 G with r0_10|b0_10
                                · rcases e33 G with r3_9|b3_9
                                  · exact Or.inl (fast9 3805408495905 0 1 10 6 4 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_6 G r6_10) (r6_4 G r4_6) r4_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
                                  · rcases e3 G with r0_5|b0_5
                                    · exact Or.inl (fast9 7251316375665 0 5 4 6 7 10 1 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) r4_6 (r6_7 G) r7_10 (r10_1 G r1_10) r1_8 (r8_9 G) (r9_0 G r0_9))
                                    · rcases e34 G with r3_10|b3_10
                                      · exact Or.inl (fast9 7711161092385 0 1 8 4 6 7 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_4 G r4_8) r4_6 (r6_7 G) r7_10 (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
                                      · exact Or.inr (fast10 76416874538785 0 1 7 11 10 3 2 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_9 (b9_4 G b4_9) (b4_5 G) (b5_0 G b0_5))
                                · exact Or.inr (fast10 169670538982945 0 1 5 4 9 2 3 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_2 G b2_9) (b2_3 G) b3_7 b7_11 (b11_10 G) (b10_0 G b0_10))
                            · exact Or.inr (fast10 71031615158305 0 1 5 11 7 6 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_11 (b11_7 G b7_11) (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_9 (b9_8 G) (b8_0 G b0_8))
                      · rcases e30 G with r3_6|b3_6
                        · rcases e24 G with r2_8|b2_8
                          · exact Or.inl (fast9 167140632056865 0 1 8 2 3 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) (r2_3 G) r3_6 (r6_7 G) r7_10 (r10_11 G) (r11_0 G r0_11))
                          · exact Or.inr (fast10 169623293228560 1 5 4 9 8 2 3 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_7 b7_11 (b11_10 G) (b10_1 G b1_10))
                        · exact Or.inr (fast10 169601935828240 1 5 4 9 2 3 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_9 (b9_2 G b2_9) (b2_3 G) b3_6 (b6_7 G) b7_11 (b11_10 G) (b10_1 G b1_10))
                · rcases e34 G with r3_10|b3_10
                  · exact Or.inl (fast9 7711161092385 0 1 8 4 6 7 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_4 G r4_8) r4_6 (r6_7 G) r7_10 (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
                  · exact Or.inr (fast10 57692838188560 1 5 11 10 3 2 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 b5_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_1 G b1_7))
              · rcases e6 G with r0_8|b0_8
                · rcases e3 G with r0_5|b0_5
                  · rcases e24 G with r2_8|b2_8
                    · rcases e30 G with r3_6|b3_6
                      · exact Or.inl (fast9 167155901617665 0 5 4 6 3 2 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) r4_6 (r6_3 G r3_6) (r3_2 G) r2_8 r8_10 (r10_11 G) (r11_0 G r0_11))
                      · rcases e18 G with r1_10|b1_10
                        · rcases e57 G with r8_11|b8_11
                          · rcases e23 G with r2_7|b2_7
                            · exact Or.inl (fast9 3330018903585 0 1 10 6 7 2 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_6 G r6_10) (r6_7 G) (r7_2 G r2_7) r2_8 (r8_4 G r4_8) (r4_5 G) (r5_0 G r0_5))
                            · rcases e28 G with r3_4|b3_4
                              · exact Or.inl (fast9 167138770179105 0 1 8 2 3 4 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) (r2_3 G) r3_4 r4_6 r6_10 (r10_11 G) (r11_0 G r0_11))
                              · rcases e53 G with r7_9|b7_9
                                · exact Or.inl (fast9 3742335762465 0 1 10 6 7 9 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_6 G r6_10) (r6_7 G) r7_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) (r5_0 G r0_5))
                                · rcases e1 G with r0_3|b0_3
                                  · exact Or.inl (fast9 94575307268865 0 3 2 8 11 10 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_8 r8_11 (r11_10 G) (r10_6 G r6_10) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                                  · exact Or.inr (fast10 92909544646945 0 1 7 10 11 5 4 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_9 (b9_2 G b2_9) (b2_3 G) (b3_0 G b0_3))
                          · rcases e5 G with r0_7|b0_7
                            · rcases e1 G with r0_3|b0_3
                              · rcases e21 G with r2_5|b2_5
                                · exact Or.inl (fast9 167138775401505 0 1 8 2 5 4 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) r2_5 (r5_4 G) r4_6 r6_10 (r10_11 G) (r11_0 G r0_11))
                                · exact Or.inr (fast10 111631630147840 2 3 6 7 10 11 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_6 (b6_7 G) b7_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_2 G b2_5))
                              · exact Or.inr (fast10 123516971425825 0 1 5 4 9 8 11 7 6 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_8 G) b8_11 (b11_7 G b7_11) (b7_6 G) (b6_3 G b3_6) (b3_0 G b0_3))
                            · exact Or.inr (fast10 151078162154785 0 1 5 3 2 9 8 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_3 G b3_5) (b3_2 G) b2_9 (b9_8 G) b8_11 (b11_10 G) (b10_7 G b7_10) (b7_0 G b0_7))
                        · exact Or.inr (fast10 169601935828240 1 5 4 9 2 3 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_9 (b9_2 G b2_9) (b2_3 G) b3_6 (b6_7 G) b7_11 (b11_10 G) (b10_1 G b1_10))
                    · exact Or.inr (fast10 150932132427280 1 5 4 9 8 2 3 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_11 (b11_10 G) (b10_7 G b7_10) (b7_1 G b1_7))
                  · exact Or.inr (fast10 92909548955425 0 1 7 10 11 3 2 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_9 (b9_4 G b4_9) (b4_5 G) (b5_0 G b0_5))
                · exact Or.inr (fast10 76529341069345 0 1 5 11 10 7 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_11 (b11_10 G) (b10_7 G b7_10) (b7_3 G b3_7) (b3_2 G) b2_9 (b9_8 G) (b8_0 G b0_8))
            · rcases e30 G with r3_6|b3_6
              · rcases e46 G with r5_10|b5_10
                · exact Or.inl (fast9 6610077649185 0 1 8 4 5 10 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_4 G r4_8) (r4_5 G) r5_10 (r10_6 G r6_10) (r6_3 G r3_6) (r3_2 G) (r2_0 G r0_2))
                · exact Or.inr (fast10 186230596125985 0 1 7 3 2 9 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_3 G b3_7) (b3_2 G) b2_9 (b9_4 G b4_9) (b4_5 G) b5_10 (b10_11 G) (b11_0 G b0_11))
              · exact Or.inr (fast10 176268011402785 0 1 5 4 9 2 3 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_2 G b2_9) (b2_3 G) b3_6 (b6_7 G) b7_11 (b11_0 G b0_11))
    · rcases e41 G with r4_11|b4_11
      · rcases e30 G with r3_6|b3_6
        · exact Or.inl (fast9 113902600139265 0 2 3 6 4 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_6 (r6_4 G r4_6) r4_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
        · rcases e54 G with r7_10|b7_10
          · rcases e4 G with r0_6|b0_6
            · rcases e12 G with r1_4|b1_4
              · rcases e33 G with r3_9|b3_9
                · exact Or.inl (fast9 6004431620385 0 1 4 6 10 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 r6_10 (r10_8 G r8_10) (r8_9 G) (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
                · rcases e43 G with r5_7|b5_7
                  · exact Or.inl (fast9 8350863654945 0 1 4 5 7 6 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_7 (r7_6 G) r6_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                  · rcases e9 G with r0_11|b0_11
                    · rcases e18 G with r1_10|b1_10
                      · rcases e53 G with r7_9|b7_9
                        · exact Or.inl (fast9 167569558536225 0 1 4 6 7 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) r7_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                        · rcases e26 G with r2_10|b2_10
                          · rcases e32 G with r3_8|b3_8
                            · exact Or.inl (fast9 6628544055585 0 1 4 6 7 10 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) r7_10 (r10_8 G r8_10) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                            · rcases e21 G with r2_5|b2_5
                              · exact Or.inl (fast9 8351114330625 0 2 5 4 6 7 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_5 (r5_4 G) r4_6 (r6_7 G) r7_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                              · rcases e28 G with r3_4|b3_4
                                · exact Or.inl (fast9 8351111197185 0 2 3 4 6 7 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_4 r4_6 (r6_7 G) r7_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                                · rcases e8 G with r0_10|b0_10
                                  · rcases e5 G with r0_7|b0_7
                                    · rcases e11 G with r1_3|b1_3
                                      · exact Or.inl (fast9 6150494303265 0 1 3 2 10 6 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_10 (r10_6 G r6_10) (r6_4 G r4_6) r4_8 (r8_9 G) (r9_0 G r0_9))
                                      · rcases e58 G with r9_10|b9_10
                                        · rcases e44 G with r5_8|b5_8
                                          · exact Or.inl (fast9 8132927619105 0 1 4 5 8 9 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_8 (r8_9 G) r9_10 (r10_6 G r6_10) (r6_7 G) (r7_0 G r0_7))
                                          · rcases e35 G with r3_11|b3_11
                                            · exact Or.inl (fast9 164928153683745 0 1 4 6 7 10 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) r7_10 (r10_2 G r2_10) (r2_3 G) r3_11 (r11_0 G r0_11))
                                            · rcases e42 G with r5_6|b5_6
                                              · exact Or.inl (fast9 8351115313185 0 1 4 5 6 7 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_6 (r6_7 G) r7_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                                              · rcases e19 G with r1_11|b1_11
                                                · exact Or.inl (fast9 61127669317665 0 1 11 4 6 7 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_4 G r4_11) r4_6 (r6_7 G) r7_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                                                · exact Or.inr (fast10 176139166700560 1 8 9 2 3 4 5 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_4 (b4_5 G) b5_6 (b6_7 G) b7_11 (b11_1 G b1_11))
                                        · exact Or.inr (fast10 132604516909840 1 5 2 3 6 7 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_2 G b2_5) (b2_3 G) b3_6 (b6_7 G) b7_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_1 G b1_8))
                                    · exact Or.inr (fast10 158620130436385 0 1 8 9 2 3 4 5 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_4 (b4_5 G) b5_11 (b11_7 G b7_11) (b7_0 G b0_7))
                                  · exact Or.inr (fast10 169833747469345 0 1 5 2 3 8 9 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_2 G b2_5) (b2_3 G) b3_8 (b8_9 G) (b9_7 G b7_9) b7_11 (b11_10 G) (b10_0 G b0_10))
                          · exact Or.inr (fast10 57838296655120 1 5 11 10 2 3 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 b5_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_6 (b6_7 G) b7_9 (b9_8 G) (b8_1 G b1_8))
                      · exact Or.inr (fast10 169541527163920 1 8 9 2 3 6 7 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_6 (b6_7 G) (b7_5 G b5_7) b5_11 (b11_10 G) (b10_1 G b1_10))
                    · exact Or.inr (fast10 176211897640225 0 1 8 9 2 3 6 7 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_6 (b6_7 G) (b7_5 G b5_7) b5_11 (b11_0 G b0_11))
              · exact Or.inr (fast10 71031615289360 1 4 5 11 7 6 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_5 G) b5_11 (b11_7 G b7_11) (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_9 (b9_8 G) (b8_1 G b1_8))
            · exact Or.inr (fast10 141027842221345 0 1 8 9 2 3 5 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_5 b5_11 (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
          · exact Or.inr (fast10 57837474576400 1 5 11 10 7 6 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 b5_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_9 (b9_8 G) (b8_1 G b1_8))
      · rcases e30 G with r3_6|b3_6
        · rcases e54 G with r7_10|b7_10
          · rcases e2 G with r0_4|b0_4
            · rcases e14 G with r1_6|b1_6
              · rcases e21 G with r2_5|b2_5
                · exact Or.inl (fast9 652892128545 0 1 6 3 2 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_3 G r3_6) (r3_2 G) r2_5 (r5_4 G) r4_8 (r8_9 G) (r9_0 G r0_9))
                · rcases e27 G with r2_11|b2_11
                  · exact Or.inl (fast9 113284108338465 0 1 6 3 2 11 10 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_3 G r3_6) (r3_2 G) r2_11 (r11_10 G) (r10_8 G r8_10) (r8_4 G r4_8) (r4_0 G r0_4))
                  · rcases e40 G with r4_10|b4_10
                    · exact Or.inl (fast9 7251314553345 0 2 3 6 7 10 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_6 (r6_7 G) r7_10 (r10_4 G r4_10) r4_8 (r8_9 G) (r9_0 G r0_9))
                    · exact Or.inr (fast10 93022014634000 1 5 4 10 11 7 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_10 (b10_11 G) (b11_7 G b7_11) (b7_3 G b3_7) (b3_2 G) b2_9 (b9_8 G) (b8_1 G b1_8))
              · exact Or.inr (fast10 71031014651920 1 6 7 11 4 5 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_7 G) b7_11 (b11_4 G b4_11) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_9 (b9_8 G) (b8_1 G b1_8))
            · exact Or.inr (fast10 141027140330785 0 1 8 9 2 3 7 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_7 b7_11 (b11_5 G b5_11) (b5_4 G) (b4_0 G b0_4))
          · exact Or.inr (fast10 76529340217360 1 5 4 11 10 7 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_11 (b11_10 G) (b10_7 G b7_10) (b7_3 G b3_7) (b3_2 G) b2_9 (b9_8 G) (b8_1 G b1_8))
        · exact Or.inr (fast10 71031614306320 1 5 4 11 7 6 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_11 (b11_7 G b7_11) (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_9 (b9_8 G) (b8_1 G b1_8))

theorem b910_110 (r0_2 : G.red 0 2) (r4_6 : G.red 4 6) (b1_5 : G.blue 1 5) (b3_7 : G.blue 3 7) (r8_10 : G.red 8 10) (r0_9 : G.red 0 9) (b5_11 : G.blue 5 11) (b7_11 : G.blue 7 11) (b2_9 : G.blue 2 9) (r6_10 : G.red 6 10) (b4_8 : G.blue 4 8) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e18 G with r1_10|b1_10
  · rcases e9 G with r0_11|b0_11
    · rcases e29 G with r3_5|b3_5
      · exact Or.inl (fast9 8349521621505 0 2 3 5 4 6 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_5 (r5_4 G) r4_6 r6_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
      · rcases e14 G with r1_6|b1_6
        · rcases e44 G with r5_8|b5_8
          · exact Or.inl (fast9 167276196462705 0 9 8 5 4 6 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) r4_6 (r6_1 G r1_6) r1_10 (r10_11 G) (r11_0 G r0_11))
          · rcases e5 G with r0_7|b0_7
            · rcases e45 G with r5_9|b5_9
              · exact Or.inl (fast9 167568204890145 0 1 6 4 5 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) r5_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
              · rcases e33 G with r3_9|b3_9
                · exact Or.inl (fast9 6895972659825 0 2 3 9 8 10 1 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_9 (r9_8 G) r8_10 (r10_1 G r1_10) r1_6 (r6_7 G) (r7_0 G r0_7))
                · rcases e26 G with r2_10|b2_10
                  · rcases e28 G with r3_4|b3_4
                    · exact Or.inl (fast9 8349467039265 0 1 6 4 3 2 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_3 G r3_4) (r3_2 G) r2_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                    · rcases e21 G with r2_5|b2_5
                      · exact Or.inl (fast9 8349472261665 0 1 6 4 5 2 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5) r2_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                      · rcases e16 G with r1_8|b1_8
                        · rcases e30 G with r3_6|b3_6
                          · exact Or.inl (fast9 7250492015985 0 7 6 3 2 10 1 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_10 (r10_1 G r1_10) r1_8 (r8_9 G) (r9_0 G r0_9))
                          · rcases e46 G with r5_10|b5_10
                            · exact Or.inl (fast9 7250497503345 0 7 6 4 5 10 1 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_10 (r10_1 G r1_10) r1_8 (r8_9 G) (r9_0 G r0_9))
                            · exact Or.inr (fast10 95284981408000 2 3 6 7 11 10 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_6 (b6_7 G) b7_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_8 (b8_9 G) (b9_2 G b2_9))
                        · rcases e8 G with r0_10|b0_10
                          · rcases e4 G with r0_6|b0_6
                            · rcases e30 G with r3_6|b3_6
                              · rcases e40 G with r4_10|b4_10
                                · rcases e43 G with r5_7|b5_7
                                  · exact Or.inl (fast9 6599544882465 0 1 6 3 2 10 4 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_3 G r3_6) (r3_2 G) r2_10 (r10_4 G r4_10) (r4_5 G) r5_7 (r7_0 G r0_7))
                                  · rcases e32 G with r3_8|b3_8
                                    · exact Or.inl (fast9 6150443791905 0 1 6 4 10 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) r4_10 (r10_2 G r2_10) (r2_3 G) r3_8 (r8_9 G) (r9_0 G r0_9))
                                    · rcases e24 G with r2_8|b2_8
                                      · exact Or.inl (fast9 3951454086945 0 1 10 4 6 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_4 G r4_10) r4_6 (r6_3 G r3_6) (r3_2 G) r2_8 (r8_9 G) (r9_0 G r0_9))
                                      · rcases e19 G with r1_11|b1_11
                                        · exact Or.inl (fast9 113902599811665 0 2 3 6 1 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_6 (r6_1 G r1_6) r1_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                                        · rcases e3 G with r0_5|b0_5
                                          · exact Or.inl (fast9 8349485848065 0 5 4 6 3 2 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) r4_6 (r6_3 G r3_6) (r3_2 G) r2_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                                          · exact Or.inr (fast10 53293039048225 0 1 11 7 3 2 9 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_7 G b7_11) (b7_3 G b3_7) (b3_2 G) b2_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_0 G b0_5))
                                · exact Or.inr (fast10 93022014634000 1 5 4 10 11 7 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_10 (b10_11 G) (b11_7 G b7_11) (b7_3 G b3_7) (b3_2 G) b2_9 (b9_8 G) (b8_1 G b1_8))
                              · rcases e46 G with r5_10|b5_10
                                · rcases e19 G with r1_11|b1_11
                                  · rcases e32 G with r3_8|b3_8
                                    · exact Or.inl (fast9 6627190409505 0 1 6 4 5 10 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) r5_10 (r10_8 G r8_10) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                                    · rcases e22 G with r2_6|b2_6
                                      · rcases e35 G with r3_11|b3_11
                                        · exact Or.inl (fast9 113902583043105 0 1 6 2 3 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) (r2_3 G) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                                        · rcases e11 G with r1_3|b1_3
                                          · exact Or.inl (fast9 167125859054625 0 1 3 2 6 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_6 (r6_4 G r4_6) (r4_5 G) r5_10 (r10_11 G) (r11_0 G r0_11))
                                          · rcases e3 G with r0_5|b0_5
                                            · exact Or.inl (fast9 113902602092625 0 5 4 6 1 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) r4_6 (r6_1 G r1_6) r1_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                                            · exact Or.inr (fast10 158619712644385 0 1 8 9 2 3 6 7 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_6 (b6_7 G) b7_11 (b11_5 G b5_11) (b5_0 G b0_5))
                                      · rcases e1 G with r0_3|b0_3
                                        · rcases e3 G with r0_5|b0_5
                                          · exact Or.inl (fast9 92359104144225 0 3 2 10 11 1 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_10 (r10_11 G) (r11_1 G r1_11) r1_6 (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                                          · exact Or.inr (fast10 158619712644385 0 1 8 9 2 3 6 7 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_6 (b6_7 G) b7_11 (b11_5 G b5_11) (b5_0 G b0_5))
                                        · exact Or.inr (fast10 436345284385 0 1 5 4 8 9 2 6 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_9 G) (b9_2 G b2_9) b2_6 (b6_7 G) (b7_3 G b3_7) (b3_0 G b0_3))
                                  · exact Or.inr (fast10 176285190157840 1 5 4 8 9 2 3 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_6 (b6_7 G) b7_11 (b11_1 G b1_11))
                                · exact Or.inr (fast10 74330148993040 1 5 10 11 7 6 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 b5_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_9 (b9_8 G) (b8_1 G b1_8))
                            · exact Or.inr (fast10 436378830625 0 1 5 4 8 9 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_7 (b7_6 G) (b6_0 G b0_6))
                          · exact Or.inr (fast10 169760733294625 0 1 5 4 8 9 3 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_9 G) (b9_3 G b3_9) b3_7 b7_11 (b11_10 G) (b10_0 G b0_10))
                  · rcases e30 G with r3_6|b3_6
                    · rcases e15 G with r1_7|b1_7
                      · exact Or.inl (fast9 8350825722465 0 2 3 6 7 1 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_6 (r6_7 G) (r7_1 G r1_7) r1_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                      · exact Or.inr (fast10 167489231349520 1 5 4 8 9 3 2 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_10 (b10_11 G) (b11_7 G b7_11) (b7_1 G b1_7))
                    · exact Or.inr (fast10 169477384986880 2 9 8 4 5 3 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b2_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_3 G b3_5) b3_6 (b6_7 G) b7_11 (b11_10 G) (b10_2 G b2_10))
            · rcases e30 G with r3_6|b3_6
              · rcases e26 G with r2_10|b2_10
                · rcases e45 G with r5_9|b5_9
                  · exact Or.inl (fast9 9238530492705 0 1 6 4 5 9 8 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) r5_9 (r9_8 G) r8_10 (r10_2 G r2_10) (r2_0 G r0_2))
                  · rcases e11 G with r1_3|b1_3
                    · rcases e52 G with r7_8|b7_8
                      · exact Or.inl (fast9 6152372892705 0 1 3 2 10 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_10 (r10_6 G r6_10) (r6_7 G) r7_8 (r8_9 G) (r9_0 G r0_9))
                      · rcases e19 G with r1_11|b1_11
                        · exact Or.inl (fast9 113902599811665 0 2 3 6 1 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_6 (r6_1 G r1_6) r1_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                        · exact Or.inr (fast10 53286053189665 0 1 11 5 4 8 9 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_5 G b5_11) (b5_4 G) b4_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_7 (b7_0 G b0_7))
                    · exact Or.inr (fast10 158701734802465 0 1 3 2 9 8 4 5 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_11 (b11_7 G b7_11) (b7_0 G b0_7))
                · exact Or.inr (fast10 167562246883105 0 1 5 4 8 9 2 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_9 G) (b9_2 G b2_9) b2_10 (b10_11 G) (b11_7 G b7_11) (b7_0 G b0_7))
              · exact Or.inr (fast10 436630488865 0 1 5 4 8 9 2 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_6 (b6_7 G) (b7_0 G b0_7))
        · rcases e3 G with r0_5|b0_5
          · rcases e34 G with r3_10|b3_10
            · rcases e53 G with r7_9|b7_9
              · exact Or.inl (fast9 3661050150945 0 1 10 8 9 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
              · rcases e35 G with r3_11|b3_11
                · rcases e52 G with r7_8|b7_8
                  · exact Or.inl (fast9 4421259375105 0 2 3 10 8 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_10 (r10_8 G r8_10) (r8_7 G r7_8) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                  · rcases e23 G with r2_7|b2_7
                    · exact Or.inl (fast9 3300272915745 0 1 10 3 2 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_3 G r3_10) (r3_2 G) r2_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                    · rcases e11 G with r1_3|b1_3
                      · rcases e19 G with r1_11|b1_11
                        · exact Or.inl (fast9 94558127403585 0 2 3 1 11 10 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) (r3_1 G r1_3) r1_11 (r11_10 G) (r10_6 G r6_10) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                        · exact Or.inr (fast10 176365090915600 1 6 7 3 2 9 8 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_11 (b11_1 G b1_11))
                      · exact Or.inr (fast10 141036432532240 1 3 2 9 8 4 5 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_11 (b11_7 G b7_11) (b7_6 G) (b6_1 G b1_6))
                · exact Or.inr (fast10 141100851623440 1 5 4 8 9 2 3 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_11 (b11_7 G b7_11) (b7_6 G) (b6_1 G b1_6))
            · rcases e22 G with r2_6|b2_6
              · rcases e17 G with r1_9|b1_9
                · rcases e52 G with r7_8|b7_8
                  · exact Or.inl (fast9 167560683192945 0 2 6 7 8 9 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_6 (r6_7 G) r7_8 (r8_9 G) (r9_1 G r1_9) r1_10 (r10_11 G) (r11_0 G r0_11))
                  · exact Or.inr (fast10 57692586530320 1 5 11 10 3 2 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 b5_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_1 G b1_6))
                · exact Or.inr (fast10 111777370619920 1 6 7 3 10 11 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_7 G) (b7_3 G b3_7) b3_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_8 (b8_9 G) (b9_1 G b1_9))
              · exact Or.inr (fast10 111777370620160 2 6 7 3 10 11 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b2_6 (b6_7 G) (b7_3 G b3_7) b3_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_8 (b8_9 G) (b9_2 G b2_9))
          · exact Or.inr (fast10 516531246625 0 1 6 7 3 2 9 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_0 G b0_5))
    · exact Or.inr (fast10 176358071502625 0 1 5 4 8 9 2 3 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_7 b7_11 (b11_0 G b0_11))
  · exact Or.inr (fast10 169687717738000 1 5 4 8 9 2 3 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_7 b7_11 (b11_10 G) (b10_1 G b1_10))

theorem b910_111 (r0_2 : G.red 0 2) (r4_6 : G.red 4 6) (b1_5 : G.blue 1 5) (b3_7 : G.blue 3 7) (r8_10 : G.red 8 10) (r0_9 : G.red 0 9) (b5_11 : G.blue 5 11) (b7_11 : G.blue 7 11) (b2_9 : G.blue 2 9) (b6_10 : G.blue 6 10) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e38 G with r4_8|b4_8
  · rcases e16 G with r1_8|b1_8
    · rcases e20 G with r2_4|b2_4
      · rcases e54 G with r7_10|b7_10
        · rcases e1 G with r0_3|b0_3
          · exact Or.inl (fast9 4412374751265 0 1 8 10 7 6 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_10 (r10_7 G r7_10) (r7_6 G) (r6_4 G r4_6) (r4_2 G r2_4) (r2_3 G) (r3_0 G r0_3))
          · rcases e48 G with r6_8|b6_8
            · rcases e35 G with r3_11|b3_11
              · exact Or.inl (fast9 129756666300705 0 1 8 6 7 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_6 G r6_8) (r6_7 G) r7_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
              · rcases e41 G with r4_11|b4_11
                · exact Or.inl (fast9 129756666792225 0 1 8 6 7 10 11 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_6 G r6_8) (r6_7 G) r7_10 (r10_11 G) (r11_4 G r4_11) (r4_2 G r2_4) (r2_0 G r0_2))
                · rcases e44 G with r5_8|b5_8
                  · rcases e49 G with r6_9|b6_9
                    · rcases e19 G with r1_11|b1_11
                      · exact Or.inl (fast9 57828882972705 0 1 11 10 7 6 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_4 G r4_6) r4_8 (r8_9 G) (r9_0 G r0_9))
                      · rcases e39 G with r4_9|b4_9
                        · rcases e9 G with r0_11|b0_11
                          · exact Or.inl (fast9 167484229681185 0 1 8 4 9 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_4 G r4_8) r4_9 (r9_6 G r6_9) (r6_7 G) r7_10 (r10_11 G) (r11_0 G r0_11))
                          · rcases e45 G with r5_9|b5_9
                            · exact Or.inl (fast9 5030858391585 0 1 8 10 7 6 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_10 (r10_7 G r7_10) (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_9 (r9_0 G r0_9))
                            · exact Or.inr (fast10 186094359438625 0 1 5 9 2 3 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_9 (b9_2 G b2_9) (b2_3 G) b3_7 (b7_6 G) b6_10 (b10_11 G) (b11_0 G b0_11))
                        · exact Or.inr (fast10 186094358586640 1 5 4 9 2 3 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_9 (b9_2 G b2_9) (b2_3 G) b3_7 (b7_6 G) b6_10 (b10_11 G) (b11_1 G b1_11))
                    · exact Or.inr (fast10 88512417540385 0 1 5 4 11 7 6 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_7 G b7_11) (b7_6 G) b6_9 (b9_2 G b2_9) (b2_3 G) (b3_0 G b0_3))
                  · exact Or.inr (fast10 111777405149440 2 3 7 6 10 11 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 (b7_6 G) b6_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_8 (b8_9 G) (b9_2 G b2_9))
            · exact Or.inr (fast10 70950010792225 0 1 5 11 7 6 8 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_11 (b11_7 G b7_11) (b7_6 G) b6_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) (b3_0 G b0_3))
        · rcases e1 G with r0_3|b0_3
          · rcases e51 G with r6_11|b6_11
            · exact Or.inl (fast9 92371962796065 0 1 8 10 11 6 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_10 (r10_11 G) (r11_6 G r6_11) (r6_4 G r4_6) (r4_2 G r2_4) (r2_3 G) (r3_0 G r0_3))
            · rcases e44 G with r5_8|b5_8
              · rcases e15 G with r1_7|b1_7
                · exact Or.inl (fast9 654529799025 0 3 2 4 6 7 1 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_4 r4_6 (r6_7 G) (r7_1 G r1_7) r1_8 (r8_9 G) (r9_0 G r0_9))
                · rcases e39 G with r4_9|b4_9
                  · rcases e35 G with r3_11|b3_11
                    · exact Or.inl (fast9 92990337476385 0 1 8 10 11 3 2 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_4 r4_9 (r9_0 G r0_9))
                    · rcases e23 G with r2_7|b2_7
                      · exact Or.inl (fast9 14869174305 0 1 8 5 4 6 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_5 G r5_8) (r5_4 G) r4_6 (r6_7 G) (r7_2 G r2_7) (r2_3 G) (r3_0 G r0_3))
                      · rcases e6 G with r0_8|b0_8
                        · rcases e28 G with r3_4|b3_4
                          · rcases e19 G with r1_11|b1_11
                            · exact Or.inl (fast9 57196086269985 0 1 11 10 8 5 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_8 G r8_10) (r8_5 G r5_8) (r5_4 G) (r4_2 G r2_4) (r2_3 G) (r3_0 G r0_3))
                            · rcases e45 G with r5_9|b5_9
                              · rcases e27 G with r2_11|b2_11
                                · exact Or.inl (fast9 92990337480225 0 1 8 10 11 2 3 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) r3_4 r4_9 (r9_0 G r0_9))
                                · rcases e59 G with r9_11|b9_11
                                  · exact Or.inl (fast9 92784178993185 0 1 8 10 11 9 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_10 (r10_11 G) (r11_9 G r9_11) (r9_4 G r4_9) (r4_2 G r2_4) (r2_3 G) (r3_0 G r0_3))
                                  · rcases e43 G with r5_7|b5_7
                                    · exact Or.inl (fast9 14332434465 0 1 8 5 7 6 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_5 G r5_8) r5_7 (r7_6 G) (r6_4 G r4_6) (r4_2 G r2_4) (r2_3 G) (r3_0 G r0_3))
                                    · rcases e17 G with r1_9|b1_9
                                      · rcases e48 G with r6_8|b6_8
                                        · rcases e53 G with r7_9|b7_9
                                          · exact Or.inl (fast9 426611546145 0 1 8 6 7 9 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_6 G r6_8) (r6_7 G) r7_9 (r9_4 G r4_9) (r4_2 G r2_4) (r2_3 G) (r3_0 G r0_3))
                                          · rcases e5 G with r0_7|b0_7
                                            · exact Or.inl (fast9 444937286145 0 2 3 4 5 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_4 (r4_5 G) r5_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_0 G r0_7))
                                            · rcases e29 G with r3_5|b3_5
                                              · exact Or.inl (fast9 223429953825 0 1 9 8 6 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_6 G r6_8) (r6_4 G r4_6) (r4_5 G) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
                                              · exact Or.inr (fast10 132356550706465 0 1 5 3 2 9 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_3 G b3_5) (b3_2 G) b2_9 b9_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_0 G b0_7))
                                        · rcases e29 G with r3_5|b3_5
                                          · rcases e5 G with r0_7|b0_7
                                            · exact Or.inl (fast9 15439713825 0 1 8 5 3 2 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_5 G r5_8) (r5_3 G r3_5) (r3_2 G) r2_4 r4_6 (r6_7 G) (r7_0 G r0_7))
                                            · exact Or.inr (fast10 70886978770465 0 1 5 11 3 2 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_11 (b11_3 G b3_11) (b3_2 G) b2_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_0 G b0_7))
                                          · exact Or.inr (fast10 186189099316240 1 5 3 2 9 8 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_3 G b3_5) (b3_2 G) b2_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) b7_10 (b10_11 G) (b11_1 G b1_11))
                                      · rcases e41 G with r4_11|b4_11
                                        · rcases e3 G with r0_5|b0_5
                                          · exact Or.inl (fast9 95137830285825 0 2 3 4 11 10 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_4 r4_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_5 G r5_9) (r5_0 G r0_5))
                                          · exact Or.inr (fast10 167333664412705 0 1 9 2 3 7 6 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_2 G b2_9) (b2_3 G) b3_7 (b7_6 G) b6_10 (b10_11 G) (b11_5 G b5_11) (b5_0 G b0_5))
                                        · exact Or.inr (fast10 76555479124240 1 5 4 11 10 6 7 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_9 (b9_1 G b1_9))
                              · rcases e5 G with r0_7|b0_7
                                · rcases e27 G with r2_11|b2_11
                                  · exact Or.inl (fast9 92990337480225 0 1 8 10 11 2 3 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) r3_4 r4_9 (r9_0 G r0_9))
                                  · rcases e9 G with r0_11|b0_11
                                    · rcases e24 G with r2_8|b2_8
                                      · exact Or.inl (fast9 167156419679745 0 7 6 4 3 2 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_6 G) (r6_4 G r4_6) (r4_3 G r3_4) (r3_2 G) r2_8 r8_10 (r10_11 G) (r11_0 G r0_11))
                                      · exact Or.inr (fast10 186042818782480 1 5 9 8 2 3 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 b5_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_7 (b7_6 G) b6_10 (b10_11 G) (b11_1 G b1_11))
                                    · exact Or.inr (fast10 186094359438625 0 1 5 9 2 3 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_9 (b9_2 G b2_9) (b2_3 G) b3_7 (b7_6 G) b6_10 (b10_11 G) (b11_0 G b0_11))
                                · exact Or.inr (fast10 132219111761185 0 1 5 9 2 3 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_9 (b9_2 G b2_9) (b2_3 G) b3_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_0 G b0_7))
                          · rcases e52 G with r7_8|b7_8
                            · rcases e17 G with r1_9|b1_9
                              · exact Or.inl (fast9 224781637665 0 1 9 8 7 6 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_4 G r4_6) (r4_2 G r2_4) (r2_3 G) (r3_0 G r0_3))
                              · exact Or.inr (fast10 93046765488400 1 7 6 10 11 5 4 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) b6_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_9 (b9_1 G b1_9))
                            · exact Or.inr (fast10 95286118785280 2 3 4 5 11 10 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 (b4_5 G) b5_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) b7_8 (b8_9 G) (b9_2 G b2_9))
                        · exact Or.inr (fast10 71031866816545 0 1 5 11 6 7 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_11 (b11_6 G b6_11) (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_9 (b9_8 G) (b8_0 G b0_8))
                  · rcases e9 G with r0_11|b0_11
                    · rcases e34 G with r3_10|b3_10
                      · exact Or.inl (fast9 167138656876065 0 1 8 5 4 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_5 G r5_8) (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_10 (r10_11 G) (r11_0 G r0_11))
                      · exact Or.inr (fast10 148711785325840 1 5 4 9 2 3 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_9 (b9_2 G b2_9) (b2_3 G) b3_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_1 G b1_7))
                    · exact Or.inr (fast10 176267759744545 0 1 5 4 9 2 3 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_2 G b2_9) (b2_3 G) b3_7 (b7_6 G) b6_11 (b11_0 G b0_11))
              · rcases e9 G with r0_11|b0_11
                · rcases e18 G with r1_10|b1_10
                  · rcases e41 G with r4_11|b4_11
                    · exact Or.inl (fast9 95210835288945 0 3 2 4 11 10 1 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_4 r4_11 (r11_10 G) (r10_1 G r1_10) r1_8 (r8_9 G) (r9_0 G r0_9))
                    · exact Or.inr (fast10 111777405149440 2 3 7 6 10 11 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 (b7_6 G) b6_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_8 (b8_9 G) (b9_2 G b2_9))
                  · exact Or.inr (fast10 169614568875280 1 5 8 9 2 3 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 b5_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_7 (b7_6 G) b6_11 (b11_10 G) (b10_1 G b1_10))
                · exact Or.inr (fast10 176284939351585 0 1 5 8 9 2 3 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_7 (b7_6 G) b6_11 (b11_0 G b0_11))
          · rcases e53 G with r7_9|b7_9
            · rcases e48 G with r6_8|b6_8
              · rcases e41 G with r4_11|b4_11
                · exact Or.inl (fast9 92992602243105 0 1 8 10 11 4 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_10 (r10_11 G) (r11_4 G r4_11) r4_6 (r6_7 G) r7_9 (r9_0 G r0_9))
                · rcases e44 G with r5_8|b5_8
                  · rcases e17 G with r1_9|b1_9
                    · exact Or.inl (fast9 233093728545 0 1 9 7 6 8 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_7 G r7_9) (r7_6 G) r6_8 (r8_5 G r5_8) (r5_4 G) (r4_2 G r2_4) (r2_0 G r0_2))
                    · exact Or.inr (fast10 76555479124240 1 5 4 11 10 6 7 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_9 (b9_1 G b1_9))
                  · exact Or.inr (fast10 111777405149440 2 3 7 6 10 11 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 (b7_6 G) b6_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_8 (b8_9 G) (b9_2 G b2_9))
              · exact Or.inr (fast10 70950010792225 0 1 5 11 7 6 8 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_11 (b11_7 G b7_11) (b7_6 G) b6_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) (b3_0 G b0_3))
            · exact Or.inr (fast10 76418041030945 0 1 5 11 10 6 7 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) b7_9 (b9_2 G b2_9) (b2_3 G) (b3_0 G b0_3))
      · rcases e9 G with r0_11|b0_11
        · rcases e52 G with r7_8|b7_8
          · rcases e29 G with r3_5|b3_5
            · exact Or.inl (fast9 14050298145 0 1 8 7 6 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_7 G r7_8) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
            · rcases e46 G with r5_10|b5_10
              · exact Or.inl (fast9 167139817685025 0 1 8 7 6 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_7 G r7_8) (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_10 (r10_11 G) (r11_0 G r0_11))
              · rcases e14 G with r1_6|b1_6
                · rcases e32 G with r3_8|b3_8
                  · rcases e45 G with r5_9|b5_9
                    · exact Or.inl (fast9 442437503265 0 1 6 4 5 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) r5_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                    · rcases e40 G with r4_10|b4_10
                      · exact Or.inl (fast9 167144390603265 0 2 3 8 7 6 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 (r8_7 G r7_8) (r7_6 G) (r6_4 G r4_6) r4_10 (r10_11 G) (r11_0 G r0_11))
                      · rcases e11 G with r1_3|b1_3
                        · exact Or.inl (fast9 167157526704705 0 2 3 1 6 7 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) (r3_1 G r1_3) r1_6 (r6_7 G) r7_8 r8_10 (r10_11 G) (r11_0 G r0_11))
                        · rcases e6 G with r0_8|b0_8
                          · rcases e5 G with r0_7|b0_7
                            · rcases e21 G with r2_5|b2_5
                              · exact Or.inl (fast9 36831524385 0 1 6 4 5 2 3 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_8 (r8_7 G r7_8) (r7_0 G r0_7))
                              · rcases e49 G with r6_9|b6_9
                                · rcases e41 G with r4_11|b4_11
                                  · exact Or.inl (fast9 94588115388705 0 1 6 4 11 10 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) r4_11 (r11_10 G) (r10_8 G r8_10) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                                  · rcases e17 G with r1_9|b1_9
                                    · rcases e57 G with r8_11|b8_11
                                      · rcases e34 G with r3_10|b3_10
                                        · exact Or.inl (fast9 113271223126305 0 1 6 4 8 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) r4_8 r8_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
                                        · rcases e48 G with r6_8|b6_8
                                          · rcases e26 G with r2_10|b2_10
                                            · exact Or.inl (fast9 167147292878625 0 1 6 4 8 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) r4_8 (r8_3 G r3_8) (r3_2 G) r2_10 (r10_11 G) (r11_0 G r0_11))
                                            · rcases e4 G with r0_6|b0_6
                                              · rcases e35 G with r3_11|b3_11
                                                · exact Or.inl (fast9 129763897542945 0 1 6 4 8 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) r4_8 r8_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                                                · rcases e44 G with r5_8|b5_8
                                                  · exact Or.inl (fast9 236296964385 0 1 9 6 4 5 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) (r6_4 G r4_6) (r4_5 G) r5_8 (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                                                  · exact Or.inr (fast10 111777405149440 2 3 7 6 10 11 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 (b7_6 G) b6_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_8 (b8_9 G) (b9_2 G b2_9))
                                              · exact Or.inr (fast10 148436660073505 0 1 3 2 4 5 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_4 (b4_5 G) b5_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                                          · exact Or.inr (fast10 141035831894800 1 3 2 9 8 6 7 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) b7_11 (b11_4 G b4_11) (b4_5 G) (b5_1 G b1_5))
                                      · exact Or.inr (fast10 146962879095040 2 3 5 4 10 6 7 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 (b5_4 G) b4_10 (b10_6 G b6_10) (b6_7 G) b7_11 (b11_8 G b8_11) (b8_9 G) (b9_2 G b2_9))
                                    · exact Or.inr (fast10 76555479124240 1 5 4 11 10 6 7 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_9 (b9_1 G b1_9))
                                · exact Or.inr (fast10 132217978823440 1 3 2 9 6 7 11 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_9 (b9_6 G b6_9) (b6_7 G) b7_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) (b5_1 G b1_5))
                            · exact Or.inr (fast10 131944237315105 0 1 3 2 4 5 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_4 (b4_5 G) b5_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_0 G b0_7))
                          · exact Or.inr (fast10 130403805770785 0 1 3 2 4 10 11 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_4 b4_10 (b10_11 G) (b11_5 G b5_11) b5_9 (b9_8 G) (b8_0 G b0_8))
                  · exact Or.inr (fast10 76594134810880 2 4 5 11 10 6 7 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b2_4 (b4_5 G) b5_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_3 G b3_7) b3_8 (b8_9 G) (b9_2 G b2_9))
                · rcases e6 G with r0_8|b0_8
                  · rcases e3 G with r0_5|b0_5
                    · rcases e17 G with r1_9|b1_9
                      · rcases e57 G with r8_11|b8_11
                        · rcases e54 G with r7_10|b7_10
                          · exact Or.inl (fast9 75880925233185 0 1 8 11 10 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                          · rcases e1 G with r0_3|b0_3
                            · rcases e21 G with r2_5|b2_5
                              · exact Or.inl (fast9 14050301985 0 1 8 7 6 4 5 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_7 G r7_8) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5) (r2_3 G) (r3_0 G r0_3))
                              · rcases e59 G with r9_11|b9_11
                                · exact Or.inl (fast9 70598115459105 0 1 9 11 8 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 r9_11 (r11_8 G r8_11) (r8_7 G r7_8) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                                · rcases e12 G with r1_4|b1_4
                                  · rcases e32 G with r3_8|b3_8
                                    · rcases e23 G with r2_7|b2_7
                                      · exact Or.inl (fast9 654244541985 0 1 4 6 7 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_8 (r8_9 G) (r9_0 G r0_9))
                                      · rcases e34 G with r3_10|b3_10
                                        · exact Or.inl (fast9 167152946737185 0 1 4 6 7 8 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) r7_8 (r8_3 G r3_8) r3_10 (r10_11 G) (r11_0 G r0_11))
                                        · rcases e5 G with r0_7|b0_7
                                          · exact Or.inl (fast9 363327861345 0 2 3 8 9 1 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 (r8_9 G) (r9_1 G r1_9) r1_4 r4_6 (r6_7 G) (r7_0 G r0_7))
                                          · exact Or.inr (fast10 132356550706465 0 1 5 3 2 9 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_3 G b3_5) (b3_2 G) b2_9 b9_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_0 G b0_7))
                                    · exact Or.inr (fast10 132377772835600 1 5 2 3 8 9 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_2 G b2_5) (b2_3 G) b3_8 (b8_9 G) b9_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_1 G b1_6))
                                  · exact Or.inr (fast10 132356299179280 1 4 5 3 2 9 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_9 b9_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_1 G b1_6))
                            · exact Or.inr (fast10 111051806386465 0 1 6 7 10 11 5 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_2 G b2_4) (b2_3 G) (b3_0 G b0_3))
                        · exact Or.inr (fast10 74103656580880 1 5 10 11 8 9 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 b5_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_7 (b7_6 G) (b6_1 G b1_6))
                      · rcases e59 G with r9_11|b9_11
                        · exact Or.inl (fast9 149079726424065 0 5 4 6 7 8 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) r4_6 (r6_7 G) r7_8 r8_10 (r10_11 G) (r11_9 G r9_11) (r9_0 G r0_9))
                        · exact Or.inr (fast10 167814692557840 1 5 4 2 3 7 6 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_7 (b7_6 G) b6_10 (b10_11 G) (b11_9 G b9_11) (b9_1 G b1_9))
                    · exact Or.inr (fast10 92360648783905 0 1 6 10 11 7 3 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_10 (b10_11 G) (b11_7 G b7_11) (b7_3 G b3_7) (b3_2 G) b2_4 (b4_5 G) (b5_0 G b0_5))
                  · exact Or.inr (fast10 5061169149985 0 1 5 10 6 7 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_10 (b10_6 G b6_10) (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_9 (b9_8 G) (b8_0 G b0_8))
          · rcases e33 G with r3_9|b3_9
            · rcases e4 G with r0_6|b0_6
              · rcases e19 G with r1_11|b1_11
                · rcases e29 G with r3_5|b3_5
                  · exact Or.inl (fast9 57196087249185 0 1 11 10 8 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_8 G r8_10) (r8_4 G r4_8) (r4_5 G) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
                  · rcases e8 G with r0_10|b0_10
                    · rcases e23 G with r2_7|b2_7
                      · exact Or.inl (fast9 633054988065 0 1 8 4 6 7 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_4 G r4_8) r4_6 (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_9 (r9_0 G r0_9))
                      · rcases e41 G with r4_11|b4_11
                        · exact Or.inl (fast9 130038876353025 0 2 3 9 8 10 11 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_9 (r9_8 G) r8_10 (r10_11 G) (r11_4 G r4_11) r4_6 (r6_0 G r0_6))
                        · exact Or.inr (fast10 95286117802240 2 3 5 4 11 10 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 (b5_4 G) b4_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) b7_8 (b8_9 G) (b9_2 G b2_9))
                    · exact Or.inr (fast10 11439799551265 0 1 5 3 2 9 8 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_3 G b3_5) (b3_2 G) b2_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) b6_10 (b10_0 G b0_10))
                · exact Or.inr (fast10 186188847842320 1 5 4 2 9 8 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) (b4_2 G b2_4) b2_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) b6_10 (b10_11 G) (b11_1 G b1_11))
              · exact Or.inr (fast10 150635143259425 0 1 5 4 2 3 7 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_7 b7_11 (b11_10 G) (b10_6 G b6_10) (b6_0 G b0_6))
            · exact Or.inr (fast10 148658860990720 2 3 9 8 7 6 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) b6_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_2 G b2_4))
        · exact Or.inr (fast10 185819481793825 0 1 5 4 2 3 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_7 (b7_6 G) b6_10 (b10_11 G) (b11_0 G b0_11))
    · exact Or.inr (fast10 57837726234640 1 5 11 10 6 7 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 b5_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_9 (b9_8 G) (b8_1 G b1_8))
  · exact Or.inr (fast10 111777404166400 2 3 7 6 10 11 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 (b7_6 G) b6_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_8 (b8_9 G) (b9_2 G b2_9))

theorem b910_112 (r0_2 : G.red 0 2) (r4_6 : G.red 4 6) (b1_5 : G.blue 1 5) (b3_7 : G.blue 3 7) (r8_10 : G.red 8 10) (b0_9 : G.blue 0 9) (r2_4 : G.red 2 4) (r6_11 : G.red 6 11) (b1_9 : G.blue 1 9) (r3_9 : G.red 3 9) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e14 G with r1_6|b1_6
  · exact Or.inl (fast9 76373158824225 0 1 6 11 10 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
  · rcases e21 G with r2_5|b2_5
    · exact Or.inl (fast9 111274140115200 2 3 9 8 10 11 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_8 G) r8_10 (r10_11 G) (r11_6 G r6_11) (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5))
    · rcases e38 G with r4_8|b4_8
      · rcases e57 G with r8_11|b8_11
        · rcases e15 G with r1_7|b1_7
          · exact Or.inl (fast9 507678918945 0 1 7 6 4 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) r4_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
          · rcases e18 G with r1_10|b1_10
            · rcases e3 G with r0_5|b0_5
              · exact Or.inl (fast9 3659322124065 0 1 10 8 9 3 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_4 (r4_5 G) (r5_0 G r0_5))
              · rcases e53 G with r7_9|b7_9
                · exact Or.inl (fast9 3661040716065 0 1 10 8 9 7 6 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_4 G r4_6) (r4_2 G r2_4) (r2_0 G r0_2))
                · rcases e41 G with r4_11|b4_11
                  · exact Or.inl (fast9 74174085564705 0 1 10 11 4 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_4 G r4_11) r4_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
                  · rcases e50 G with r6_10|b6_10
                    · exact Or.inl (fast9 3805408495905 0 1 10 6 4 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_6 G r6_10) (r6_4 G r4_6) r4_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
                    · rcases e52 G with r7_8|b7_8
                      · exact Or.inl (fast9 73699038857505 0 1 10 11 6 7 8 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) r7_8 (r8_4 G r4_8) (r4_2 G r2_4) (r2_0 G r0_2))
                      · exact Or.inr (fast10 95286117793825 0 1 5 4 11 10 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) b7_8 (b8_9 G) (b9_0 G b0_9))
            · rcases e41 G with r4_11|b4_11
              · rcases e5 G with r0_7|b0_7
                · exact Or.inl (fast9 123444205597185 0 2 3 9 8 4 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_9 (r9_8 G) (r8_4 G r4_8) r4_11 (r11_6 G r6_11) (r6_7 G) (r7_0 G r0_7))
                · rcases e40 G with r4_10|b4_10
                  · rcases e23 G with r2_7|b2_7
                    · exact Or.inl (fast9 129968260849920 2 3 9 8 4 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_8 G) (r8_4 G r4_8) r4_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_2 G r2_7))
                    · rcases e4 G with r0_6|b0_6
                      · exact Or.inl (fast9 148730573894145 0 2 3 9 8 4 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_9 (r9_8 G) (r8_4 G r4_8) r4_10 (r10_11 G) (r11_6 G r6_11) (r6_0 G r0_6))
                      · rcases e2 G with r0_4|b0_4
                        · exact Or.inl (fast9 130038859641345 0 2 3 9 8 10 11 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_9 (r9_8 G) r8_10 (r10_11 G) (r11_6 G r6_11) (r6_4 G r4_6) (r4_0 G r0_4))
                        · rcases e32 G with r3_8|b3_8
                          · rcases e47 G with r5_11|b5_11
                            · rcases e48 G with r6_8|b6_8
                              · rcases e19 G with r1_11|b1_11
                                · exact Or.inl (fast9 53283448457505 0 1 11 4 6 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_4 G r4_11) r4_6 r6_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
                                · rcases e34 G with r3_10|b3_10
                                  · rcases e53 G with r7_9|b7_9
                                    · exact Or.inl (fast9 123434516947200 2 3 8 9 7 6 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) r6_11 (r11_5 G r5_11) (r5_4 G) (r4_2 G r2_4))
                                    · rcases e43 G with r5_7|b5_7
                                      · exact Or.inl (fast9 131955696410880 2 3 8 6 7 5 11 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_6 G r6_8) (r6_7 G) (r7_5 G r5_7) r5_11 (r11_10 G) (r10_4 G r4_10) (r4_2 G r2_4))
                                      · rcases e58 G with r9_10|b9_10
                                        · exact Or.inl (fast9 126740299587840 2 3 10 9 8 6 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_9 G r9_10) (r9_8 G) (r8_6 G r6_8) r6_11 (r11_5 G r5_11) (r5_4 G) (r4_2 G r2_4))
                                        · exact Or.inr (fast10 57519822764065 0 1 11 10 9 7 3 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_9 G b9_10) (b9_7 G b7_9) (b7_3 G b3_7) (b3_2 G) b2_5 (b5_4 G) (b4_0 G b0_4))
                                  · exact Or.inr (fast10 94560586987585 0 4 5 1 11 10 3 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) (b5_1 G b1_5) b1_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_7 (b7_6 G) (b6_0 G b0_6))
                              · exact Or.inr (fast10 225042921505 0 1 9 8 6 7 3 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_5 (b5_4 G) (b4_0 G b0_4))
                            · rcases e52 G with r7_8|b7_8
                              · exact Or.inl (fast9 132166177071360 2 3 9 8 7 6 11 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) r6_11 (r11_10 G) (r10_4 G r4_10) (r4_2 G r2_4))
                              · exact Or.inr (fast10 74395281290785 0 1 10 11 5 2 3 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_5 G b5_11) (b5_2 G b2_5) (b2_3 G) b3_7 b7_8 (b8_9 G) (b9_0 G b0_9))
                          · exact Or.inr (fast10 727547283265 0 4 5 1 6 7 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) (b5_1 G b1_5) b1_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_8 (b8_9 G) (b9_0 G b0_9))
                  · rcases e9 G with r0_11|b0_11
                    · rcases e48 G with r6_8|b6_8
                      · rcases e59 G with r9_11|b9_11
                        · rcases e54 G with r7_10|b7_10
                          · exact Or.inl (fast9 167424099889665 0 2 3 9 8 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) r7_10 (r10_11 G) (r11_0 G r0_11))
                          · rcases e32 G with r3_8|b3_8
                            · rcases e43 G with r5_7|b5_7
                              · exact Or.inl (fast9 158348874166785 0 2 3 8 4 5 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 (r8_4 G r4_8) (r4_5 G) r5_7 (r7_6 G) r6_11 (r11_0 G r0_11))
                              · rcases e3 G with r0_5|b0_5
                                · exact Or.inl (fast9 105914020934145 0 2 3 8 9 11 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 (r8_9 G) r9_11 (r11_6 G r6_11) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                                · rcases e52 G with r7_8|b7_8
                                  · exact Or.inl (fast9 158627755733505 0 2 3 9 8 7 6 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_4 G r4_6) r4_11 (r11_0 G r0_11))
                                  · exact Or.inr (fast10 4026537375265 0 1 10 4 5 2 3 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_4 G b4_10) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_7 b7_8 (b8_9 G) (b9_0 G b0_9))
                            · exact Or.inr (fast10 5124707944225 0 1 7 10 4 5 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_10 (b10_4 G b4_10) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_8 (b8_9 G) (b9_0 G b0_9))
                        · exact Or.inr (fast10 167813774263585 0 1 7 3 2 5 4 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_3 G b3_7) (b3_2 G) b2_5 (b5_4 G) b4_10 (b10_11 G) (b11_9 G b9_11) (b9_0 G b0_9))
                      · exact Or.inr (fast10 11146858424080 1 9 8 6 7 3 2 5 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_5 (b5_4 G) b4_10 (b10_1 G b1_10))
                    · exact Or.inr (fast10 185818597053985 0 1 6 7 3 2 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_5 (b5_4 G) b4_10 (b10_11 G) (b11_0 G b0_11))
              · rcases e52 G with r7_8|b7_8
                · rcases e58 G with r9_10|b9_10
                  · exact Or.inl (fast9 92601475211520 2 3 9 10 11 6 7 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 r9_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) r7_8 (r8_4 G r4_8) (r4_2 G r2_4))
                  · exact Or.inr (fast10 151321099846945 0 1 7 3 2 5 4 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_3 G b3_7) (b3_2 G) b2_5 (b5_4 G) b4_11 (b11_10 G) (b10_9 G b9_10) (b9_0 G b0_9))
                · exact Or.inr (fast10 169476196161040 1 9 8 7 3 2 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_9 (b9_8 G) (b8_7 G b7_8) (b7_3 G b3_7) (b3_2 G) b2_5 (b5_4 G) b4_11 (b11_10 G) (b10_1 G b1_10))
        · rcases e46 G with r5_10|b5_10
          · rcases e54 G with r7_10|b7_10
            · rcases e41 G with r4_11|b4_11
              · exact Or.inl (fast9 146460113445120 2 3 9 8 10 7 6 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_8 G) r8_10 (r10_7 G r7_10) (r7_6 G) r6_11 (r11_4 G r4_11) (r4_2 G r2_4))
              · exact Or.inr (fast10 141464183457040 1 6 7 3 2 5 4 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_5 (b5_4 G) b4_11 (b11_8 G b8_11) (b8_9 G) (b9_1 G b1_9))
            · exact Or.inr (fast10 149161533002785 0 1 5 2 3 7 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_2 G b2_5) (b2_3 G) b3_7 b7_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
          · exact Or.inr (fast10 149160764392720 1 6 7 3 2 5 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_5 b5_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_1 G b1_9))
      · exact Or.inr (fast10 726981432865 0 1 6 7 3 2 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_5 (b5_4 G) b4_8 (b8_9 G) (b9_0 G b0_9))

theorem b910_113 (r0_2 : G.red 0 2) (r4_6 : G.red 4 6) (b1_5 : G.blue 1 5) (b3_7 : G.blue 3 7) (r8_10 : G.red 8 10) (b0_9 : G.blue 0 9) (r2_4 : G.red 2 4) (r6_11 : G.red 6 11) (_b1_9 : G.blue 1 9) (b3_9 : G.blue 3 9) (r4_11 : G.red 4 11) (r1_8 : G.red 1 8) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e53 G with r7_9|b7_9
  · exact Or.inl (fast9 123434508486945 0 1 8 9 7 6 11 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) r6_11 (r11_4 G r4_11) (r4_2 G r2_4) (r2_0 G r0_2))
  · rcases e29 G with r3_5|b3_5
    · exact Or.inl (fast9 92371869403425 0 1 8 10 11 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
    · rcases e50 G with r6_10|b6_10
      · rcases e45 G with r5_9|b5_9
        · rcases e5 G with r0_7|b0_7
          · exact Or.inl (fast9 123435620892705 0 1 8 9 5 4 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_11 (r11_6 G r6_11) (r6_7 G) (r7_0 G r0_7))
          · rcases e30 G with r3_6|b3_6
            · exact Or.inl (fast9 287885920545 0 1 8 9 5 4 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_6 (r6_3 G r3_6) (r3_2 G) (r2_0 G r0_2))
            · rcases e26 G with r2_10|b2_10
              · exact Or.inl (fast9 9083978909985 0 1 8 9 5 4 6 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_6 r6_10 (r10_2 G r2_10) (r2_0 G r0_2))
              · rcases e57 G with r8_11|b8_11
                · rcases e47 G with r5_11|b5_11
                  · rcases e40 G with r4_10|b4_10
                    · exact Or.inl (fast9 113537466239265 0 1 8 9 5 11 10 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_5 G r5_9) r5_11 (r11_10 G) (r10_4 G r4_10) (r4_2 G r2_4) (r2_0 G r0_2))
                    · exact Or.inr (fast10 6187306481185 0 1 5 4 10 2 3 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_2 G b2_10) (b2_3 G) b3_6 (b6_7 G) b7_9 (b9_0 G b0_9))
                  · exact Or.inr (fast10 76556050396705 0 1 5 11 10 2 3 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_6 (b6_7 G) b7_9 (b9_0 G b0_9))
                · exact Or.inr (fast10 130397894624545 0 1 5 3 2 10 11 8 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_3 G b3_5) (b3_2 G) b2_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_7 G b7_9) (b7_0 G b0_7))
        · rcases e55 G with r7_11|b7_11
          · exact Or.inl (fast9 92373590214945 0 1 8 10 11 7 6 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) (r4_2 G r2_4) (r2_0 G r0_2))
          · rcases e22 G with r2_6|b2_6
            · rcases e40 G with r4_10|b4_10
              · rcases e49 G with r6_9|b6_9
                · exact Or.inl (fast9 130030219299105 0 1 8 9 6 10 11 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_6 G r6_9) r6_10 (r10_11 G) (r11_4 G r4_11) (r4_2 G r2_4) (r2_0 G r0_2))
                · rcases e8 G with r0_10|b0_10
                  · rcases e39 G with r4_9|b4_9
                    · exact Or.inl (fast9 150920973583905 0 1 8 9 4 2 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_4 G r4_9) (r4_2 G r2_4) r2_6 r6_11 (r11_10 G) (r10_0 G r0_10))
                    · rcases e52 G with r7_8|b7_8
                      · exact Or.inl (fast9 150647135995425 0 1 8 7 6 2 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_7 G r7_8) (r7_6 G) (r6_2 G r2_6) r2_4 r4_11 (r11_10 G) (r10_0 G r0_10))
                      · rcases e34 G with r3_10|b3_10
                        · rcases e44 G with r5_8|b5_8
                          · exact Or.inl (fast9 150646099871265 0 1 8 5 4 2 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_5 G r5_8) (r5_4 G) (r4_2 G r2_4) r2_6 r6_11 (r11_10 G) (r10_0 G r0_10))
                          · rcases e59 G with r9_11|b9_11
                            · exact Or.inl (fast9 98144298108705 0 1 8 9 11 4 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) r9_11 (r11_4 G r4_11) (r4_2 G r2_4) (r2_3 G) r3_10 (r10_0 G r0_10))
                            · rcases e4 G with r0_6|b0_6
                              · rcases e25 G with r2_9|b2_9
                                · exact Or.inl (fast9 7984495748385 0 1 8 9 2 3 10 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_10 (r10_4 G r4_10) r4_6 (r6_0 G r0_6))
                                · rcases e43 G with r5_7|b5_7
                                  · exact Or.inl (fast9 4412951300385 0 1 8 10 4 5 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_10 (r10_4 G r4_10) (r4_5 G) r5_7 (r7_6 G) (r6_2 G r2_6) (r2_0 G r0_2))
                                  · rcases e1 G with r0_3|b0_3
                                    · exact Or.inl (fast9 92371979507745 0 1 8 10 11 4 6 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_10 (r10_11 G) (r11_4 G r4_11) r4_6 (r6_2 G r2_6) (r2_3 G) (r3_0 G r0_3))
                                    · rcases e38 G with r4_8|b4_8
                                      · exact Or.inl (fast9 148447105934625 0 1 8 4 2 3 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_4 G r4_8) (r4_2 G r2_4) (r2_3 G) r3_10 (r10_11 G) (r11_6 G r6_11) (r6_0 G r0_6))
                                      · exact Or.inr (fast10 572962154785 0 1 5 4 8 7 6 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_7 G b7_8) (b7_6 G) b6_9 (b9_2 G b2_9) (b2_3 G) (b3_0 G b0_3))
                              · rcases e26 G with r2_10|b2_10
                                · rcases e24 G with r2_8|b2_8
                                  · rcases e46 G with r5_10|b5_10
                                    · rcases e15 G with r1_7|b1_7
                                      · exact Or.inl (fast9 7697460463905 0 1 7 6 4 5 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_10 (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
                                      · rcases e5 G with r0_7|b0_7
                                        · exact Or.inl (fast9 6612505285665 0 1 8 2 3 10 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) (r2_3 G) r3_10 (r10_4 G r4_10) r4_6 (r6_7 G) (r7_0 G r0_7))
                                        · rcases e27 G with r2_11|b2_11
                                          · rcases e3 G with r0_5|b0_5
                                            · exact Or.inl (fast9 6610082092065 0 1 8 2 3 10 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) (r2_3 G) r3_10 (r10_6 G r6_10) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                                            · rcases e35 G with r3_11|b3_11
                                              · exact Or.inl (fast9 115461614687265 0 1 8 2 3 11 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) (r2_3 G) r3_11 (r11_4 G r4_11) (r4_5 G) r5_10 (r10_0 G r0_10))
                                              · rcases e58 G with r9_10|b9_10
                                                · exact Or.inl (fast9 5785461917985 0 1 8 9 10 5 4 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) r9_10 (r10_5 G r5_10) (r5_4 G) r4_6 (r6_2 G r2_6) (r2_0 G r0_2))
                                                · exact Or.inr (fast10 95075982917665 0 1 5 3 11 10 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_3 G b3_5) b3_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
                                          · exact Or.inr (fast10 106071099196705 0 1 5 3 2 11 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_3 G b3_5) (b3_2 G) b2_11 (b11_9 G b9_11) (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
                                    · rcases e23 G with r2_7|b2_7
                                      · exact Or.inl (fast9 150647421207585 0 1 8 2 7 6 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) r2_7 (r7_6 G) (r6_4 G r4_6) r4_11 (r11_10 G) (r10_0 G r0_10))
                                      · exact Or.inr (fast10 92773880461345 0 1 5 10 11 9 3 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_10 (b10_11 G) (b11_9 G b9_11) (b9_3 G b3_9) (b3_2 G) b2_7 (b7_6 G) (b6_0 G b0_6))
                                  · exact Or.inr (fast10 141246881350945 0 1 5 3 2 8 9 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_3 G b3_5) (b3_2 G) b2_8 (b8_9 G) b9_11 (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                                · exact Or.inr (fast10 130431868486945 0 1 5 3 2 10 11 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_3 G b3_5) (b3_2 G) b2_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) b6_9 (b9_0 G b0_9))
                        · rcases e21 G with r2_5|b2_5
                          · exact Or.inl (fast9 92371971148065 0 1 8 10 11 6 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_10 (r10_11 G) (r11_6 G r6_11) (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5) (r2_0 G r0_2))
                          · exact Or.inr (fast10 130431868490785 0 1 5 2 3 10 11 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_2 G b2_5) (b2_3 G) b3_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) b6_9 (b9_0 G b0_9))
                  · rcases e28 G with r3_4|b3_4
                    · exact Or.inl (fast9 92371962792225 0 1 8 10 11 6 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_10 (r10_11 G) (r11_6 G r6_11) (r6_4 G r4_6) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
                    · exact Or.inr (fast10 169739375890465 0 1 5 4 3 9 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) b3_9 (b9_6 G b6_9) (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
              · rcases e30 G with r3_6|b3_6
                · exact Or.inl (fast9 92371979503905 0 1 8 10 11 4 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_10 (r10_11 G) (r11_4 G r4_11) r4_6 (r6_3 G r3_6) (r3_2 G) (r2_0 G r0_2))
                · exact Or.inr (fast10 111739885883425 0 1 5 4 10 11 7 6 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_3 G b3_6) b3_9 (b9_0 G b0_9))
            · rcases e58 G with r9_10|b9_10
              · exact Or.inl (fast9 111338555181345 0 1 8 9 10 11 6 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) r9_10 (r10_11 G) (r11_6 G r6_11) (r6_4 G r4_6) (r4_2 G r2_4) (r2_0 G r0_2))
              · exact Or.inr (fast10 151322270647585 0 1 5 3 2 6 7 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_3 G b3_5) (b3_2 G) b2_6 (b6_7 G) b7_11 (b11_10 G) (b10_9 G b9_10) (b9_0 G b0_9))
      · rcases e27 G with r2_11|b2_11
        · rcases e47 G with r5_11|b5_11
          · rcases e5 G with r0_7|b0_7
            · exact Or.inl (fast9 92374412232225 0 1 8 10 11 2 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_10 (r10_11 G) (r11_2 G r2_11) r2_4 r4_6 (r6_7 G) (r7_0 G r0_7))
            · rcases e26 G with r2_10|b2_10
              · rcases e52 G with r7_8|b7_8
                · exact Or.inl (fast9 140751538620705 0 1 8 7 6 4 5 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_7 G r7_8) (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_11 (r11_2 G r2_11) (r2_0 G r0_2))
                · rcases e35 G with r3_11|b3_11
                  · rcases e49 G with r6_9|b6_9
                    · exact Or.inl (fast9 141025342785825 0 1 8 9 6 4 5 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_6 G r6_9) (r6_4 G r4_6) (r4_5 G) r5_11 (r11_2 G r2_11) (r2_0 G r0_2))
                    · rcases e40 G with r4_10|b4_10
                      · exact Or.inl (fast9 127556240378145 0 1 8 10 4 5 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_10 (r10_4 G r4_10) (r4_5 G) r5_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                      · rcases e25 G with r2_9|b2_9
                        · rcases e15 G with r1_7|b1_7
                          · exact Or.inl (fast9 123146181380385 0 1 7 6 4 5 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                          · rcases e9 G with r0_11|b0_11
                            · rcases e21 G with r2_5|b2_5
                              · exact Or.inl (fast9 158617578177825 0 1 8 9 2 5 4 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_2 G r2_9) r2_5 (r5_4 G) r4_6 r6_11 (r11_0 G r0_11))
                              · exact Or.inr (fast10 6185633093665 0 1 7 6 10 4 5 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_10 (b10_4 G b4_10) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_9 (b9_0 G b0_9))
                            · exact Or.inr (fast10 186188848709665 0 1 5 3 9 8 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_3 G b3_5) b3_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) b6_10 (b10_11 G) (b11_0 G b0_11))
                        · exact Or.inr (fast10 6186736060705 0 1 5 4 10 6 7 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_6 G b6_10) (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_9 (b9_0 G b0_9))
                  · exact Or.inr (fast10 95286117548065 0 1 5 3 11 10 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_3 G b3_5) b3_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) b7_8 (b8_9 G) (b9_0 G b0_9))
              · rcases e39 G with r4_9|b4_9
                · rcases e37 G with r4_7|b4_7
                  · exact Or.inl (fast9 141026979547425 0 1 8 9 4 7 6 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_4 G r4_9) r4_7 (r7_6 G) r6_11 (r11_2 G r2_11) (r2_0 G r0_2))
                  · exact Or.inr (fast10 8385222449185 0 1 5 4 7 6 10 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_7 (b7_6 G) b6_10 (b10_2 G b2_10) (b2_3 G) b3_9 (b9_0 G b0_9))
                · exact Or.inr (fast10 9142529189665 0 1 5 4 9 3 2 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_3 G b3_9) (b3_2 G) b2_10 (b10_6 G b6_10) (b6_7 G) (b7_0 G b0_7))
          · rcases e23 G with r2_7|b2_7
            · exact Or.inl (fast9 92374126954785 0 1 8 10 11 4 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_10 (r10_11 G) (r11_4 G r4_11) r4_6 (r6_7 G) (r7_2 G r2_7) (r2_0 G r0_2))
            · exact Or.inr (fast10 76555479980065 0 1 5 11 10 6 7 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_9 (b9_0 G b0_9))
        · exact Or.inr (fast10 113939445728545 0 1 5 3 2 11 10 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_3 G b3_5) (b3_2 G) b2_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) b7_9 (b9_0 G b0_9))

theorem b910_114 (r0_2 : G.red 0 2) (r4_6 : G.red 4 6) (b1_5 : G.blue 1 5) (b3_7 : G.blue 3 7) (r8_10 : G.red 8 10) (b0_9 : G.blue 0 9) (r2_4 : G.red 2 4) (r6_11 : G.red 6 11) (_b1_9 : G.blue 1 9) (_b3_9 : G.blue 3 9) (r4_11 : G.red 4 11) (b1_8 : G.blue 1 8) (r1_7 : G.red 1 7) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e32 G with r3_8|b3_8
  · exact Or.inl (fast9 94588937210145 0 1 7 6 11 10 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_11 (r11_10 G) (r10_8 G r8_10) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
  · rcases e40 G with r4_10|b4_10
    · rcases e25 G with r2_9|b2_9
      · exact Or.inl (fast9 7177763096865 0 1 7 6 4 10 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) r4_10 (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
      · rcases e50 G with r6_10|b6_10
        · rcases e29 G with r3_5|b3_5
          · exact Or.inl (fast9 5498438322465 0 1 7 6 10 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_10 (r10_4 G r4_10) (r4_5 G) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
          · rcases e38 G with r4_8|b4_8
            · exact Or.inl (fast9 94588937701665 0 1 7 6 11 10 8 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_11 (r11_10 G) (r10_8 G r8_10) (r8_4 G r4_8) (r4_2 G r2_4) (r2_0 G r0_2))
            · rcases e42 G with r5_6|b5_6
              · rcases e35 G with r3_11|b3_11
                · exact Or.inl (fast9 129743244855585 0 1 7 6 4 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) r4_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                · rcases e46 G with r5_10|b5_10
                  · exact Or.inl (fast9 129743250262305 0 1 7 6 5 10 11 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_5 G r5_6) r5_10 (r10_11 G) (r11_4 G r4_11) (r4_2 G r2_4) (r2_0 G r0_2))
                  · exact Or.inr (fast10 130442457286945 0 1 8 4 5 10 11 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_4 G b4_8) (b4_5 G) b5_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_9 (b9_0 G b0_9))
              · exact Or.inr (fast10 702064920865 0 1 8 4 5 6 7 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_4 G b4_8) (b4_5 G) b5_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_9 (b9_0 G b0_9))
        · rcases e47 G with r5_11|b5_11
          · rcases e9 G with r0_11|b0_11
            · rcases e53 G with r7_9|b7_9
              · exact Or.inl (fast9 165223911063585 0 1 7 9 8 10 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_9 (r9_8 G) r8_10 (r10_4 G r4_10) (r4_5 G) r5_11 (r11_0 G r0_11))
              · rcases e29 G with r3_5|b3_5
                · exact Or.inl (fast9 158330555561505 0 1 7 6 4 2 3 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_2 G r2_4) (r2_3 G) r3_5 r5_11 (r11_0 G r0_11))
                · rcases e35 G with r3_11|b3_11
                  · exact Or.inl (fast9 123146181380385 0 1 7 6 4 5 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                  · rcases e43 G with r5_7|b5_7
                    · rcases e28 G with r3_4|b3_4
                      · exact Or.inl (fast9 94558809983265 0 1 7 5 11 10 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) r5_11 (r11_10 G) (r10_4 G r4_10) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
                      · exact Or.inr (fast10 113939445993505 0 1 5 4 3 11 10 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) b3_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) b7_9 (b9_0 G b0_9))
                    · exact Or.inr (fast10 130430727653665 0 1 5 7 6 10 11 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_7 (b7_6 G) b6_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_9 (b9_0 G b0_9))
            · exact Or.inr (fast10 186107241194785 0 1 8 9 2 3 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_7 (b7_6 G) b6_10 (b10_11 G) (b11_0 G b0_11))
          · exact Or.inr (fast10 76555479976225 0 1 5 11 10 6 7 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_9 (b9_0 G b0_9))
    · rcases e27 G with r2_11|b2_11
      · rcases e50 G with r6_10|b6_10
        · rcases e55 G with r7_11|b7_11
          · rcases e29 G with r3_5|b3_5
            · exact Or.inl (fast9 87961810405665 0 1 7 6 11 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_11 (r11_4 G r4_11) (r4_5 G) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
            · rcases e9 G with r0_11|b0_11
              · rcases e45 G with r5_9|b5_9
                · exact Or.inl (fast9 165225365111040 2 4 5 9 8 10 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_4 (r4_5 G) r5_9 (r9_8 G) r8_10 (r10_6 G r6_10) (r6_7 G) r7_11 (r11_2 G r2_11))
                · rcases e44 G with r5_8|b5_8
                  · exact Or.inl (fast9 167156711227425 0 1 7 6 4 5 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_8 r8_10 (r10_11 G) (r11_0 G r0_11))
                  · rcases e25 G with r2_9|b2_9
                    · exact Or.inl (fast9 164334911096865 0 1 7 6 10 8 9 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_10 (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9) r2_11 (r11_0 G r0_11))
                    · rcases e35 G with r3_11|b3_11
                      · rcases e57 G with r8_11|b8_11
                        · exact Or.inl (fast9 128669502703905 0 1 7 6 10 8 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_10 (r10_8 G r8_10) r8_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                        · exact Or.inr (fast10 111767937386785 0 1 5 4 10 11 8 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_11 G) (b11_8 G b8_11) (b8_3 G b3_8) (b3_2 G) b2_9 (b9_0 G b0_9))
                      · exact Or.inr (fast10 130442456303905 0 1 8 5 4 10 11 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_5 G b5_8) (b5_4 G) b4_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_9 (b9_0 G b0_9))
              · rcases e42 G with r5_6|b5_6
                · exact Or.inl (fast9 75867216152865 0 1 7 11 10 6 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_10 G) (r10_6 G r6_10) (r6_5 G r5_6) (r5_4 G) (r4_2 G r2_4) (r2_0 G r0_2))
                · exact Or.inr (fast10 185831800717345 0 1 8 3 7 6 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_3 G b3_8) b3_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_10 (b10_11 G) (b11_0 G b0_11))
          · exact Or.inr (fast10 111778406367265 0 1 5 4 10 11 7 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_11 G) (b11_7 G b7_11) (b7_3 G b3_7) b3_8 (b8_9 G) (b9_0 G b0_9))
        · exact Or.inr (fast10 6225390764065 0 1 5 4 10 6 7 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_6 G b6_10) (b6_7 G) (b7_3 G b3_7) b3_8 (b8_9 G) (b9_0 G b0_9))
      · exact Or.inr (fast10 111776527320865 0 1 5 4 10 11 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_8 (b8_9 G) (b9_0 G b0_9))

theorem b910_115 (r0_2 : G.red 0 2) (r4_6 : G.red 4 6) (b1_5 : G.blue 1 5) (b3_7 : G.blue 3 7) (r8_10 : G.red 8 10) (b0_9 : G.blue 0 9) (r2_4 : G.red 2 4) (r6_11 : G.red 6 11) (_b1_9 : G.blue 1 9) (b3_9 : G.blue 3 9) (r4_11 : G.red 4 11) (b1_8 : G.blue 1 8) (b1_7 : G.blue 1 7) (r5_11 : G.red 5 11) (r3_8 : G.red 3 8) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e53 G with r7_9|b7_9
  · exact Or.inl (fast9 123434516947200 2 3 8 9 7 6 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) r6_11 (r11_5 G r5_11) (r5_4 G) (r4_2 G r2_4))
  · rcases e5 G with r0_7|b0_7
    · exact Or.inl (fast9 111070404882945 0 2 3 8 10 11 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 r8_10 (r10_11 G) (r11_4 G r4_11) r4_6 (r6_7 G) (r7_0 G r0_7))
    · rcases e14 G with r1_6|b1_6
      · exact Or.inl (fast9 94588115388705 0 1 6 4 11 10 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) r4_11 (r11_10 G) (r10_8 G r8_10) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
      · rcases e21 G with r2_5|b2_5
        · rcases e43 G with r5_7|b5_7
          · exact Or.inl (fast9 92374136398080 2 3 8 10 11 4 6 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 r8_10 (r10_11 G) (r11_4 G r4_11) r4_6 (r6_7 G) (r7_5 G r5_7) (r5_2 G r2_5))
          · rcases e40 G with r4_10|b4_10
            · rcases e49 G with r6_9|b6_9
              · exact Or.inl (fast9 148721926283520 2 3 8 9 6 4 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_9 G) (r9_6 G r6_9) (r6_4 G r4_6) r4_10 (r10_11 G) (r11_5 G r5_11) (r5_2 G r2_5))
              · rcases e2 G with r0_4|b0_4
                · rcases e52 G with r7_8|b7_8
                  · exact Or.inl (fast9 123163934011905 0 2 3 8 7 6 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 (r8_7 G r7_8) (r7_6 G) r6_11 (r11_5 G r5_11) (r5_4 G) (r4_0 G r0_4))
                  · rcases e58 G with r9_10|b9_10
                    · exact Or.inl (fast9 130103158321665 0 2 3 8 9 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 (r8_9 G) r9_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) (r4_0 G r0_4))
                    · rcases e27 G with r2_11|b2_11
                      · rcases e19 G with r1_11|b1_11
                        · exact Or.inl (fast9 59403697228065 0 1 11 5 4 10 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_5 G r5_11) (r5_4 G) r4_10 (r10_8 G r8_10) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                        · rcases e23 G with r2_7|b2_7
                          · exact Or.inl (fast9 127558790488320 2 3 8 10 4 5 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 r8_10 (r10_4 G r4_10) (r4_5 G) r5_11 (r11_6 G r6_11) (r6_7 G) (r7_2 G r2_7))
                          · rcases e39 G with r4_9|b4_9
                            · rcases e4 G with r0_6|b0_6
                              · exact Or.inl (fast9 141098424349185 0 2 3 8 9 4 5 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) r5_11 (r11_6 G r6_11) (r6_0 G r0_6))
                              · rcases e28 G with r3_4|b3_4
                                · rcases e12 G with r1_4|b1_4
                                  · exact Or.inl (fast9 94588069185825 0 1 4 5 11 10 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_11 (r11_10 G) (r10_8 G r8_10) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                                  · rcases e42 G with r5_6|b5_6
                                    · exact Or.inl (fast9 111067980706305 0 2 3 8 10 11 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 r8_10 (r10_11 G) (r11_6 G r6_11) (r6_5 G r5_6) (r5_4 G) (r4_0 G r0_4))
                                    · exact Or.inr (fast10 186368633501200 1 4 5 6 7 2 3 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_5 G) b5_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_9 b9_10 (b10_11 G) (b11_1 G b1_11))
                                · exact Or.inr (fast10 654885279265 0 1 5 4 3 2 7 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_7 b7_8 (b8_9 G) (b9_6 G b6_9) (b6_0 G b0_6))
                            · rcases e4 G with r0_6|b0_6
                              · exact Or.inl (fast9 111068013146625 0 2 3 8 10 11 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 r8_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) r4_6 (r6_0 G r0_6))
                              · rcases e26 G with r2_10|b2_10
                                · rcases e34 G with r3_10|b3_10
                                  · rcases e10 G with r1_2|b1_2
                                    · exact Or.inl (fast9 129763855909665 0 1 2 3 8 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_8 r8_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) (r4_0 G r0_4))
                                    · rcases e35 G with r3_11|b3_11
                                      · rcases e48 G with r6_8|b6_8
                                        · rcases e45 G with r5_9|b5_9
                                          · exact Or.inl (fast9 132302179480065 0 2 3 8 9 5 11 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 (r8_9 G) (r9_5 G r5_9) r5_11 (r11_10 G) (r10_4 G r4_10) (r4_0 G r0_4))
                                          · rcases e6 G with r0_8|b0_8
                                            · exact Or.inl (fast9 92397772419585 0 2 3 10 11 5 4 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) r4_6 r6_8 (r8_0 G r0_8))
                                            · exact Or.inr (fast10 662271706465 0 6 7 3 2 1 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_1 G b1_2) b1_5 (b5_4 G) b4_9 (b9_8 G) (b8_0 G b0_8))
                                        · exact Or.inr (fast10 589927236385 0 1 2 3 7 5 4 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 (b7_5 G b5_7) (b5_4 G) b4_9 (b9_8 G) (b8_6 G b6_8) (b6_0 G b0_6))
                                      · exact Or.inr (fast10 95041730659105 0 1 2 3 11 10 9 4 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_11 (b11_10 G) (b10_9 G b9_10) (b9_4 G b4_9) (b4_5 G) b5_7 (b7_0 G b0_7))
                                  · exact Or.inr (fast10 6943254280225 0 1 5 4 9 10 3 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 b9_10 (b10_3 G b3_10) (b3_2 G) b2_7 (b7_6 G) (b6_0 G b0_6))
                                · exact Or.inr (fast10 6943254284065 0 1 5 4 9 10 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 b9_10 (b10_2 G b2_10) (b2_3 G) b3_7 (b7_6 G) (b6_0 G b0_6))
                      · rcases e28 G with r3_4|b3_4
                        · rcases e8 G with r0_10|b0_10
                          · rcases e39 G with r4_9|b4_9
                            · exact Or.inl (fast9 150993878004225 0 2 3 8 9 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) r5_11 (r11_10 G) (r10_0 G r0_10))
                            · exact Or.inr (fast10 130088657262625 0 1 5 4 9 10 11 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 b9_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_7 (b7_0 G b0_7))
                          · exact Or.inr (fast10 169738268342305 0 1 5 7 6 9 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_7 (b7_6 G) b6_9 (b9_3 G b3_9) (b3_2 G) b2_11 (b11_10 G) (b10_0 G b0_10))
                        · exact Or.inr (fast10 132562558408225 0 1 5 4 3 2 11 10 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_11 (b11_10 G) (b10_9 G b9_10) (b9_7 G b7_9) (b7_0 G b0_7))
                · rcases e59 G with r9_11|b9_11
                  · rcases e22 G with r2_6|b2_6
                    · rcases e46 G with r5_10|b5_10
                      · exact Or.inl (fast9 94845921665280 2 3 8 9 11 10 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_9 G) r9_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) r4_6 (r6_2 G r2_6))
                      · rcases e55 G with r7_11|b7_11
                        · exact Or.inl (fast9 88250431054080 2 3 8 9 11 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_9 G) r9_11 (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5))
                        · exact Or.inr (fast10 132230778867745 0 1 8 9 3 7 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_3 G b3_9) b3_7 b7_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
                    · exact Or.inr (fast10 290037847585 0 1 8 9 3 2 6 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) (b4_0 G b0_4))
                  · rcases e23 G with r2_7|b2_7
                    · exact Or.inl (fast9 127558790488320 2 3 8 10 4 5 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 r8_10 (r10_4 G r4_10) (r4_5 G) r5_11 (r11_6 G r6_11) (r6_7 G) (r7_2 G r2_7))
                    · rcases e46 G with r5_10|b5_10
                      · rcases e18 G with r1_10|b1_10
                        · rcases e57 G with r8_11|b8_11
                          · exact Or.inl (fast9 108881721461025 0 1 10 4 5 11 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_4 G r4_10) (r4_5 G) r5_11 (r11_8 G r8_11) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                          · rcases e54 G with r7_10|b7_10
                            · exact Or.inl (fast9 108852817627425 0 1 10 7 6 11 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_7 G r7_10) (r7_6 G) r6_11 (r11_4 G r4_11) (r4_5 G) (r5_2 G r2_5) (r2_0 G r0_2))
                            · exact Or.inr (fast10 113548258312225 0 1 6 9 8 11 10 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_9 (b9_8 G) b8_11 (b11_10 G) (b10_7 G b7_10) (b7_5 G b5_7) (b5_4 G) (b4_0 G b0_4))
                        · exact Or.inr (fast10 74013034047265 0 1 10 11 9 3 2 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_9 G b9_11) (b9_3 G b3_9) (b3_2 G) b2_7 (b7_5 G b5_7) (b5_4 G) (b4_0 G b0_4))
                      · exact Or.inr (fast10 132354846380065 0 1 6 7 3 9 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) b3_9 b9_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
            · rcases e27 G with r2_11|b2_11
              · rcases e59 G with r9_11|b9_11
                · rcases e26 G with r2_10|b2_10
                  · rcases e35 G with r3_11|b3_11
                    · rcases e54 G with r7_10|b7_10
                      · exact Or.inl (fast9 98146563006720 2 3 8 9 11 4 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_9 G) r9_11 (r11_4 G r4_11) r4_6 (r6_7 G) r7_10 (r10_2 G r2_10))
                      · rcases e52 G with r7_8|b7_8
                        · exact Or.inl (fast9 150647143276800 2 3 8 7 6 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_7 G r7_8) (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_11 (r11_10 G) (r10_2 G r2_10))
                        · rcases e49 G with r6_9|b6_9
                          · exact Or.inl (fast9 150920947441920 2 3 8 9 6 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_9 G) (r9_6 G r6_9) (r6_4 G r4_6) (r4_5 G) r5_11 (r11_10 G) (r10_2 G r2_10))
                          · rcases e19 G with r1_11|b1_11
                            · rcases e29 G with r3_5|b3_5
                              · exact Or.inl (fast9 53072918767905 0 1 11 9 8 3 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_9 G r9_11) (r9_8 G) (r8_3 G r3_8) r3_5 (r5_4 G) (r4_2 G r2_4) (r2_0 G r0_2))
                              · rcases e55 G with r7_11|b7_11
                                · exact Or.inl (fast9 88250431054080 2 3 8 9 11 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_9 G) r9_11 (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5))
                                · exact Or.inr (fast10 95246327713825 0 1 6 7 11 10 4 5 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) (b5_3 G b3_5) b3_9 (b9_0 G b0_9))
                            · rcases e23 G with r2_7|b2_7
                              · exact Or.inl (fast9 88251249926400 2 3 8 9 11 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_9 G) r9_11 (r11_5 G r5_11) (r5_4 G) r4_6 (r6_7 G) (r7_2 G r2_7))
                              · exact Or.inr (fast10 57863685117985 0 1 11 10 4 5 7 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_7 (b7_2 G b2_7) (b2_3 G) b3_9 (b9_0 G b0_9))
                    · exact Or.inr (fast10 149122394263585 0 1 6 7 5 4 10 11 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_10 (b10_11 G) (b11_3 G b3_11) b3_9 (b9_0 G b0_9))
                  · exact Or.inr (fast10 8384905910305 0 1 6 7 5 4 10 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_10 (b10_2 G b2_10) (b2_3 G) b3_9 (b9_0 G b0_9))
                · rcases e4 G with r0_6|b0_6
                  · exact Or.inl (fast9 111068013146625 0 2 3 8 10 11 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 r8_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) r4_6 (r6_0 G r0_6))
                  · exact Or.inr (fast10 111534297874465 0 1 5 4 10 11 9 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_11 G) (b11_9 G b9_11) (b9_3 G b3_9) b3_7 (b7_6 G) (b6_0 G b0_6))
              · exact Or.inr (fast10 111740288534305 0 1 5 4 10 11 2 3 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_7 b7_9 (b9_0 G b0_9))
        · rcases e2 G with r0_4|b0_4
          · rcases e59 G with r9_11|b9_11
            · rcases e40 G with r4_10|b4_10
              · rcases e54 G with r7_10|b7_10
                · exact Or.inl (fast9 97046766362880 2 3 8 9 11 6 7 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_9 G) r9_11 (r11_6 G r6_11) (r6_7 G) r7_10 (r10_4 G r4_10) (r4_2 G r2_4))
                · rcases e12 G with r1_4|b1_4
                  · exact Or.inl (fast9 88403316279585 0 1 4 5 11 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_11 (r11_9 G r9_11) (r9_8 G) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                  · rcases e4 G with r0_6|b0_6
                    · exact Or.inl (fast9 105914052391425 0 2 3 8 9 11 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 (r8_9 G) r9_11 (r11_5 G r5_11) (r5_4 G) r4_6 (r6_0 G r0_6))
                    · exact Or.inr (fast10 726695101825 0 6 7 3 2 5 4 1 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_5 (b5_4 G) (b4_1 G b1_4) b1_8 (b8_9 G) (b9_0 G b0_9))
              · rcases e55 G with r7_11|b7_11
                · exact Or.inl (fast9 105915907387905 0 2 3 8 9 11 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 (r8_9 G) r9_11 (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
                · exact Or.inr (fast10 76554310162465 0 1 7 11 10 4 5 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_9 (b9_0 G b0_9))
            · rcases e40 G with r4_10|b4_10
              · rcases e50 G with r6_10|b6_10
                · rcases e37 G with r4_7|b4_7
                  · exact Or.inl (fast9 111070119801345 0 2 3 8 10 11 6 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 r8_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_4 G r4_7) (r4_0 G r0_4))
                  · rcases e48 G with r6_8|b6_8
                    · exact Or.inl (fast9 129759644824065 0 2 3 8 6 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 (r8_6 G r6_8) r6_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) (r4_0 G r0_4))
                    · exact Or.inr (fast10 363520943905 0 1 6 8 9 3 2 5 4 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_5 (b5_4 G) b4_7 (b7_0 G b0_7))
                · exact Or.inr (fast10 167814693409825 0 1 5 2 3 7 6 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_2 G b2_5) (b2_3 G) b3_7 (b7_6 G) b6_10 (b10_11 G) (b11_9 G b9_11) (b9_0 G b0_9))
              · exact Or.inr (fast10 167813774263585 0 1 7 3 2 5 4 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_3 G b3_7) (b3_2 G) b2_5 (b5_4 G) b4_10 (b10_11 G) (b11_9 G b9_11) (b9_0 G b0_9))
          · exact Or.inr (fast10 727580824705 0 4 5 2 3 7 6 1 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_7 (b7_6 G) (b6_1 G b1_6) b1_8 (b8_9 G) (b9_0 G b0_9))

theorem b910_116 (r0_2 : G.red 0 2) (r4_6 : G.red 4 6) (b1_5 : G.blue 1 5) (b3_7 : G.blue 3 7) (r8_10 : G.red 8 10) (b0_9 : G.blue 0 9) (r2_4 : G.red 2 4) (r6_11 : G.red 6 11) (_b1_9 : G.blue 1 9) (b3_9 : G.blue 3 9) (r4_11 : G.red 4 11) (b1_8 : G.blue 1 8) (b1_7 : G.blue 1 7) (r5_11 : G.red 5 11) (b3_8 : G.blue 3 8) (r2_6 : G.red 2 6) (b7_9 : G.blue 7 9) (r0_11 : G.red 0 11) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e45 G with r5_9|b5_9
  · exact Or.inl (fast9 167568204890625 0 2 6 4 5 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_6 (r6_4 G r4_6) (r4_5 G) r5_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
  · rcases e40 G with r4_10|b4_10
    · rcases e11 G with r1_3|b1_3
      · rcases e54 G with r7_10|b7_10
        · exact Or.inl (fast9 167127747474465 0 1 3 2 4 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_4 r4_6 (r6_7 G) r7_10 (r10_11 G) (r11_0 G r0_11))
        · rcases e43 G with r5_7|b5_7
          · exact Or.inl (fast9 158331694298145 0 1 3 2 4 5 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_4 (r4_5 G) r5_7 (r7_6 G) r6_11 (r11_0 G r0_11))
          · rcases e2 G with r0_4|b0_4
            · rcases e25 G with r2_9|b2_9
              · exact Or.inl (fast9 166395623519265 0 1 3 2 9 8 10 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_9 (r9_8 G) r8_10 (r10_4 G r4_10) r4_11 (r11_0 G r0_11))
              · rcases e50 G with r6_10|b6_10
                · exact Or.inl (fast9 164926836913185 0 1 3 2 6 10 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_6 r6_10 (r10_4 G r4_10) (r4_5 G) r5_11 (r11_0 G r0_11))
                · rcases e27 G with r2_11|b2_11
                  · rcases e35 G with r3_11|b3_11
                    · rcases e52 G with r7_8|b7_8
                      · exact Or.inl (fast9 8827852895265 0 1 3 2 6 7 8 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_6 (r6_7 G) r7_8 r8_10 (r10_4 G r4_10) (r4_0 G r0_4))
                      · rcases e49 G with r6_9|b6_9
                        · exact Or.inl (fast9 9238559142945 0 1 3 2 6 9 8 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_6 r6_9 (r9_8 G) r8_10 (r10_4 G r4_10) (r4_0 G r0_4))
                        · rcases e38 G with r4_8|b4_8
                          · exact Or.inl (fast9 167155916485665 0 1 3 2 6 4 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_6 (r6_4 G r4_6) r4_8 r8_10 (r10_11 G) (r11_0 G r0_11))
                          · rcases e59 G with r9_11|b9_11
                            · exact Or.inl (fast9 165506565092385 0 1 3 2 4 10 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_4 r4_10 (r10_8 G r8_10) (r8_9 G) r9_11 (r11_0 G r0_11))
                            · exact Or.inr (fast10 167836168486945 0 1 5 4 8 7 6 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_7 G b7_8) (b7_6 G) b6_10 (b10_11 G) (b11_9 G b9_11) (b9_0 G b0_9))
                    · exact Or.inr (fast10 130430727653665 0 1 5 7 6 10 11 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_7 (b7_6 G) b6_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_9 (b9_0 G b0_9))
                  · exact Or.inr (fast10 130430727657505 0 1 5 7 6 10 11 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_7 (b7_6 G) b6_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_9 (b9_0 G b0_9))
            · rcases e27 G with r2_11|b2_11
              · rcases e50 G with r6_10|b6_10
                · exact Or.inl (fast9 164926836913185 0 1 3 2 6 10 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_6 r6_10 (r10_4 G r4_10) (r4_5 G) r5_11 (r11_0 G r0_11))
                · rcases e34 G with r3_10|b3_10
                  · exact Or.inl (fast9 92359117715745 0 1 3 10 11 5 4 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) r4_6 (r6_2 G r2_6) (r2_0 G r0_2))
                  · exact Or.inr (fast10 6078261256225 0 1 7 6 10 3 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_10 (b10_3 G b3_10) b3_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))
              · exact Or.inr (fast10 111777600800545 0 1 5 7 10 11 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_7 b7_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_8 (b8_9 G) (b9_0 G b0_9))
      · rcases e25 G with r2_9|b2_9
        · rcases e52 G with r7_8|b7_8
          · exact Or.inl (fast9 158554464387585 0 2 9 8 7 6 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_11 (r11_0 G r0_11))
          · rcases e43 G with r5_7|b5_7
            · exact Or.inl (fast9 113903693594880 2 4 5 7 6 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_4 (r4_5 G) r5_7 (r7_6 G) r6_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9))
            · rcases e12 G with r1_4|b1_4
              · exact Or.inl (fast9 95137824966945 0 1 4 5 11 10 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
              · rcases e4 G with r0_6|b0_6
                · exact Or.inl (fast9 111274171564545 0 2 9 8 10 11 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_9 (r9_8 G) r8_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) r4_6 (r6_0 G r0_6))
                · rcases e23 G with r2_7|b2_7
                  · exact Or.inl (fast9 113903125397760 2 7 6 4 5 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9))
                  · exact Or.inr (fast10 371955300385 0 1 4 5 9 8 3 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_7 (b7_6 G) (b6_0 G b0_6))
        · rcases e37 G with r4_7|b4_7
          · rcases e18 G with r1_10|b1_10
            · exact Or.inl (fast9 73669297965345 0 1 10 11 5 4 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) r4_7 (r7_6 G) (r6_2 G r2_6) (r2_0 G r0_2))
            · rcases e48 G with r6_8|b6_8
              · rcases e29 G with r3_5|b3_5
                · exact Or.inl (fast9 167155937391105 0 2 3 5 4 6 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_5 (r5_4 G) r4_6 r6_8 r8_10 (r10_11 G) (r11_0 G r0_11))
                · rcases e2 G with r0_4|b0_4
                  · rcases e42 G with r5_6|b5_6
                    · rcases e34 G with r3_10|b3_10
                      · exact Or.inl (fast9 92361248551425 0 2 3 10 11 5 6 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_10 (r10_11 G) (r11_5 G r5_11) r5_6 (r6_7 G) (r7_4 G r4_7) (r4_0 G r0_4))
                      · rcases e39 G with r4_9|b4_9
                        · exact Or.inl (fast9 167568203907585 0 2 6 5 4 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_6 (r6_5 G r5_6) (r5_4 G) r4_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                        · rcases e19 G with r1_11|b1_11
                          · exact Or.inl (fast9 57196188010785 0 1 11 10 8 6 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_8 G r8_10) (r8_6 G r6_8) (r6_5 G r5_6) (r5_4 G) (r4_2 G r2_4) (r2_0 G r0_2))
                          · rcases e43 G with r5_7|b5_7
                            · exact Or.inl (fast9 167157279425025 0 2 4 5 7 6 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_4 (r4_5 G) r5_7 (r7_6 G) r6_8 r8_10 (r10_11 G) (r11_0 G r0_11))
                            · rcases e30 G with r3_6|b3_6
                              · exact Or.inl (fast9 129763923014145 0 2 3 6 8 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_6 r6_8 r8_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) (r4_0 G r0_4))
                              · exact Or.inr (fast10 57863788122145 0 1 11 10 3 6 7 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_3 G b3_10) b3_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_9 (b9_0 G b0_9))
                    · rcases e35 G with r3_11|b3_11
                      · exact Or.inl (fast9 75894337647105 0 2 3 11 10 8 6 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_6 G r6_8) (r6_7 G) (r7_4 G r4_7) (r4_0 G r0_4))
                      · rcases e39 G with r4_9|b4_9
                        · exact Or.inl (fast9 167569273455105 0 2 6 7 4 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_6 (r6_7 G) (r7_4 G r4_7) r4_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                        · exact Or.inr (fast10 74356210880545 0 1 10 11 3 7 6 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_3 G b3_11) b3_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_9 (b9_0 G b0_9))
                  · rcases e59 G with r9_11|b9_11
                    · rcases e34 G with r3_10|b3_10
                      · exact Or.inl (fast9 109367203733760 2 3 10 4 5 11 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_4 G r4_10) (r4_5 G) r5_11 (r11_9 G r9_11) (r9_8 G) (r8_6 G r6_8) (r6_2 G r2_6))
                      · rcases e54 G with r7_10|b7_10
                        · exact Or.inl (fast9 78436994515200 2 4 5 11 9 8 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_4 (r4_5 G) r5_11 (r11_9 G r9_11) (r9_8 G) r8_10 (r10_7 G r7_10) (r7_6 G) (r6_2 G r2_6))
                        · rcases e14 G with r1_6|b1_6
                          · exact Or.inl (fast9 165507689152545 0 1 6 7 4 10 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_4 G r4_7) r4_10 (r10_8 G r8_10) (r8_9 G) r9_11 (r11_0 G r0_11))
                          · exact Or.inr (fast10 6048448145185 0 1 6 7 10 3 2 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_10 (b10_3 G b3_10) (b3_2 G) b2_9 (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))
                    · rcases e50 G with r6_10|b6_10
                      · rcases e21 G with r2_5|b2_5
                        · exact Or.inl (fast9 167157278441985 0 2 5 4 7 6 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_5 (r5_4 G) r4_7 (r7_6 G) r6_8 r8_10 (r10_11 G) (r11_0 G r0_11))
                        · exact Or.inr (fast10 74012497180705 0 1 10 11 9 7 3 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_9 G b9_11) (b9_7 G b7_9) (b7_3 G b3_7) (b3_2 G) b2_5 (b5_4 G) (b4_0 G b0_4))
                      · exact Or.inr (fast10 130293295624225 0 1 3 7 6 10 11 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_7 (b7_6 G) b6_10 (b10_11 G) (b11_9 G b9_11) (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))
              · rcases e39 G with r4_9|b4_9
                · exact Or.inl (fast9 167569273455105 0 2 6 7 4 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_6 (r6_7 G) (r7_4 G r4_7) r4_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                · rcases e3 G with r0_5|b0_5
                  · rcases e35 G with r3_11|b3_11
                    · rcases e46 G with r5_10|b5_10
                      · rcases e49 G with r6_9|b6_9
                        · exact Or.inl (fast9 167569306878465 0 2 4 7 6 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_4 r4_7 (r7_6 G) r6_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                        · rcases e8 G with r0_10|b0_10
                          · exact Or.inl (fast9 80266052186625 0 2 3 11 6 7 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_6 G r6_11) (r6_7 G) (r7_4 G r4_7) (r4_5 G) r5_10 (r10_0 G r0_10))
                          · rcases e27 G with r2_11|b2_11
                            · rcases e59 G with r9_11|b9_11
                              · exact Or.inl (fast9 78434702733825 0 2 3 11 9 8 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_9 G r9_11) (r9_8 G) r8_10 (r10_4 G r4_10) (r4_5 G) (r5_0 G r0_5))
                              · exact Or.inr (fast10 169896893769505 0 1 7 6 8 3 2 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_8 (b8_3 G b3_8) (b3_2 G) b2_9 b9_11 (b11_10 G) (b10_0 G b0_10))
                            · exact Or.inr (fast10 169832754460705 0 1 3 7 6 8 9 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_7 (b7_6 G) b6_8 (b8_9 G) (b9_2 G b2_9) b2_11 (b11_10 G) (b10_0 G b0_10))
                      · rcases e27 G with r2_11|b2_11
                        · rcases e19 G with r1_11|b1_11
                          · exact Or.inl (fast9 52778547823905 0 1 11 3 2 6 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) (r3_2 G) r2_6 (r6_7 G) (r7_4 G r4_7) (r4_5 G) (r5_0 G r0_5))
                          · exact Or.inr (fast10 186252138061840 1 3 7 6 8 9 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 b3_7 (b7_6 G) b6_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_10 (b10_11 G) (b11_1 G b1_11))
                        · exact Or.inr (fast10 113937706730785 0 1 7 3 2 11 10 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_3 G b3_7) (b3_2 G) b2_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_9 (b9_0 G b0_9))
                    · exact Or.inr (fast10 169623125458960 1 5 4 9 8 6 7 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_3 G b3_7) b3_11 (b11_10 G) (b10_1 G b1_10))
                  · exact Or.inr (fast10 572114167585 0 1 7 6 8 3 2 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_8 (b8_3 G b3_8) (b3_2 G) b2_9 (b9_4 G b4_9) (b4_5 G) (b5_0 G b0_5))
          · rcases e54 G with r7_10|b7_10
            · rcases e18 G with r1_10|b1_10
              · exact Or.inl (fast9 161629375759905 0 1 10 7 6 2 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_7 G r7_10) (r7_6 G) (r6_2 G r2_6) r2_4 (r4_5 G) r5_11 (r11_0 G r0_11))
              · rcases e35 G with r3_11|b3_11
                · rcases e4 G with r0_6|b0_6
                  · exact Or.inl (fast9 78067629699585 0 2 3 11 5 4 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_5 G r5_11) (r5_4 G) r4_10 (r10_7 G r7_10) (r7_6 G) (r6_0 G r0_6))
                  · exact Or.inr (fast10 427793335585 0 1 8 3 2 9 5 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_3 G b3_8) (b3_2 G) b2_9 (b9_5 G b5_9) (b5_4 G) b4_7 (b7_6 G) (b6_0 G b0_6))
                · rcases e30 G with r3_6|b3_6
                  · exact Or.inl (fast9 164928162312705 0 2 3 6 7 10 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_6 (r6_7 G) r7_10 (r10_4 G r4_10) (r4_5 G) r5_11 (r11_0 G r0_11))
                  · exact Or.inr (fast10 74356463521825 0 1 10 11 3 6 7 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_3 G b3_11) b3_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_9 (b9_0 G b0_9))
            · rcases e27 G with r2_11|b2_11
              · rcases e35 G with r3_11|b3_11
                · rcases e48 G with r6_8|b6_8
                  · rcases e4 G with r0_6|b0_6
                    · rcases e39 G with r4_9|b4_9
                      · exact Or.inl (fast9 70884296897025 0 2 3 11 5 4 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_5 G r5_11) (r5_4 G) r4_9 (r9_8 G) (r8_6 G r6_8) (r6_0 G r0_6))
                      · rcases e19 G with r1_11|b1_11
                        · rcases e43 G with r5_7|b5_7
                          · exact Or.inl (fast9 52778864362785 0 1 11 3 2 4 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) (r3_2 G) r2_4 (r4_5 G) r5_7 (r7_6 G) (r6_0 G r0_6))
                          · rcases e44 G with r5_8|b5_8
                            · exact Or.inl (fast9 52811076617505 0 1 11 3 2 4 5 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) (r3_2 G) r2_4 (r4_5 G) r5_8 (r8_6 G r6_8) (r6_0 G r0_6))
                            · rcases e59 G with r9_11|b9_11
                              · rcases e8 G with r0_10|b0_10
                                · rcases e29 G with r3_5|b3_5
                                  · exact Or.inl (fast9 62672237782305 0 1 11 6 2 3 5 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_6 G r6_11) (r6_2 G r2_6) (r2_3 G) r3_5 (r5_4 G) r4_10 (r10_0 G r0_10))
                                  · rcases e14 G with r1_6|b1_6
                                    · exact Or.inl (fast9 115448779133985 0 1 6 2 3 11 5 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) (r2_3 G) r3_11 (r11_5 G r5_11) (r5_4 G) r4_10 (r10_0 G r0_10))
                                    · exact Or.inr (fast10 718390266145 0 1 6 7 4 5 8 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_8 (b8_3 G b3_8) (b3_2 G) b2_9 (b9_0 G b0_9))
                                · exact Or.inr (fast10 11366907261985 0 1 3 2 9 8 5 4 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_7 b7_10 (b10_0 G b0_10))
                              · rcases e3 G with r0_5|b0_5
                                · exact Or.inl (fast9 57196190107425 0 1 11 10 8 6 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_8 G r8_10) (r8_6 G r6_8) (r6_2 G r2_6) r2_4 (r4_5 G) (r5_0 G r0_5))
                                · exact Or.inr (fast10 113595453617185 0 1 3 2 9 11 10 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_9 b9_11 (b11_10 G) (b10_7 G b7_10) (b7_4 G b4_7) (b4_5 G) (b5_0 G b0_5))
                        · rcases e29 G with r3_5|b3_5
                          · exact Or.inl (fast9 167155937391105 0 2 3 5 4 6 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_5 (r5_4 G) r4_6 r6_8 r8_10 (r10_11 G) (r11_0 G r0_11))
                          · exact Or.inr (fast10 57863149357345 0 1 11 10 7 4 5 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_7 G b7_10) (b7_4 G b4_7) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_9 (b9_0 G b0_9))
                    · exact Or.inr (fast10 427793335585 0 1 8 3 2 9 5 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_3 G b3_8) (b3_2 G) b2_9 (b9_5 G b5_9) (b5_4 G) b4_7 (b7_6 G) (b6_0 G b0_6))
                  · exact Or.inr (fast10 718705821985 0 1 5 4 7 6 8 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_7 (b7_6 G) b6_8 (b8_3 G b3_8) (b3_2 G) b2_9 (b9_0 G b0_9))
                · exact Or.inr (fast10 130430912465185 0 1 5 4 7 10 11 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_7 b7_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_9 (b9_0 G b0_9))
              · exact Or.inr (fast10 95247083779105 0 1 3 2 11 10 7 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_11 (b11_10 G) (b10_7 G b7_10) (b7_4 G b4_7) (b4_5 G) b5_9 (b9_0 G b0_9))
    · rcases e27 G with r2_11|b2_11
      · rcases e30 G with r3_6|b3_6
        · rcases e55 G with r7_11|b7_11
          · rcases e6 G with r0_8|b0_8
            · exact Or.inl (fast9 131980123779585 0 2 3 6 4 5 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_6 (r6_4 G r4_6) (r4_5 G) r5_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
            · rcases e26 G with r2_10|b2_10
              · rcases e39 G with r4_9|b4_9
                · exact Or.inl (fast9 167568216502785 0 2 3 6 4 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_6 (r6_4 G r4_6) r4_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                · rcases e18 G with r1_10|b1_10
                  · exact Or.inl (fast9 161628318815265 0 1 10 2 3 6 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_2 G r2_10) (r2_3 G) r3_6 (r6_4 G r4_6) (r4_5 G) r5_11 (r11_0 G r0_11))
                  · rcases e49 G with r6_9|b6_9
                    · exact Or.inl (fast9 130038784139520 2 3 6 9 8 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 r6_9 (r9_8 G) r8_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) (r4_2 G r2_4))
                    · rcases e21 G with r2_5|b2_5
                      · rcases e35 G with r3_11|b3_11
                        · rcases e11 G with r1_3|b1_3
                          · exact Or.inl (fast9 158331944973345 0 1 3 2 5 4 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_5 (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_0 G r0_11))
                          · rcases e25 G with r2_9|b2_9
                            · exact Or.inl (fast9 113902588535040 2 3 6 4 5 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_4 G r4_6) (r4_5 G) r5_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9))
                            · rcases e59 G with r9_11|b9_11
                              · exact Or.inl (fast9 115964172837120 2 3 6 4 5 11 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_4 G r4_6) (r4_5 G) r5_11 (r11_9 G r9_11) (r9_8 G) r8_10 (r10_2 G r2_10))
                              · exact Or.inr (fast10 111574663862305 0 1 5 4 10 11 9 2 3 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_11 G) (b11_9 G b9_11) (b9_2 G b2_9) (b2_3 G) b3_8 (b8_0 G b0_8))
                        · exact Or.inr (fast10 111740171087905 0 1 5 4 10 11 3 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_11 G) (b11_3 G b3_11) b3_7 (b7_6 G) b6_9 (b9_0 G b0_9))
                      · exact Or.inr (fast10 387427244065 0 1 7 6 9 4 5 2 3 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_9 (b9_4 G b4_9) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_8 (b8_0 G b0_8))
              · exact Or.inr (fast10 6161134024225 0 1 5 4 10 2 3 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_2 G b2_10) (b2_3 G) b3_7 b7_9 (b9_8 G) (b8_0 G b0_8))
          · exact Or.inr (fast10 111778406367265 0 1 5 4 10 11 7 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_11 G) (b11_7 G b7_11) (b7_3 G b3_7) b3_8 (b8_9 G) (b9_0 G b0_9))
        · rcases e55 G with r7_11|b7_11
          · rcases e35 G with r3_11|b3_11
            · rcases e26 G with r2_10|b2_10
              · rcases e59 G with r9_11|b9_11
                · rcases e54 G with r7_10|b7_10
                  · exact Or.inl (fast9 59671994507520 2 3 11 9 8 10 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_9 G r9_11) (r9_8 G) r8_10 (r10_7 G r7_10) (r7_6 G) (r6_4 G r4_6) (r4_2 G r2_4))
                  · exact Or.inr (fast10 6225139105825 0 1 5 4 10 7 6 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_7 G b7_10) (b7_6 G) (b6_3 G b3_6) b3_8 (b8_9 G) (b9_0 G b0_9))
                · exact Or.inr (fast10 92804196040720 1 5 4 10 11 9 8 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_3 G b3_8) b3_6 (b6_7 G) (b7_1 G b1_7))
              · exact Or.inr (fast10 6187306481185 0 1 5 4 10 2 3 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_2 G b2_10) (b2_3 G) b3_6 (b6_7 G) b7_9 (b9_0 G b0_9))
            · exact Or.inr (fast10 111740422746145 0 1 5 4 10 11 3 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_11 G) (b11_3 G b3_11) b3_6 (b6_7 G) b7_9 (b9_0 G b0_9))
          · exact Or.inr (fast10 111778406367265 0 1 5 4 10 11 7 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_11 G) (b11_7 G b7_11) (b7_3 G b3_7) b3_8 (b8_9 G) (b9_0 G b0_9))
      · exact Or.inr (fast10 111740288534305 0 1 5 4 10 11 2 3 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_7 b7_9 (b9_0 G b0_9))

theorem b910_117 (r0_2 : G.red 0 2) (r4_6 : G.red 4 6) (b1_5 : G.blue 1 5) (b3_7 : G.blue 3 7) (r8_10 : G.red 8 10) (b0_9 : G.blue 0 9) (r2_4 : G.red 2 4) (r6_11 : G.red 6 11) (b1_9 : G.blue 1 9) (b3_9 : G.blue 3 9) (r4_11 : G.red 4 11) (b1_8 : G.blue 1 8) (b1_7 : G.blue 1 7) (r5_11 : G.red 5 11) (b3_8 : G.blue 3 8) (r2_6 : G.red 2 6) (b7_9 : G.blue 7 9) (b0_11 : G.blue 0 11) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e39 G with r4_9|b4_9
  · rcases e21 G with r2_5|b2_5
    · rcases e50 G with r6_10|b6_10
      · rcases e6 G with r0_8|b0_8
        · exact Or.inl (fast9 92947444335105 0 2 6 10 11 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_6 r6_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) r4_9 (r9_8 G) (r8_0 G r0_8))
        · rcases e14 G with r1_6|b1_6
          · exact Or.inl (fast9 4831897389345 0 1 6 10 8 9 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_10 (r10_8 G r8_10) (r8_9 G) (r9_4 G r4_9) (r4_5 G) (r5_2 G r2_5) (r2_0 G r0_2))
          · rcases e26 G with r2_10|b2_10
            · rcases e52 G with r7_8|b7_8
              · exact Or.inl (fast9 148658860458240 2 4 9 8 7 6 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_4 r4_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) r6_10 (r10_11 G) (r11_5 G r5_11) (r5_2 G r2_5))
              · rcases e23 G with r2_7|b2_7
                · exact Or.inl (fast9 130041277251840 2 5 4 9 8 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_5 (r5_4 G) r4_9 (r9_8 G) r8_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_2 G r2_7))
                · rcases e34 G with r3_10|b3_10
                  · exact Or.inl (fast9 144396959228160 2 3 10 8 9 4 5 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_8 G r8_10) (r8_9 G) (r9_4 G r4_9) (r4_5 G) r5_11 (r11_6 G r6_11) (r6_2 G r2_6))
                  · exact Or.inr (fast10 186033907992385 0 8 9 1 6 7 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_8 (b8_9 G) (b9_1 G b1_9) b1_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_10 (b10_11 G) (b11_0 G b0_11))
            · exact Or.inr (fast10 186187956385825 0 1 6 7 9 8 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_10 (b10_11 G) (b11_0 G b0_11))
      · rcases e23 G with r2_7|b2_7
        · exact Or.inl (fast9 130041277251840 2 5 4 9 8 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_5 (r5_4 G) r4_9 (r9_8 G) r8_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_2 G r2_7))
        · exact Or.inr (fast10 186107241190945 0 1 8 9 3 2 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_7 (b7_6 G) b6_10 (b10_11 G) (b11_0 G b0_11))
    · rcases e54 G with r7_10|b7_10
      · rcases e40 G with r4_10|b4_10
        · rcases e12 G with r1_4|b1_4
          · exact Or.inl (fast9 94560017647905 0 1 4 5 11 10 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_2 G r2_6) (r2_0 G r0_2))
          · rcases e4 G with r0_6|b0_6
            · rcases e48 G with r6_8|b6_8
              · rcases e34 G with r3_10|b3_10
                · exact Or.inl (fast9 92874524209665 0 2 3 10 11 4 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_10 (r10_11 G) (r11_4 G r4_11) r4_9 (r9_8 G) (r8_6 G r6_8) (r6_0 G r0_6))
                · exact Or.inr (fast10 185967795603265 0 9 8 1 4 5 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_9 (b9_8 G) (b8_1 G b1_8) b1_4 (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_10 (b10_11 G) (b11_0 G b0_11))
              · exact Or.inr (fast10 727867155745 0 1 4 5 2 3 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_7 (b7_6 G) b6_8 (b8_9 G) (b9_0 G b0_9))
            · exact Or.inr (fast10 582408693025 0 1 4 5 2 3 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_0 G b0_6))
        · exact Or.inr (fast10 186093156193825 0 1 7 9 3 2 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_9 (b9_3 G b3_9) (b3_2 G) b2_5 (b5_4 G) b4_10 (b10_11 G) (b11_0 G b0_11))
      · exact Or.inr (fast10 186326421885985 0 1 5 2 3 8 9 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_2 G b2_5) (b2_3 G) b3_8 (b8_9 G) (b9_7 G b7_9) b7_10 (b10_11 G) (b11_0 G b0_11))
  · rcases e34 G with r3_10|b3_10
    · rcases e54 G with r7_10|b7_10
      · rcases e42 G with r5_6|b5_6
        · rcases e12 G with r1_4|b1_4
          · exact Or.inl (fast9 7698280319265 0 1 4 5 6 7 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_6 (r6_7 G) r7_10 (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
          · rcases e21 G with r2_5|b2_5
            · rcases e14 G with r1_6|b1_6
              · exact Or.inl (fast9 113249753532705 0 1 6 4 5 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) r5_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
              · rcases e59 G with r9_11|b9_11
                · exact Or.inl (fast9 109212588253440 2 3 10 8 9 11 4 5 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_8 G r8_10) (r8_9 G) r9_11 (r11_4 G r4_11) (r4_5 G) r5_6 (r6_2 G r2_6))
                · rcases e29 G with r3_5|b3_5
                  · rcases e25 G with r2_9|b2_9
                    · exact Or.inl (fast9 8351114338560 2 3 5 4 6 7 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_6 (r6_7 G) r7_10 (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9))
                    · rcases e46 G with r5_10|b5_10
                      · rcases e19 G with r1_11|b1_11
                        · exact Or.inl (fast9 59375646673185 0 1 11 4 5 10 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_4 G r4_11) (r4_5 G) r5_10 (r10_7 G r7_10) (r7_6 G) (r6_2 G r2_6) (r2_0 G r0_2))
                        · rcases e5 G with r0_7|b0_7
                          · exact Or.inl (fast9 131943916450305 0 2 3 5 4 6 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_5 (r5_4 G) r4_6 r6_11 (r11_10 G) (r10_7 G r7_10) (r7_0 G r0_7))
                          · rcases e26 G with r2_10|b2_10
                            · rcases e50 G with r6_10|b6_10
                              · rcases e11 G with r1_3|b1_3
                                · exact Or.inl (fast9 8798077270305 0 1 3 5 4 6 7 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_5 (r5_4 G) r4_6 (r6_7 G) r7_10 (r10_2 G r2_10) (r2_0 G r0_2))
                                · rcases e49 G with r6_9|b6_9
                                  · exact Or.inl (fast9 98372035027200 2 3 5 4 11 6 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_11 (r11_6 G r6_11) r6_9 (r9_8 G) r8_10 (r10_2 G r2_10))
                                  · rcases e40 G with r4_10|b4_10
                                    · rcases e18 G with r1_10|b1_10
                                      · exact Or.inl (fast9 91259539982625 0 1 10 6 11 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_6 G r6_10) r6_11 (r11_4 G r4_11) (r4_5 G) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
                                      · rcases e24 G with r2_8|b2_8
                                        · exact Or.inl (fast9 96797661077760 2 3 5 4 11 6 7 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_11 (r11_6 G r6_11) (r6_7 G) r7_10 (r10_8 G r8_10) (r8_2 G r2_8))
                                        · exact Or.inr (fast10 186114405070465 0 7 6 9 8 2 3 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 (b7_6 G) b6_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) (b3_1 G b1_3) b1_10 (b10_11 G) (b11_0 G b0_11))
                                    · exact Or.inr (fast10 111534398543905 0 1 5 4 10 11 9 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_11 G) (b11_9 G b9_11) (b9_2 G b2_9) (b2_3 G) b3_7 (b7_0 G b0_7))
                              · exact Or.inr (fast10 186094356489505 0 1 4 9 2 3 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_9 (b9_2 G b2_9) (b2_3 G) b3_7 (b7_6 G) b6_10 (b10_11 G) (b11_0 G b0_11))
                            · exact Or.inr (fast10 186162676529185 0 1 5 4 9 7 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_7 G b7_9) (b7_3 G b3_7) (b3_2 G) b2_10 (b10_11 G) (b11_0 G b0_11))
                      · exact Or.inr (fast10 186230914895905 0 1 6 7 3 9 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) b3_9 (b9_4 G b4_9) (b4_5 G) b5_10 (b10_11 G) (b11_0 G b0_11))
                  · rcases e26 G with r2_10|b2_10
                    · rcases e50 G with r6_10|b6_10
                      · rcases e19 G with r1_11|b1_11
                        · exact Or.inl (fast9 61574636374305 0 1 11 4 5 6 7 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_4 G r4_11) (r4_5 G) r5_6 (r6_7 G) r7_10 (r10_2 G r2_10) (r2_0 G r0_2))
                        · rcases e40 G with r4_10|b4_10
                          · rcases e23 G with r2_7|b2_7
                            · rcases e11 G with r1_3|b1_3
                              · exact Or.inl (fast9 4400318069025 0 1 3 10 4 5 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_10 (r10_4 G r4_10) (r4_5 G) r5_6 (r6_7 G) (r7_2 G r2_7) (r2_0 G r0_2))
                              · rcases e45 G with r5_9|b5_9
                                · exact Or.inl (fast9 3661869031680 2 3 10 8 9 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_8 G r8_10) (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_6 (r6_7 G) (r7_2 G r2_7))
                                · rcases e25 G with r2_9|b2_9
                                  · exact Or.inl (fast9 78719858376960 2 4 5 11 6 7 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_4 (r4_5 G) r5_11 (r11_6 G r6_11) (r6_7 G) r7_10 (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9))
                                  · rcases e46 G with r5_10|b5_10
                                    · rcases e58 G with r9_10|b9_10
                                      · rcases e57 G with r8_11|b8_11
                                        · exact Or.inl (fast9 91279202853120 2 3 10 8 11 4 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_8 G r8_10) r8_11 (r11_4 G r4_11) (r4_5 G) r5_6 (r6_7 G) (r7_2 G r2_7))
                                        · exact Or.inr (fast10 176511401807905 0 1 6 7 3 5 4 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) b3_5 (b5_4 G) b4_9 (b9_8 G) b8_11 (b11_0 G b0_11))
                                      · exact Or.inr (fast10 186368351752225 0 1 6 7 3 5 4 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) b3_5 (b5_4 G) b4_9 b9_10 (b10_11 G) (b11_0 G b0_11))
                                    · exact Or.inr (fast10 186299633915425 0 1 6 7 3 2 9 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_9 (b9_5 G b5_9) b5_10 (b10_11 G) (b11_0 G b0_11))
                            · exact Or.inr (fast10 176541467698465 0 1 6 7 2 3 5 4 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_5 (b5_4 G) b4_9 b9_11 (b11_0 G b0_11))
                          · exact Or.inr (fast10 167814093033505 0 1 6 7 3 5 4 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) b3_5 (b5_4 G) b4_10 (b10_11 G) (b11_9 G b9_11) (b9_0 G b0_9))
                      · exact Or.inr (fast10 167814694653985 0 1 4 5 3 7 6 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) b3_7 (b7_6 G) b6_10 (b10_11 G) (b11_9 G b9_11) (b9_0 G b0_9))
                    · exact Or.inr (fast10 186162676529185 0 1 5 4 9 7 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_7 G b7_9) (b7_3 G b3_7) (b3_2 G) b2_10 (b10_11 G) (b11_0 G b0_11))
            · rcases e4 G with r0_6|b0_6
              · rcases e48 G with r6_8|b6_8
                · rcases e58 G with r9_10|b9_10
                  · exact Or.inl (fast9 95073551450625 0 2 4 5 11 10 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_4 (r4_5 G) r5_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_6 G r6_8) (r6_0 G r0_6))
                  · exact Or.inr (fast10 186369104373025 0 1 4 5 2 3 7 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_7 b7_9 b9_10 (b10_11 G) (b11_0 G b0_11))
                · exact Or.inr (fast10 727867155745 0 1 4 5 2 3 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_7 (b7_6 G) b6_8 (b8_9 G) (b9_0 G b0_9))
              · exact Or.inr (fast10 582408693025 0 1 4 5 2 3 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_0 G b0_6))
        · rcases e26 G with r2_10|b2_10
          · rcases e24 G with r2_8|b2_8
            · rcases e35 G with r3_11|b3_11
              · exact Or.inl (fast9 61613290103040 2 3 11 5 4 6 7 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_5 G r5_11) (r5_4 G) r4_6 (r6_7 G) r7_10 (r10_8 G r8_10) (r8_2 G r2_8))
              · exact Or.inr (fast10 176438134607905 0 1 7 6 5 4 9 8 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_9 (b9_8 G) (b8_3 G b3_8) b3_11 (b11_0 G b0_11))
            · exact Or.inr (fast10 701816722465 0 1 8 2 3 7 6 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_2 G b2_8) (b2_3 G) b3_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_9 (b9_0 G b0_9))
          · exact Or.inr (fast10 186162676529185 0 1 5 4 9 7 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_7 G b7_9) (b7_3 G b3_7) (b3_2 G) b2_10 (b10_11 G) (b11_0 G b0_11))
      · exact Or.inr (fast10 186188983201825 0 1 5 4 9 8 3 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_8 G) (b8_3 G b3_8) b3_7 b7_10 (b10_11 G) (b11_0 G b0_11))
    · rcases e43 G with r5_7|b5_7
      · rcases e25 G with r2_9|b2_9
        · exact Or.inl (fast9 113903693594880 2 4 5 7 6 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_4 (r4_5 G) r5_7 (r7_6 G) r6_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9))
        · rcases e42 G with r5_6|b5_6
          · rcases e50 G with r6_10|b6_10
            · rcases e30 G with r3_6|b3_6
              · rcases e38 G with r4_8|b4_8
                · exact Or.inl (fast9 113285187313920 2 3 6 7 5 11 10 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_7 G) (r7_5 G r5_7) r5_11 (r11_10 G) (r10_8 G r8_10) (r8_4 G r4_8) (r4_2 G r2_4))
                · exact Or.inr (fast10 186251260233505 0 1 5 4 8 9 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_10 (b10_11 G) (b11_0 G b0_11))
              · exact Or.inr (fast10 186162793971745 0 1 5 4 9 7 6 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_7 G b7_9) (b7_6 G) (b6_3 G b3_6) b3_10 (b10_11 G) (b11_0 G b0_11))
            · exact Or.inr (fast10 186163079176225 0 1 5 4 9 3 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_3 G b3_9) b3_7 (b7_6 G) b6_10 (b10_11 G) (b11_0 G b0_11))
          · exact Or.inr (fast10 186231194421025 0 1 5 6 7 9 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_6 (b6_7 G) b7_9 (b9_2 G b2_9) (b2_3 G) b3_10 (b10_11 G) (b11_0 G b0_11))
      · exact Or.inr (fast10 186260656586785 0 1 7 5 4 9 8 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_5 G b5_7) (b5_4 G) b4_9 (b9_8 G) (b8_3 G b3_8) b3_10 (b10_11 G) (b11_0 G b0_11))

theorem b910_118 (r0_2 : G.red 0 2) (r4_6 : G.red 4 6) (b1_5 : G.blue 1 5) (b3_7 : G.blue 3 7) (r8_10 : G.red 8 10) (b0_9 : G.blue 0 9) (r2_4 : G.red 2 4) (r6_11 : G.red 6 11) (_b1_9 : G.blue 1 9) (b3_9 : G.blue 3 9) (_r4_11 : G.red 4 11) (b1_8 : G.blue 1 8) (b1_7 : G.blue 1 7) (r5_11 : G.red 5 11) (b3_8 : G.blue 3 8) (b2_6 : G.blue 2 6) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e54 G with r7_10|b7_10
  · rcases e2 G with r0_4|b0_4
    · rcases e25 G with r2_9|b2_9
      · exact Or.inl (fast9 78719858376960 2 4 5 11 6 7 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_4 (r4_5 G) r5_11 (r11_6 G r6_11) (r6_7 G) r7_10 (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9))
      · rcases e34 G with r3_10|b3_10
        · exact Or.inl (fast9 127544800653825 0 2 3 10 7 6 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_10 (r10_7 G r7_10) (r7_6 G) r6_11 (r11_5 G r5_11) (r5_4 G) (r4_0 G r0_4))
        · rcases e9 G with r0_11|b0_11
          · rcases e42 G with r5_6|b5_6
            · rcases e27 G with r2_11|b2_11
              · rcases e53 G with r7_9|b7_9
                · exact Or.inl (fast9 167569558536705 0 2 4 6 7 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_4 r4_6 (r6_7 G) r7_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                · rcases e18 G with r1_10|b1_10
                  · exact Or.inl (fast9 144037188602145 0 1 10 7 6 4 5 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_7 G r7_10) (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_11 (r11_2 G r2_11) (r2_0 G r0_2))
                  · rcases e38 G with r4_8|b4_8
                    · rcases e29 G with r3_5|b3_5
                      · exact Or.inl (fast9 167127751668225 0 2 3 5 4 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_5 (r5_4 G) r4_6 (r6_7 G) r7_10 (r10_11 G) (r11_0 G r0_11))
                      · rcases e59 G with r9_11|b9_11
                        · exact Or.inl (fast9 165507977314305 0 4 5 6 7 10 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) r5_6 (r6_7 G) r7_10 (r10_8 G r8_10) (r8_9 G) r9_11 (r11_0 G r0_11))
                        · rcases e6 G with r0_8|b0_8
                          · exact Or.inl (fast9 57214710055425 0 2 11 10 7 6 5 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_5 G r5_6) (r5_4 G) r4_8 (r8_0 G r0_8))
                          · exact Or.inr (fast10 149096367154465 0 1 7 6 2 3 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_0 G b0_8))
                    · exact Or.inr (fast10 711223174945 0 1 5 4 8 3 2 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_3 G b3_8) (b3_2 G) b2_6 (b6_7 G) b7_9 (b9_0 G b0_9))
              · exact Or.inr (fast10 113976419583265 0 1 7 6 2 11 10 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_2 G b2_6) b2_11 (b11_10 G) (b10_3 G b3_10) b3_8 (b8_9 G) (b9_0 G b0_9))
            · rcases e39 G with r4_9|b4_9
              · rcases e19 G with r1_11|b1_11
                · exact Or.inl (fast9 59954858360865 0 1 11 6 7 10 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_6 G r6_11) (r6_7 G) r7_10 (r10_8 G r8_10) (r8_9 G) (r9_4 G r4_9) (r4_0 G r0_4))
                · rcases e40 G with r4_10|b4_10
                  · rcases e5 G with r0_7|b0_7
                    · exact Or.inl (fast9 130041275154945 0 2 4 9 8 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_4 r4_9 (r9_8 G) r8_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_0 G r0_7))
                    · exact Or.inr (fast10 57684246157345 0 1 11 10 3 8 9 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_3 G b3_10) b3_8 (b8_9 G) (b9_2 G b2_9) b2_6 (b6_7 G) (b7_0 G b0_7))
                  · exact Or.inr (fast10 8384654248225 0 1 7 6 5 4 10 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_10 (b10_3 G b3_10) (b3_2 G) b2_9 (b9_0 G b0_9))
              · rcases e19 G with r1_11|b1_11
                · rcases e6 G with r0_8|b0_8
                  · exact Or.inl (fast9 61613290094625 0 1 11 5 4 6 7 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_5 G r5_11) (r5_4 G) r4_6 (r6_7 G) r7_10 (r10_8 G r8_10) (r8_0 G r0_8))
                  · exact Or.inr (fast10 662338815265 0 1 7 3 2 6 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_3 G b3_7) (b3_2 G) b2_6 (b6_5 G b5_6) (b5_4 G) b4_9 (b9_8 G) (b8_0 G b0_8))
                · exact Or.inr (fast10 57861925852705 0 1 11 10 3 2 6 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_6 (b6_5 G b5_6) (b5_4 G) b4_9 (b9_0 G b0_9))
          · exact Or.inr (fast10 186260719174945 0 1 7 6 2 9 8 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_2 G b2_6) b2_9 (b9_8 G) (b8_3 G b3_8) b3_10 (b10_11 G) (b11_0 G b0_11))
    · exact Or.inr (fast10 727295625025 0 4 5 1 7 6 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) (b5_1 G b1_5) b1_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_8 (b8_9 G) (b9_0 G b0_9))
  · rcases e40 G with r4_10|b4_10
    · rcases e19 G with r1_11|b1_11
      · rcases e59 G with r9_11|b9_11
        · rcases e46 G with r5_10|b5_10
          · exact Or.inl (fast9 59669988509985 0 1 11 9 8 10 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_9 G r9_11) (r9_8 G) r8_10 (r10_5 G r5_10) (r5_4 G) (r4_2 G r2_4) (r2_0 G r0_2))
          · exact Or.inr (fast10 5125342005025 0 1 5 10 7 6 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_10 (b10_7 G b7_10) (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_8 (b8_9 G) (b9_0 G b0_9))
        · exact Or.inr (fast10 167827826820385 0 1 8 3 2 6 7 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_3 G b3_8) (b3_2 G) b2_6 (b6_7 G) b7_10 (b10_11 G) (b11_9 G b9_11) (b9_0 G b0_9))
      · exact Or.inr (fast10 57901896992545 0 1 11 10 7 6 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_8 (b8_9 G) (b9_0 G b0_9))
    · exact Or.inr (fast10 6186484406305 0 1 5 4 10 7 6 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_7 G b7_10) (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_9 (b9_0 G b0_9))

theorem b910_119 (r0_2 : G.red 0 2) (r4_6 : G.red 4 6) (b1_5 : G.blue 1 5) (b3_7 : G.blue 3 7) (r8_10 : G.red 8 10) (b0_9 : G.blue 0 9) (r2_4 : G.red 2 4) (r6_11 : G.red 6 11) (b1_9 : G.blue 1 9) (b3_9 : G.blue 3 9) (r4_11 : G.red 4 11) (b1_8 : G.blue 1 8) (b1_7 : G.blue 1 7) (b5_11 : G.blue 5 11) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e34 G with r3_10|b3_10
  · rcases e54 G with r7_10|b7_10
    · rcases e38 G with r4_8|b4_8
      · rcases e25 G with r2_9|b2_9
        · exact Or.inl (fast9 109505644273920 2 3 10 7 6 11 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_7 G r7_10) (r7_6 G) r6_11 (r11_4 G r4_11) r4_8 (r8_9 G) (r9_2 G r2_9))
        · rcases e42 G with r5_6|b5_6
          · rcases e6 G with r0_8|b0_8
            · exact Or.inl (fast9 4438151934465 0 2 3 10 7 6 5 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_10 (r10_7 G r7_10) (r7_6 G) (r6_5 G r5_6) (r5_4 G) r4_8 (r8_0 G r0_8))
            · rcases e14 G with r1_6|b1_6
              · exact Or.inl (fast9 7722406086945 0 1 6 5 4 8 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_5 G r5_6) (r5_4 G) r4_8 r8_10 (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
              · rcases e2 G with r0_4|b0_4
                · rcases e53 G with r7_9|b7_9
                  · exact Or.inl (fast9 4833852076545 0 2 3 10 8 9 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_10 (r10_8 G r8_10) (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
                  · rcases e27 G with r2_11|b2_11
                    · rcases e49 G with r6_9|b6_9
                      · exact Or.inl (fast9 4914886029825 0 2 3 10 7 6 9 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_10 (r10_7 G r7_10) (r7_6 G) r6_9 (r9_8 G) (r8_4 G r4_8) (r4_0 G r0_4))
                      · rcases e12 G with r1_4|b1_4
                        · exact Or.inl (fast9 7698280319265 0 1 4 5 6 7 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_6 (r6_7 G) r7_10 (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
                        · rcases e26 G with r2_10|b2_10
                          · rcases e35 G with r3_11|b3_11
                            · exact Or.inl (fast9 75868039361025 0 2 3 11 10 7 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_5 G r5_6) (r5_4 G) (r4_0 G r0_4))
                            · exact Or.inr (fast10 88624372867105 0 1 4 5 11 3 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_11 (b11_3 G b3_11) b3_7 (b7_6 G) b6_9 (b9_8 G) (b8_0 G b0_8))
                          · exact Or.inr (fast10 95247615100705 0 1 4 5 11 10 2 3 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_7 b7_9 (b9_0 G b0_9))
                    · rcases e12 G with r1_4|b1_4
                      · exact Or.inl (fast9 7698280319265 0 1 4 5 6 7 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_6 (r6_7 G) r7_10 (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
                      · exact Or.inr (fast10 88624507090465 0 1 4 5 11 2 3 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_11 (b11_2 G b2_11) (b2_3 G) b3_7 b7_9 (b9_8 G) (b8_0 G b0_8))
                · exact Or.inr (fast10 663122769985 0 4 5 1 6 7 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) (b5_1 G b1_5) b1_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_9 (b9_8 G) (b8_0 G b0_8))
          · rcases e18 G with r1_10|b1_10
            · rcases e2 G with r0_4|b0_4
              · rcases e53 G with r7_9|b7_9
                · exact Or.inl (fast9 3661040716065 0 1 10 8 9 7 6 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_4 G r4_6) (r4_2 G r2_4) (r2_0 G r0_2))
                · rcases e49 G with r6_9|b6_9
                  · exact Or.inl (fast9 3742074669345 0 1 10 7 6 9 8 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_7 G r7_10) (r7_6 G) r6_9 (r9_8 G) (r8_4 G r4_8) (r4_2 G r2_4) (r2_0 G r0_2))
                  · rcases e9 G with r0_11|b0_11
                    · rcases e27 G with r2_11|b2_11
                      · rcases e45 G with r5_9|b5_9
                        · exact Or.inl (fast9 161988993288225 0 1 10 8 9 5 4 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_2 G r2_4) r2_11 (r11_0 G r0_11))
                        · rcases e29 G with r3_5|b3_5
                          · exact Or.inl (fast9 3299700279585 0 1 10 7 6 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_7 G r7_10) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
                          · rcases e59 G with r9_11|b9_11
                            · exact Or.inl (fast9 162208030278945 0 1 10 3 2 4 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_3 G r3_10) (r3_2 G) r2_4 r4_8 (r8_9 G) r9_11 (r11_0 G r0_11))
                            · rcases e28 G with r3_4|b3_4
                              · exact Or.inl (fast9 161629367334945 0 1 10 7 6 4 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_7 G r7_10) (r7_6 G) (r6_4 G r4_6) (r4_3 G r3_4) (r3_2 G) r2_11 (r11_0 G r0_11))
                              · rcases e5 G with r0_7|b0_7
                                · exact Or.inl (fast9 126446387741985 0 1 10 3 2 4 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_3 G r3_10) (r3_2 G) r2_4 r4_11 (r11_6 G r6_11) (r6_7 G) (r7_0 G r0_7))
                                · exact Or.inr (fast10 290607031585 0 1 8 9 2 3 4 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_4 (b4_5 G) b5_6 (b6_7 G) (b7_0 G b0_7))
                      · rcases e12 G with r1_4|b1_4
                        · exact Or.inl (fast9 164928757650465 0 1 4 2 3 10 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) (r2_3 G) r3_10 (r10_7 G r7_10) (r7_6 G) r6_11 (r11_0 G r0_11))
                        · exact Or.inr (fast10 88650427889185 0 1 4 5 11 2 3 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_11 (b11_2 G b2_11) (b2_3 G) b3_7 (b7_6 G) b6_9 (b9_0 G b0_9))
                    · exact Or.inr (fast10 176211645981985 0 1 8 9 2 3 7 6 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_7 (b7_6 G) (b6_5 G b5_6) b5_11 (b11_0 G b0_11))
              · exact Or.inr (fast10 289786193185 0 1 8 9 2 3 7 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) (b4_0 G b0_4))
            · exact Or.inr (fast10 74356458817825 0 1 10 11 5 6 7 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_5 G b5_11) b5_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_9 (b9_0 G b0_9))
      · rcases e4 G with r0_6|b0_6
        · rcases e27 G with r2_11|b2_11
          · rcases e45 G with r5_9|b5_9
            · exact Or.inl (fast9 4831997080065 0 2 3 10 8 9 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_10 (r10_8 G r8_10) (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_6 (r6_0 G r0_6))
            · rcases e53 G with r7_9|b7_9
              · exact Or.inl (fast9 76375407133185 0 2 4 11 10 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_4 r4_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_0 G r0_6))
              · rcases e26 G with r2_10|b2_10
                · rcases e11 G with r1_3|b1_3
                  · exact Or.inl (fast9 113251996480545 0 1 3 2 4 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_4 r4_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_0 G r0_6))
                  · rcases e50 G with r6_10|b6_10
                    · rcases e3 G with r0_5|b0_5
                      · exact Or.inl (fast9 127544801636865 0 2 3 10 7 6 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_10 (r10_7 G r7_10) (r7_6 G) r6_11 (r11_4 G r4_11) (r4_5 G) (r5_0 G r0_5))
                      · rcases e18 G with r1_10|b1_10
                        · rcases e29 G with r3_5|b3_5
                          · exact Or.inl (fast9 144036181005345 0 1 10 2 3 5 4 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_2 G r2_10) (r2_3 G) r3_5 (r5_4 G) r4_11 (r11_6 G r6_11) (r6_0 G r0_6))
                          · rcases e43 G with r5_7|b5_7
                            · exact Or.inl (fast9 91261771318305 0 1 10 2 11 4 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_2 G r2_10) r2_11 (r11_4 G r4_11) (r4_5 G) r5_7 (r7_6 G) (r6_0 G r0_6))
                            · rcases e22 G with r2_6|b2_6
                              · rcases e44 G with r5_8|b5_8
                                · rcases e25 G with r2_9|b2_9
                                  · exact Or.inl (fast9 3668060931105 0 1 10 2 9 8 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_2 G r2_10) r2_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) r4_6 (r6_0 G r0_6))
                                  · rcases e48 G with r6_8|b6_8
                                    · exact Or.inl (fast9 3333053367585 0 1 10 3 2 4 5 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_3 G r3_10) (r3_2 G) r2_4 (r4_5 G) r5_8 (r8_6 G r6_8) (r6_0 G r0_6))
                                    · exact Or.inr (fast10 379696264225 0 1 3 2 9 7 6 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_9 (b9_7 G b7_9) (b7_6 G) b6_8 (b8_4 G b4_8) (b4_5 G) (b5_0 G b0_5))
                                · rcases e35 G with r3_11|b3_11
                                  · exact Or.inl (fast9 126444995250465 0 1 10 7 6 4 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_7 G r7_10) (r7_6 G) (r6_4 G r4_6) r4_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                                  · rcases e49 G with r6_9|b6_9
                                    · rcases e42 G with r5_6|b5_6
                                      · exact Or.inl (fast9 108851811009825 0 1 10 3 2 11 4 5 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_3 G r3_10) (r3_2 G) r2_11 (r11_4 G r4_11) (r4_5 G) r5_6 (r6_0 G r0_6))
                                      · rcases e24 G with r2_8|b2_8
                                        · exact Or.inl (fast9 74247250970145 0 1 10 11 4 2 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_4 G r4_11) (r4_2 G r2_4) r2_8 (r8_9 G) (r9_6 G r6_9) (r6_0 G r0_6))
                                        · exact Or.inr (fast10 711227487265 0 1 3 2 8 4 5 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_8 (b8_4 G b4_8) (b4_5 G) b5_6 (b6_7 G) b7_9 (b9_0 G b0_9))
                                    · rcases e8 G with r0_10|b0_10
                                      · rcases e40 G with r4_10|b4_10
                                        · rcases e46 G with r5_10|b5_10
                                          · rcases e23 G with r2_7|b2_7
                                            · exact Or.inl (fast9 108853954152225 0 1 10 5 4 11 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_5 G r5_10) (r5_4 G) r4_11 (r11_2 G r2_11) r2_7 (r7_6 G) (r6_0 G r0_6))
                                            · exact Or.inr (fast10 516850005025 0 1 3 2 7 6 9 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_7 (b7_6 G) b6_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_0 G b0_5))
                                          · exact Or.inr (fast10 95284662648865 0 1 7 3 11 10 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_3 G b3_7) b3_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_8 (b8_9 G) (b9_0 G b0_9))
                                        · exact Or.inr (fast10 76555803308065 0 1 3 11 10 4 5 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_7 (b7_6 G) b6_9 (b9_0 G b0_9))
                                      · exact Or.inr (fast10 169768338337825 0 1 3 7 6 9 8 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_7 (b7_6 G) b6_9 (b9_8 G) (b8_5 G b5_8) b5_11 (b11_10 G) (b10_0 G b0_10))
                              · exact Or.inr (fast10 727551849505 0 1 3 2 6 7 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_8 (b8_9 G) (b9_0 G b0_9))
                        · rcases e25 G with r2_9|b2_9
                          · rcases e48 G with r6_8|b6_8
                            · rcases e44 G with r5_8|b5_8
                              · exact Or.inl (fast9 92393495212545 0 2 3 10 11 4 5 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) r5_8 (r8_6 G r6_8) (r6_0 G r0_6))
                              · rcases e35 G with r3_11|b3_11
                                · exact Or.inl (fast9 61127669326080 2 3 11 4 6 7 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_4 G r4_11) r4_6 (r6_7 G) r7_10 (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9))
                                · exact Or.inr (fast10 74184296845345 0 1 10 11 3 7 9 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_3 G b3_11) b3_7 b7_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_0 G b0_5))
                            · exact Or.inr (fast10 74387094372385 0 1 10 11 5 4 8 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_8 (b8_6 G b6_8) (b6_7 G) b7_9 (b9_0 G b0_9))
                          · exact Or.inr (fast10 169694703596560 1 7 3 2 9 8 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_3 G b3_7) (b3_2 G) b2_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_11 (b11_10 G) (b10_1 G b1_10))
                    · exact Or.inr (fast10 111777404157985 0 1 7 6 10 11 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_8 (b8_9 G) (b9_0 G b0_9))
                · exact Or.inr (fast10 113949782874145 0 1 8 4 5 11 10 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_4 G b4_8) (b4_5 G) b5_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_9 (b9_0 G b0_9))
          · exact Or.inr (fast10 106279778927905 0 1 7 3 2 11 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_3 G b3_7) (b3_2 G) b2_11 (b11_5 G b5_11) (b5_4 G) b4_8 (b8_9 G) (b9_0 G b0_9))
        · rcases e25 G with r2_9|b2_9
          · rcases e21 G with r2_5|b2_5
            · exact Or.inl (fast9 78719857393920 2 5 4 11 6 7 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_5 (r5_4 G) r4_11 (r11_6 G r6_11) (r6_7 G) r7_10 (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9))
            · exact Or.inr (fast10 225928644385 0 1 9 8 4 5 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_7 (b7_6 G) (b6_0 G b0_6))
          · exact Or.inr (fast10 436378830625 0 1 5 4 8 9 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_7 (b7_6 G) (b6_0 G b0_6))
    · rcases e12 G with r1_4|b1_4
      · rcases e24 G with r2_8|b2_8
        · rcases e53 G with r7_9|b7_9
          · exact Or.inl (fast9 70885834950945 0 1 4 11 6 7 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_11 (r11_6 G r6_11) (r6_7 G) r7_9 (r9_8 G) (r8_2 G r2_8) (r2_0 G r0_2))
          · rcases e22 G with r2_6|b2_6
            · rcases e5 G with r0_7|b0_7
              · exact Or.inl (fast9 129744922432545 0 1 4 2 3 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) (r2_3 G) r3_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_0 G r0_7))
              · rcases e45 G with r5_9|b5_9
                · exact Or.inl (fast9 8065953007905 0 1 4 5 9 8 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_9 (r9_8 G) r8_10 (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
                · rcases e39 G with r4_9|b4_9
                  · exact Or.inl (fast9 130038859237665 0 1 4 9 8 10 11 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_9 (r9_8 G) r8_10 (r10_11 G) (r11_6 G r6_11) (r6_2 G r2_6) (r2_0 G r0_2))
                  · rcases e4 G with r0_6|b0_6
                    · rcases e21 G with r2_5|b2_5
                      · exact Or.inl (fast9 148434225161505 0 1 4 5 2 3 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_10 (r10_11 G) (r11_6 G r6_11) (r6_0 G r0_6))
                      · exact Or.inr (fast10 150923547530785 0 1 8 9 3 2 5 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_5 b5_11 (b11_10 G) (b10_7 G b7_10) (b7_0 G b0_7))
                    · exact Or.inr (fast10 132231748452385 0 1 8 9 4 5 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
            · exact Or.inr (fast10 76555228321825 0 1 5 11 10 7 6 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_9 (b9_0 G b0_9))
        · exact Or.inr (fast10 76593765578785 0 1 5 11 10 7 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_11 (b11_10 G) (b10_7 G b7_10) (b7_3 G b3_7) (b3_2 G) b2_8 (b8_9 G) (b9_0 G b0_9))
      · rcases e6 G with r0_8|b0_8
        · rcases e23 G with r2_7|b2_7
          · rcases e25 G with r2_9|b2_9
            · rcases e4 G with r0_6|b0_6
              · exact Or.inl (fast9 76454746613505 0 6 4 11 10 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_4 G r4_6) r4_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) r2_9 (r9_8 G) (r8_0 G r0_8))
              · exact Or.inr (fast10 93085671817345 0 6 7 10 11 5 4 1 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_6 (b6_7 G) b7_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_1 G b1_4) b1_8 (b8_9 G) (b9_0 G b0_9))
            · exact Or.inr (fast10 95247078230305 0 1 4 5 11 10 7 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_11 (b11_10 G) (b10_7 G b7_10) (b7_3 G b3_7) (b3_2 G) b2_9 (b9_0 G b0_9))
          · exact Or.inr (fast10 95247078234145 0 1 4 5 11 10 7 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_11 (b11_10 G) (b10_7 G b7_10) (b7_2 G b2_7) (b2_3 G) b3_9 (b9_0 G b0_9))
        · exact Or.inr (fast10 95221308424225 0 1 4 5 11 10 7 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_11 (b11_10 G) (b10_7 G b7_10) (b7_3 G b3_7) b3_9 (b9_8 G) (b8_0 G b0_8))
  · rcases e25 G with r2_9|b2_9
    · rcases e4 G with r0_6|b0_6
      · rcases e37 G with r4_7|b4_7
        · exact Or.inl (fast9 111276311642625 0 2 9 8 10 11 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_9 (r9_8 G) r8_10 (r10_11 G) (r11_4 G r4_11) r4_7 (r7_6 G) (r6_0 G r0_6))
        · rcases e14 G with r1_6|b1_6
          · exact Or.inl (fast9 95137871169825 0 1 6 4 11 10 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) r4_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
          · exact Or.inr (fast10 132629720829985 0 1 6 7 4 5 11 10 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_11 (b11_10 G) (b10_3 G b3_10) b3_9 (b9_0 G b0_9))
      · rcases e43 G with r5_7|b5_7
        · exact Or.inl (fast9 113903693594880 2 4 5 7 6 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_4 (r4_5 G) r5_7 (r7_6 G) r6_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9))
        · exact Or.inr (fast10 130032726986785 0 1 8 9 3 10 11 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_3 G b3_9) b3_10 (b10_11 G) (b11_5 G b5_11) b5_7 (b7_6 G) (b6_0 G b0_6))
    · rcases e38 G with r4_8|b4_8
      · rcases e14 G with r1_6|b1_6
        · rcases e49 G with r6_9|b6_9
          · exact Or.inl (fast9 130038775679265 0 1 6 9 8 10 11 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_9 (r9_8 G) r8_10 (r10_11 G) (r11_4 G r4_11) (r4_2 G r2_4) (r2_0 G r0_2))
          · rcases e3 G with r0_5|b0_5
            · rcases e23 G with r2_7|b2_7
              · exact Or.inl (fast9 94588947137025 0 2 7 6 11 10 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_7 (r7_6 G) r6_11 (r11_10 G) (r10_8 G r8_10) (r8_4 G r4_8) (r4_5 G) (r5_0 G r0_5))
              · exact Or.inr (fast10 76555798734625 0 1 5 11 10 3 2 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_7 (b7_6 G) b6_9 (b9_0 G b0_9))
            · exact Or.inr (fast10 167470247736865 0 1 7 6 9 2 3 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_9 (b9_2 G b2_9) (b2_3 G) b3_10 (b10_11 G) (b11_5 G b5_11) (b5_0 G b0_5))
        · rcases e37 G with r4_7|b4_7
          · rcases e6 G with r0_8|b0_8
            · rcases e43 G with r5_7|b5_7
              · exact Or.inl (fast9 131981497270785 0 2 4 5 7 6 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_4 (r4_5 G) r5_7 (r7_6 G) r6_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
              · exact Or.inr (fast10 113938021779745 0 1 6 7 5 11 10 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_5 G b5_7) b5_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_9 (b9_0 G b0_9))
            · rcases e43 G with r5_7|b5_7
              · rcases e49 G with r6_9|b6_9
                · rcases e12 G with r1_4|b1_4
                  · rcases e26 G with r2_10|b2_10
                    · exact Or.inl (fast9 131942842566945 0 1 4 5 7 6 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_7 (r7_6 G) r6_11 (r11_10 G) (r10_2 G r2_10) (r2_0 G r0_2))
                    · rcases e9 G with r0_11|b0_11
                      · exact Or.inl (fast9 167569306877985 0 1 4 7 6 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_7 (r7_6 G) r6_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                      · exact Or.inr (fast10 186033907988545 0 8 9 1 6 7 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_8 (b8_9 G) (b9_1 G b1_9) b1_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_10 (b10_11 G) (b11_0 G b0_11))
                  · exact Or.inr (fast10 95219429373985 0 1 4 5 11 10 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_9 (b9_8 G) (b8_0 G b0_8))
                · exact Or.inr (fast10 76529743716385 0 1 5 11 10 3 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_11 (b11_10 G) (b10_3 G b3_10) b3_7 (b7_6 G) b6_9 (b9_8 G) (b8_0 G b0_8))
              · exact Or.inr (fast10 113938021779745 0 1 6 7 5 11 10 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_5 G b5_7) b5_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_9 (b9_0 G b0_9))
          · exact Or.inr (fast10 132629720829985 0 1 6 7 4 5 11 10 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_11 (b11_10 G) (b10_3 G b3_10) b3_9 (b9_0 G b0_9))
      · exact Or.inr (fast10 111777337065505 0 1 7 3 10 11 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_3 G b3_7) b3_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_8 (b8_9 G) (b9_0 G b0_9))

theorem b910_120 (r0_2 : G.red 0 2) (r4_6 : G.red 4 6) (b1_5 : G.blue 1 5) (b3_7 : G.blue 3 7) (r8_10 : G.red 8 10) (b0_9 : G.blue 0 9) (r2_4 : G.red 2 4) (r6_11 : G.red 6 11) (b1_9 : G.blue 1 9) (b3_9 : G.blue 3 9) (b4_11 : G.blue 4 11) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e54 G with r7_10|b7_10
  · rcases e34 G with r3_10|b3_10
    · rcases e16 G with r1_8|b1_8
      · rcases e42 G with r5_6|b5_6
        · exact Or.inl (fast9 4412382120225 0 1 8 10 7 6 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_10 (r10_7 G r7_10) (r7_6 G) (r6_5 G r5_6) (r5_4 G) (r4_2 G r2_4) (r2_0 G r0_2))
        · rcases e8 G with r0_10|b0_10
          · rcases e45 G with r5_9|b5_9
            · exact Or.inl (fast9 10183373129505 0 1 8 9 5 4 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_10 (r10_0 G r0_10))
            · rcases e52 G with r7_8|b7_8
              · exact Or.inl (fast9 9909647607585 0 1 8 7 6 4 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_7 G r7_8) (r7_6 G) (r6_4 G r4_6) (r4_2 G r2_4) (r2_3 G) r3_10 (r10_0 G r0_10))
              · rcases e27 G with r2_11|b2_11
                · rcases e49 G with r6_9|b6_9
                  · exact Or.inl (fast9 10183451772705 0 1 8 9 6 4 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_6 G r6_9) (r6_4 G r4_6) (r4_2 G r2_4) (r2_3 G) r3_10 (r10_0 G r0_10))
                  · rcases e26 G with r2_10|b2_10
                    · rcases e53 G with r7_9|b7_9
                      · exact Or.inl (fast9 10184810760225 0 1 8 9 7 6 4 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_4 G r4_6) (r4_2 G r2_4) r2_10 (r10_0 G r0_10))
                      · rcases e1 G with r0_3|b0_3
                        · exact Or.inl (fast9 4412374751265 0 1 8 10 7 6 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_10 (r10_7 G r7_10) (r7_6 G) (r6_4 G r4_6) (r4_2 G r2_4) (r2_3 G) (r3_0 G r0_3))
                        · rcases e58 G with r9_10|b9_10
                          · exact Or.inl (fast9 5787049527585 0 1 8 9 10 7 6 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) r9_10 (r10_7 G r7_10) (r7_6 G) (r6_4 G r4_6) (r4_2 G r2_4) (r2_0 G r0_2))
                          · exact Or.inr (fast10 95041589911585 0 1 5 4 11 10 9 6 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_10 G) (b10_9 G b9_10) (b9_6 G b6_9) (b6_7 G) (b7_3 G b3_7) (b3_0 G b0_3))
                    · exact Or.inr (fast10 76555797886480 1 5 4 11 10 2 3 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_7 (b7_6 G) b6_9 (b9_1 G b1_9))
                · exact Or.inr (fast10 88688930616865 0 1 5 4 11 2 3 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_2 G b2_11) (b2_3 G) b3_7 b7_8 (b8_9 G) (b9_0 G b0_9))
          · exact Or.inr (fast10 169532399829025 0 1 9 3 7 6 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_3 G b3_9) b3_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_11 (b11_10 G) (b10_0 G b0_10))
      · rcases e42 G with r5_6|b5_6
        · rcases e15 G with r1_7|b1_7
          · exact Or.inl (fast9 92359890569505 0 1 7 10 11 6 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_10 (r10_11 G) (r11_6 G r6_11) (r6_5 G r5_6) (r5_4 G) (r4_2 G r2_4) (r2_0 G r0_2))
          · rcases e27 G with r2_11|b2_11
            · rcases e45 G with r5_9|b5_9
              · exact Or.inl (fast9 161989127512320 2 3 10 8 9 5 4 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_8 G r8_10) (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_6 r6_11 (r11_2 G r2_11))
              · rcases e8 G with r0_10|b0_10
                · rcases e12 G with r1_4|b1_4
                  · exact Or.inl (fast9 7698280319265 0 1 4 5 6 7 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_6 (r6_7 G) r7_10 (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
                  · rcases e53 G with r7_9|b7_9
                    · exact Or.inl (fast9 10412699615745 0 2 4 5 6 7 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_4 (r4_5 G) r5_6 (r6_7 G) r7_9 (r9_8 G) r8_10 (r10_0 G r0_10))
                    · rcases e26 G with r2_10|b2_10
                      · rcases e11 G with r1_3|b1_3
                        · exact Or.inl (fast9 9897876206625 0 1 3 2 4 5 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_4 (r4_5 G) r5_6 (r6_7 G) r7_10 (r10_0 G r0_10))
                        · rcases e50 G with r6_10|b6_10
                          · rcases e19 G with r1_11|b1_11
                            · exact Or.inl (fast9 62674434327585 0 1 11 2 4 5 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_2 G r2_11) r2_4 (r4_5 G) r5_6 (r6_7 G) r7_10 (r10_0 G r0_10))
                            · rcases e24 G with r2_8|b2_8
                              · rcases e39 G with r4_9|b4_9
                                · exact Or.inl (fast9 10185639002625 0 2 8 9 4 5 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) r5_6 (r6_7 G) r7_10 (r10_0 G r0_10))
                                · rcases e59 G with r9_11|b9_11
                                  · exact Or.inl (fast9 109212554830080 2 3 10 8 9 11 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_8 G r8_10) (r8_9 G) r9_11 (r11_6 G r6_11) (r6_5 G r5_6) (r5_4 G) (r4_2 G r2_4))
                                  · rcases e29 G with r3_5|b3_5
                                    · rcases e14 G with r1_6|b1_6
                                      · exact Or.inl (fast9 9930020251425 0 1 6 4 5 3 2 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_8 r8_10 (r10_0 G r0_10))
                                      · rcases e52 G with r7_8|b7_8
                                        · exact Or.inl (fast9 9931948634625 0 2 3 5 4 6 7 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_5 (r5_4 G) r4_6 (r6_7 G) r7_8 r8_10 (r10_0 G r0_10))
                                        · rcases e58 G with r9_10|b9_10
                                          · exact Or.inl (fast9 8286689829120 2 3 5 4 6 7 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_6 (r6_7 G) r7_10 (r10_9 G r9_10) (r9_8 G) (r8_2 G r2_8))
                                          · rcases e21 G with r2_5|b2_5
                                            · rcases e3 G with r0_5|b0_5
                                              · rcases e49 G with r6_9|b6_9
                                                · exact Or.inl (fast9 10411105923585 0 2 3 5 4 6 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_5 (r5_4 G) r4_6 r6_9 (r9_8 G) r8_10 (r10_0 G r0_10))
                                                · rcases e10 G with r1_2|b1_2
                                                  · exact Or.inl (fast9 9897875227425 0 1 2 3 5 4 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 (r5_4 G) r4_6 (r6_7 G) r7_10 (r10_0 G r0_10))
                                                  · exact Or.inr (fast10 148847555326480 1 2 3 7 6 9 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_7 (b7_6 G) b6_9 b9_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_1 G b1_5))
                                              · exact Or.inr (fast10 148868946276385 0 1 3 7 8 9 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_7 b7_8 (b8_9 G) b9_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
                                            · exact Or.inr (fast10 159018001126945 0 1 6 7 3 2 5 4 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_5 (b5_4 G) b4_11 (b11_9 G b9_11) (b9_0 G b0_9))
                                    · rcases e18 G with r1_10|b1_10
                                      · rcases e5 G with r0_7|b0_7
                                        · exact Or.inl (fast9 3301092771105 0 1 10 3 2 4 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_3 G r3_10) (r3_2 G) r2_4 (r4_5 G) r5_6 (r6_7 G) (r7_0 G r0_7))
                                        · rcases e22 G with r2_6|b2_6
                                          · rcases e58 G with r9_10|b9_10
                                            · rcases e48 G with r6_8|b6_8
                                              · exact Or.inl (fast9 3594996156705 0 1 10 9 8 6 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_9 G r9_10) (r9_8 G) (r8_6 G r6_8) (r6_5 G r5_6) (r5_4 G) (r4_2 G r2_4) (r2_0 G r0_2))
                                              · exact Or.inr (fast10 106071352225825 0 1 3 5 4 11 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_5 (b5_4 G) b4_11 (b11_9 G b9_11) (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_0 G b0_7))
                                            · exact Or.inr (fast10 111341130453025 0 1 8 9 10 11 4 5 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_3 G b3_5) b3_7 (b7_0 G b0_7))
                                          · exact Or.inr (fast10 88376085870625 0 1 5 4 11 9 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_9 G b9_11) (b9_3 G b3_9) (b3_2 G) b2_6 (b6_7 G) (b7_0 G b0_7))
                                      · rcases e22 G with r2_6|b2_6
                                        · rcases e49 G with r6_9|b6_9
                                          · rcases e6 G with r0_8|b0_8
                                            · exact Or.inl (fast9 10110425794305 0 8 9 6 5 4 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_8 (r8_9 G) (r9_6 G r6_9) (r6_5 G r5_6) (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_10 (r10_0 G r0_10))
                                            · exact Or.inr (fast10 74330858156065 0 1 10 11 4 5 3 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_3 G b3_5) b3_7 b7_9 (b9_8 G) (b8_0 G b0_8))
                                          · exact Or.inr (fast10 74356778954785 0 1 10 11 4 5 3 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_3 G b3_5) b3_7 (b7_6 G) b6_9 (b9_0 G b0_9))
                                        · exact Or.inr (fast10 159017749472545 0 1 7 6 2 3 5 4 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_5 (b5_4 G) b4_11 (b11_9 G b9_11) (b9_0 G b0_9))
                              · rcases e55 G with r7_11|b7_11
                                · rcases e58 G with r9_10|b9_10
                                  · rcases e44 G with r5_8|b5_8
                                    · exact Or.inl (fast9 161647659720960 2 3 10 8 5 4 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_8 G r8_10) (r8_5 G r5_8) (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_2 G r2_11))
                                    · rcases e18 G with r1_10|b1_10
                                      · exact Or.inl (fast9 73668729768225 0 1 10 11 7 6 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_5 G r5_6) (r5_4 G) (r4_2 G r2_4) (r2_0 G r0_2))
                                      · exact Or.inr (fast10 74384545257505 0 1 10 11 4 5 8 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_8 (b8_2 G b2_8) (b2_3 G) b3_9 (b9_0 G b0_9))
                                  · exact Or.inr (fast10 76311370635280 1 5 4 11 10 9 8 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_7 (b7_1 G b1_7))
                                · exact Or.inr (fast10 88688393746465 0 1 5 4 11 7 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_7 G b7_11) (b7_3 G b3_7) (b3_2 G) b2_8 (b8_9 G) (b9_0 G b0_9))
                          · exact Or.inr (fast10 130430734446625 0 1 3 7 6 10 11 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_7 (b7_6 G) b6_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_9 (b9_0 G b0_9))
                      · exact Or.inr (fast10 95247614117665 0 1 5 4 11 10 2 3 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_7 b7_9 (b9_0 G b0_9))
                · rcases e44 G with r5_8|b5_8
                  · rcases e14 G with r1_6|b1_6
                    · exact Or.inl (fast9 7722407069985 0 1 6 4 5 8 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) r5_8 r8_10 (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
                    · exact Or.inr (fast10 169738239496225 0 1 6 7 3 9 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) b3_9 (b9_5 G b5_9) (b5_4 G) b4_11 (b11_10 G) (b10_0 G b0_10))
                  · exact Or.inr (fast10 169694971052065 0 1 7 3 9 8 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_3 G b3_7) b3_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_11 (b11_10 G) (b10_0 G b0_10))
            · rcases e49 G with r6_9|b6_9
              · rcases e44 G with r5_8|b5_8
                · exact Or.inl (fast9 3742083129600 2 3 10 7 6 9 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_7 G r7_10) (r7_6 G) r6_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) (r4_2 G r2_4))
                · exact Or.inr (fast10 106279779910945 0 1 7 3 2 11 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_3 G b3_7) (b3_2 G) b2_11 (b11_4 G b4_11) (b4_5 G) b5_8 (b8_9 G) (b9_0 G b0_9))
              · exact Or.inr (fast10 88650426906145 0 1 5 4 11 2 3 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_2 G b2_11) (b2_3 G) b3_7 (b7_6 G) b6_9 (b9_0 G b0_9))
        · rcases e18 G with r1_10|b1_10
          · rcases e9 G with r0_11|b0_11
            · rcases e53 G with r7_9|b7_9
              · exact Or.inl (fast9 3661040716065 0 1 10 8 9 7 6 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_4 G r4_6) (r4_2 G r2_4) (r2_0 G r0_2))
              · rcases e27 G with r2_11|b2_11
                · rcases e45 G with r5_9|b5_9
                  · exact Or.inl (fast9 161988993288225 0 1 10 8 9 5 4 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_2 G r2_4) r2_11 (r11_0 G r0_11))
                  · rcases e3 G with r0_5|b0_5
                    · exact Or.inl (fast9 108851778569505 0 1 10 3 2 11 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_3 G r3_10) (r3_2 G) r2_11 (r11_6 G r6_11) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                    · rcases e26 G with r2_10|b2_10
                      · rcases e35 G with r3_11|b3_11
                        · exact Or.inl (fast9 161629367338785 0 1 10 7 6 4 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_7 G r7_10) (r7_6 G) (r6_4 G r4_6) (r4_2 G r2_4) (r2_3 G) r3_11 (r11_0 G r0_11))
                        · rcases e48 G with r6_8|b6_8
                          · rcases e10 G with r1_2|b1_2
                            · rcases e25 G with r2_9|b2_9
                              · exact Or.inl (fast9 167424099877665 0 1 2 9 8 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) r7_10 (r10_11 G) (r11_0 G r0_11))
                              · rcases e4 G with r0_6|b0_6
                                · rcases e43 G with r5_7|b5_7
                                  · exact Or.inl (fast9 5499327628065 0 1 2 3 10 7 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_10 (r10_7 G r7_10) (r7_5 G r5_7) (r5_4 G) r4_6 (r6_0 G r0_6))
                                  · rcases e39 G with r4_9|b4_9
                                    · exact Or.inl (fast9 6004515816225 0 1 2 3 10 8 9 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_10 (r10_8 G r8_10) (r8_9 G) (r9_4 G r4_9) r4_6 (r6_0 G r0_6))
                                    · rcases e5 G with r0_7|b0_7
                                      · rcases e44 G with r5_8|b5_8
                                        · exact Or.inl (fast9 5523486819105 0 1 2 3 10 8 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_10 (r10_8 G r8_10) (r8_5 G r5_8) (r5_4 G) r4_6 (r6_0 G r0_6))
                                        · rcases e29 G with r3_5|b3_5
                                          · exact Or.inl (fast9 7698885403425 0 1 2 4 5 3 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_4 (r4_5 G) (r5_3 G r3_5) r3_10 (r10_7 G r7_10) (r7_6 G) (r6_0 G r0_6))
                                          · rcases e8 G with r0_10|b0_10
                                            · rcases e47 G with r5_11|b5_11
                                              · exact Or.inl (fast9 111050833281825 0 1 2 3 10 11 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) r4_6 (r6_0 G r0_6))
                                              · rcases e50 G with r6_10|b6_10
                                                · rcases e59 G with r9_11|b9_11
                                                  · exact Or.inl (fast9 164407153804065 0 1 2 3 10 6 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_10 (r10_6 G r6_10) r6_8 (r8_9 G) r9_11 (r11_0 G r0_11))
                                                  · rcases e58 G with r9_10|b9_10
                                                    · exact Or.inl (fast9 5942489924385 0 1 2 3 10 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_10 (r10_9 G r9_10) (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_0 G r0_7))
                                                    · exact Or.inr (fast10 111340746207265 0 1 8 9 10 11 3 7 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_10 (b10_11 G) (b11_3 G b3_11) b3_7 (b7_6 G) (b6_5 G b5_6) (b5_0 G b0_5))
                                                · exact Or.inr (fast10 95247463125025 0 1 5 4 11 10 6 7 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_3 G b3_7) b3_9 (b9_0 G b0_9))
                                            · exact Or.inr (fast10 169738520004385 0 1 5 6 7 9 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_6 (b6_7 G) b7_9 (b9_2 G b2_9) (b2_3 G) b3_11 (b11_10 G) (b10_0 G b0_10))
                                      · exact Or.inr (fast10 123435759461665 0 1 8 9 2 3 11 4 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_11 (b11_4 G b4_11) (b4_5 G) b5_7 (b7_0 G b0_7))
                                · exact Or.inr (fast10 88513273161505 0 1 5 4 11 3 2 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_3 G b3_11) (b3_2 G) b2_9 (b9_7 G b7_9) (b7_6 G) (b6_0 G b0_6))
                            · exact Or.inr (fast10 88650682876705 0 1 2 3 11 4 5 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_11 (b11_4 G b4_11) (b4_5 G) b5_6 (b6_7 G) b7_9 (b9_0 G b0_9))
                          · exact Or.inr (fast10 88688796393505 0 1 5 4 11 3 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_3 G b3_11) b3_7 (b7_6 G) b6_8 (b8_9 G) (b9_0 G b0_9))
                      · exact Or.inr (fast10 95247614117665 0 1 5 4 11 10 2 3 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_7 b7_9 (b9_0 G b0_9))
                · rcases e3 G with r0_5|b0_5
                  · exact Or.inl (fast9 164928759747585 0 5 4 2 3 10 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_10 (r10_7 G r7_10) (r7_6 G) r6_11 (r11_0 G r0_11))
                  · exact Or.inr (fast10 141026604443425 0 1 8 9 7 3 2 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_7 G b7_9) (b7_3 G b3_7) (b3_2 G) b2_11 (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
            · exact Or.inr (fast10 176211360305185 0 1 8 9 3 7 6 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_3 G b3_9) b3_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_11 (b11_0 G b0_11))
          · exact Or.inr (fast10 74356745408545 0 1 10 11 4 5 6 7 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_6 (b6_7 G) (b7_3 G b3_7) b3_9 (b9_0 G b0_9))
    · rcases e49 G with r6_9|b6_9
      · rcases e24 G with r2_8|b2_8
        · rcases e52 G with r7_8|b7_8
          · rcases e19 G with r1_11|b1_11
            · exact Or.inl (fast9 57691443562785 0 1 11 10 7 6 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) r6_9 (r9_8 G) (r8_2 G r2_8) (r2_0 G r0_2))
            · rcases e42 G with r5_6|b5_6
              · rcases e35 G with r3_11|b3_11
                · exact Or.inl (fast9 57682887778560 2 3 11 10 7 8 9 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_10 G) (r10_7 G r7_10) r7_8 (r8_9 G) (r9_6 G r6_9) (r6_4 G r4_6) (r4_2 G r2_4))
                · rcases e18 G with r1_10|b1_10
                  · exact Or.inl (fast9 3317165459745 0 1 10 8 7 6 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_7 G r7_8) (r7_6 G) (r6_5 G r5_6) (r5_4 G) (r4_2 G r2_4) (r2_0 G r0_2))
                  · rcases e43 G with r5_7|b5_7
                    · exact Or.inl (fast9 111640279384320 2 4 5 7 10 11 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_4 (r4_5 G) r5_7 r7_10 (r10_11 G) (r11_6 G r6_11) r6_9 (r9_8 G) (r8_2 G r2_8))
                    · rcases e25 G with r2_9|b2_9
                      · exact Or.inl (fast9 95212784451840 2 4 5 6 11 10 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_4 (r4_5 G) r5_6 r6_11 (r11_10 G) (r10_7 G r7_10) r7_8 (r8_9 G) (r9_2 G r2_9))
                      · exact Or.inr (fast10 74356359530785 0 1 10 11 4 5 7 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_7 (b7_3 G b3_7) (b3_2 G) b2_9 (b9_0 G b0_9))
              · rcases e32 G with r3_8|b3_8
                · rcases e18 G with r1_10|b1_10
                  · exact Or.inl (fast9 3742074177825 0 1 10 7 6 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_7 G r7_10) (r7_6 G) r6_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                  · exact Or.inr (fast10 74356745408545 0 1 10 11 4 5 6 7 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_6 (b6_7 G) (b7_3 G b3_7) b3_9 (b9_0 G b0_9))
                · exact Or.inr (fast10 53504392855585 0 1 11 4 5 6 7 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_4 G b4_11) (b4_5 G) b5_6 (b6_7 G) (b7_3 G b3_7) b3_8 (b8_9 G) (b9_0 G b0_9))
          · exact Or.inr (fast10 95286000381985 0 1 5 4 11 10 3 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_10 G) (b10_3 G b3_10) b3_7 b7_8 (b8_9 G) (b9_0 G b0_9))
        · exact Or.inr (fast10 95283852900385 0 1 5 4 11 10 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_8 (b8_9 G) (b9_0 G b0_9))
      · exact Or.inr (fast10 95247496671265 0 1 5 4 11 10 3 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_10 G) (b10_3 G b3_10) b3_7 (b7_6 G) b6_9 (b9_0 G b0_9))
  · rcases e32 G with r3_8|b3_8
    · rcases e25 G with r2_9|b2_9
      · rcases e3 G with r0_5|b0_5
        · exact Or.inl (fast9 111067981689345 0 2 3 8 10 11 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 r8_10 (r10_11 G) (r11_6 G r6_11) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
        · rcases e16 G with r1_8|b1_8
          · rcases e23 G with r2_7|b2_7
            · rcases e50 G with r6_10|b6_10
              · rcases e47 G with r5_11|b5_11
                · exact Or.inl (fast9 92374418530560 2 3 8 10 11 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 r8_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) r4_6 (r6_7 G) (r7_2 G r2_7))
                · rcases e30 G with r3_6|b3_6
                  · rcases e45 G with r5_9|b5_9
                    · exact Or.inl (fast9 287885920545 0 1 8 9 5 4 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_6 (r6_3 G r3_6) (r3_2 G) (r2_0 G r0_2))
                    · rcases e9 G with r0_11|b0_11
                      · exact Or.inl (fast9 167138770175265 0 1 8 3 2 4 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_3 G r3_8) (r3_2 G) r2_4 r4_6 r6_10 (r10_11 G) (r11_0 G r0_11))
                      · rcases e38 G with r4_8|b4_8
                        · rcases e46 G with r5_10|b5_10
                          · exact Or.inl (fast9 6610077649185 0 1 8 4 5 10 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_4 G r4_8) (r4_5 G) r5_10 (r10_6 G r6_10) (r6_3 G r3_6) (r3_2 G) (r2_0 G r0_2))
                          · rcases e19 G with r1_11|b1_11
                            · exact Or.inl (fast9 57754509142305 0 1 11 10 6 3 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_6 G r6_10) (r6_3 G r3_6) r3_8 (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
                            · rcases e21 G with r2_5|b2_5
                              · exact Or.inl (fast9 92371971148065 0 1 8 10 11 6 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_10 (r10_11 G) (r11_6 G r6_11) (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5) (r2_0 G r0_2))
                              · rcases e48 G with r6_8|b6_8
                                · rcases e42 G with r5_6|b5_6
                                  · exact Or.inl (fast9 92371970165025 0 1 8 10 11 6 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_10 (r10_11 G) (r11_6 G r6_11) (r6_5 G r5_6) (r5_4 G) (r4_2 G r2_4) (r2_0 G r0_2))
                                  · exact Or.inr (fast10 186025894757665 0 1 9 3 2 5 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_3 G b3_9) (b3_2 G) b2_5 b5_6 (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
                                · exact Or.inr (fast10 95285866135585 0 1 5 4 11 10 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) b6_8 (b8_9 G) (b9_0 G b0_9))
                        · exact Or.inr (fast10 186253407711265 0 1 5 4 8 9 3 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_9 G) (b9_3 G b3_9) b3_7 b7_10 (b10_11 G) (b11_0 G b0_11))
                  · exact Or.inr (fast10 95247211466785 0 1 5 4 11 10 7 6 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_3 G b3_6) b3_9 (b9_0 G b0_9))
              · exact Or.inr (fast10 95247463125025 0 1 5 4 11 10 6 7 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_3 G b3_7) b3_9 (b9_0 G b0_9))
            · exact Or.inr (fast10 95247077251105 0 1 5 4 11 10 7 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_10 G) (b10_7 G b7_10) (b7_2 G b2_7) (b2_3 G) b3_9 (b9_0 G b0_9))
          · exact Or.inr (fast10 148723454267425 0 1 8 9 3 7 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_3 G b3_9) b3_7 b7_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
      · exact Or.inr (fast10 95247077247265 0 1 5 4 11 10 7 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_10 G) (b10_7 G b7_10) (b7_3 G b3_7) (b3_2 G) b2_9 (b9_0 G b0_9))
    · exact Or.inr (fast10 95285731950625 0 1 5 4 11 10 7 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_10 G) (b10_7 G b7_10) (b7_3 G b3_7) b3_8 (b8_9 G) (b9_0 G b0_9))

theorem b910_121 (r0_2 : G.red 0 2) (r4_6 : G.red 4 6) (b1_5 : G.blue 1 5) (b3_7 : G.blue 3 7) (r8_10 : G.red 8 10) (b0_9 : G.blue 0 9) (r2_4 : G.red 2 4) (b6_11 : G.blue 6 11) (r3_8 : G.red 3 8) (r4_10 : G.red 4 10) (_b1_7 : G.blue 1 7) (r5_10 : G.red 5 10) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e14 G with r1_6|b1_6
  · exact Or.inl (fast9 6627190409505 0 1 6 4 5 10 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) r5_10 (r10_8 G r8_10) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
  · rcases e5 G with r0_7|b0_7
    · exact Or.inl (fast9 5517294907905 0 2 3 8 10 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 r8_10 (r10_5 G r5_10) (r5_4 G) r4_6 (r6_7 G) (r7_0 G r0_7))
    · rcases e58 G with r9_10|b9_10
      · rcases e4 G with r0_6|b0_6
        · exact Or.inl (fast9 6958005891585 0 2 3 8 9 10 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 (r8_9 G) r9_10 (r10_5 G r5_10) (r5_4 G) r4_6 (r6_0 G r0_6))
        · rcases e57 G with r8_11|b8_11
          · rcases e17 G with r1_9|b1_9
            · exact Or.inl (fast9 94781346154785 0 1 9 8 11 10 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) (r4_2 G r2_4) (r2_0 G r0_2))
            · rcases e19 G with r1_11|b1_11
              · exact Or.inl (fast9 59734413019425 0 1 11 8 9 10 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_8 G r8_11) (r8_9 G) r9_10 (r10_5 G r5_10) (r5_4 G) (r4_2 G r2_4) (r2_0 G r0_2))
              · rcases e21 G with r2_5|b2_5
                · rcases e53 G with r7_9|b7_9
                  · exact Or.inl (fast9 9085308576000 2 3 8 9 7 6 4 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_4 G r4_6) r4_10 (r10_5 G r5_10) (r5_2 G r2_5))
                  · rcases e28 G with r3_4|b3_4
                    · rcases e55 G with r7_11|b7_11
                      · exact Or.inl (fast9 111340451078400 2 3 8 9 10 11 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_9 G) r9_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) (r4_2 G r2_4))
                      · rcases e18 G with r1_10|b1_10
                        · exact Or.inl (fast9 3594896501025 0 1 10 9 8 3 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_9 G r9_10) (r9_8 G) (r8_3 G r3_8) r3_4 (r4_5 G) (r5_2 G r2_5) (r2_0 G r0_2))
                        · rcases e25 G with r2_9|b2_9
                          · rcases e52 G with r7_8|b7_8
                            · exact Or.inl (fast9 9304318091520 2 3 4 6 7 8 9 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 r4_6 (r6_7 G) r7_8 (r8_9 G) r9_10 (r10_5 G r5_10) (r5_2 G r2_5))
                            · rcases e2 G with r0_4|b0_4
                              · rcases e11 G with r1_3|b1_3
                                · exact Or.inl (fast9 8065957573665 0 1 3 2 9 8 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_9 (r9_8 G) r8_10 (r10_5 G r5_10) (r5_4 G) (r4_0 G r0_4))
                                · rcases e16 G with r1_8|b1_8
                                  · exact Or.inl (fast9 8121792152865 0 1 8 3 2 9 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_3 G r3_8) (r3_2 G) r2_9 r9_10 (r10_5 G r5_10) (r5_4 G) (r4_0 G r0_4))
                                  · rcases e54 G with r7_10|b7_10
                                    · exact Or.inl (fast9 6959860888065 0 2 3 8 9 10 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 (r8_9 G) r9_10 (r10_7 G r7_10) (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
                                    · rcases e47 G with r5_11|b5_11
                                      · exact Or.inl (fast9 130103158321665 0 2 3 8 9 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 (r8_9 G) r9_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) (r4_0 G r0_4))
                                      · rcases e38 G with r4_8|b4_8
                                        · rcases e12 G with r1_4|b1_4
                                          · exact Or.inl (fast9 5939944196385 0 1 4 5 10 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_10 (r10_9 G r9_10) (r9_8 G) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                                          · exact Or.inr (fast10 93085671817345 0 6 7 10 11 5 4 1 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_6 (b6_7 G) b7_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_1 G b1_4) b1_8 (b8_9 G) (b9_0 G b0_9))
                                        · exact Or.inr (fast10 106280131244065 0 1 3 7 6 11 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_7 (b7_6 G) b6_11 (b11_5 G b5_11) (b5_4 G) b4_8 (b8_9 G) (b9_0 G b0_9))
                              · exact Or.inr (fast10 111778792079425 0 4 5 1 10 11 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) (b5_1 G b1_5) b1_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) b7_8 (b8_9 G) (b9_0 G b0_9))
                          · rcases e38 G with r4_8|b4_8
                            · rcases e6 G with r0_8|b0_8
                              · rcases e41 G with r4_11|b4_11
                                · rcases e11 G with r1_3|b1_3
                                  · exact Or.inl (fast9 8284998546465 0 1 3 2 4 5 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_4 (r4_5 G) r5_10 (r10_9 G r9_10) (r9_8 G) (r8_0 G r0_8))
                                  · rcases e48 G with r6_8|b6_8
                                    · rcases e43 G with r5_7|b5_7
                                      · exact Or.inl (fast9 4769688264960 2 3 4 10 9 8 6 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 r4_10 (r10_9 G r9_10) (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_5 G r5_7) (r5_2 G r2_5))
                                      · rcases e34 G with r3_10|b3_10
                                        · rcases e23 G with r2_7|b2_7
                                          · exact Or.inl (fast9 8285870948865 0 2 7 6 4 5 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_10 (r10_9 G r9_10) (r9_8 G) (r8_0 G r0_8))
                                          · rcases e12 G with r1_4|b1_4
                                            · exact Or.inl (fast9 8284998419745 0 1 4 3 2 5 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) (r3_2 G) r2_5 r5_10 (r10_9 G r9_10) (r9_8 G) (r8_0 G r0_8))
                                            · rcases e47 G with r5_11|b5_11
                                              · exact Or.inl (fast9 113838113698305 0 2 3 4 5 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_4 (r4_5 G) r5_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_0 G r0_8))
                                              · exact Or.inr (fast10 88650109126945 0 1 4 5 11 6 7 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_11 (b11_6 G b6_11) (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_9 (b9_0 G b0_9))
                                        · exact Or.inr (fast10 113938053237025 0 1 5 7 6 11 10 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_7 (b7_6 G) b6_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_9 (b9_0 G b0_9))
                                    · exact Or.inr (fast10 74176853481505 0 1 10 11 6 8 9 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_6 G b6_11) b6_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_7 (b7_0 G b0_7))
                                · exact Or.inr (fast10 88650108143905 0 1 5 4 11 6 7 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_6 G b6_11) (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_9 (b9_0 G b0_9))
                              · exact Or.inr (fast10 74330398554145 0 1 10 11 6 7 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_9 (b9_8 G) (b8_0 G b0_8))
                            · exact Or.inr (fast10 436378830625 0 1 5 4 8 9 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_7 (b7_6 G) (b6_0 G b0_6))
                    · rcases e54 G with r7_10|b7_10
                      · exact Or.inl (fast9 5787058970880 2 3 8 9 10 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_9 G) r9_10 (r10_7 G r7_10) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5))
                      · rcases e24 G with r2_8|b2_8
                        · rcases e23 G with r2_7|b2_7
                          · exact Or.inl (fast9 5787877843200 2 3 8 9 10 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_9 G) r9_10 (r10_5 G r5_10) (r5_4 G) r4_6 (r6_7 G) (r7_2 G r2_7))
                          · exact Or.inr (fast10 167127817672225 0 1 5 4 3 2 7 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_7 b7_10 (b10_11 G) (b11_6 G b6_11) (b6_0 G b0_6))
                        · exact Or.inr (fast10 582407706145 0 1 5 4 3 2 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_0 G b0_6))
                · rcases e38 G with r4_8|b4_8
                  · rcases e12 G with r1_4|b1_4
                    · exact Or.inl (fast9 5939944196385 0 1 4 5 10 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_10 (r10_9 G r9_10) (r9_8 G) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                    · rcases e54 G with r7_10|b7_10
                      · rcases e59 G with r9_11|b9_11
                        · exact Or.inl (fast9 94847776661760 2 3 8 9 11 10 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_9 G) r9_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_4 G r4_6) (r4_2 G r2_4))
                        · exact Or.inr (fast10 159018886849825 0 1 4 5 2 3 7 6 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_7 (b7_6 G) b6_11 (b11_9 G b9_11) (b9_0 G b0_9))
                      · exact Or.inr (fast10 167127818659105 0 1 4 5 2 3 7 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_7 b7_10 (b10_11 G) (b11_6 G b6_11) (b6_0 G b0_6))
                  · exact Or.inr (fast10 726981432865 0 1 6 7 3 2 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_5 (b5_4 G) b4_8 (b8_9 G) (b9_0 G b0_9))
          · rcases e21 G with r2_5|b2_5
            · rcases e28 G with r3_4|b3_4
              · rcases e53 G with r7_9|b7_9
                · exact Or.inl (fast9 9239893582080 2 3 4 6 7 9 8 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 r4_6 (r6_7 G) r7_9 (r9_8 G) r8_10 (r10_5 G r5_10) (r5_2 G r2_5))
                · rcases e19 G with r1_11|b1_11
                  · exact Or.inl (fast9 57196088355105 0 1 11 10 8 3 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_8 G r8_10) (r8_3 G r3_8) r3_4 (r4_5 G) (r5_2 G r2_5) (r2_0 G r0_2))
                  · rcases e41 G with r4_11|b4_11
                    · rcases e17 G with r1_9|b1_9
                      · exact Or.inl (fast9 5720903223585 0 1 9 8 10 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_5 G r5_10) (r5_4 G) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
                      · rcases e16 G with r1_8|b1_8
                        · exact Or.inl (fast9 5785327733025 0 1 8 9 10 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) r9_10 (r10_5 G r5_10) (r5_4 G) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
                        · rcases e26 G with r2_10|b2_10
                          · rcases e25 G with r2_9|b2_9
                            · rcases e55 G with r7_11|b7_11
                              · exact Or.inl (fast9 113903942181120 2 3 4 6 7 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 r4_6 (r6_7 G) r7_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9))
                              · rcases e52 G with r7_8|b7_8
                                · exact Or.inl (fast9 9304318091520 2 3 4 6 7 8 9 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 r4_6 (r6_7 G) r7_8 (r8_9 G) r9_10 (r10_5 G r5_10) (r5_2 G r2_5))
                                · rcases e18 G with r1_10|b1_10
                                  · exact Or.inl (fast9 3878360017185 0 1 10 5 4 3 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_5 G r5_10) (r5_4 G) (r4_3 G r3_4) r3_8 (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
                                  · rcases e23 G with r2_7|b2_7
                                    · exact Or.inl (fast9 5787877843200 2 3 8 9 10 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_9 G) r9_10 (r10_5 G r5_10) (r5_4 G) r4_6 (r6_7 G) (r7_2 G r2_7))
                                    · rcases e11 G with r1_3|b1_3
                                      · exact Or.inl (fast9 7176895871265 0 1 3 4 5 10 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_4 (r4_5 G) r5_10 (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
                                      · exact Or.inr (fast10 149160758105185 0 6 7 2 3 1 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) (b3_1 G b1_3) b1_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
                            · rcases e54 G with r7_10|b7_10
                              · exact Or.inl (fast9 5787058970880 2 3 8 9 10 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_9 G) r9_10 (r10_7 G r7_10) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5))
                              · exact Or.inr (fast10 167415577077025 0 1 8 9 2 3 7 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_7 b7_10 (b10_11 G) (b11_6 G b6_11) (b6_0 G b0_6))
                          · exact Or.inr (fast10 149161043318305 0 1 6 7 3 2 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
                    · rcases e25 G with r2_9|b2_9
                      · rcases e29 G with r3_5|b3_5
                        · rcases e55 G with r7_11|b7_11
                          · exact Or.inl (fast9 113903942181120 2 3 4 6 7 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 r4_6 (r6_7 G) r7_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9))
                          · rcases e52 G with r7_8|b7_8
                            · exact Or.inl (fast9 9304318091520 2 3 4 6 7 8 9 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 r4_6 (r6_7 G) r7_8 (r8_9 G) r9_10 (r10_5 G r5_10) (r5_2 G r2_5))
                            · rcases e18 G with r1_10|b1_10
                              · exact Or.inl (fast9 3878361000225 0 1 10 4 5 3 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_4 G r4_10) (r4_5 G) (r5_3 G r3_5) r3_8 (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
                              · rcases e27 G with r2_11|b2_11
                                · rcases e44 G with r5_8|b5_8
                                  · rcases e17 G with r1_9|b1_9
                                    · exact Or.inl (fast9 148657408465185 0 1 9 8 3 4 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_3 G r3_8) r3_4 r4_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
                                    · rcases e54 G with r7_10|b7_10
                                      · exact Or.inl (fast9 7251321626880 2 3 4 6 7 10 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 r4_6 (r6_7 G) r7_10 (r10_5 G r5_10) r5_8 (r8_9 G) (r9_2 G r2_9))
                                      · rcases e3 G with r0_5|b0_5
                                        · exact Or.inl (fast9 57543981822465 0 2 11 10 9 8 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_3 G r3_8) r3_4 (r4_5 G) (r5_0 G r0_5))
                                        · exact Or.inr (fast10 76594419007585 0 5 4 11 10 1 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) b4_11 (b11_10 G) (b10_1 G b1_10) b1_6 (b6_7 G) b7_8 (b8_9 G) (b9_0 G b0_9))
                                  · exact Or.inr (fast10 74249689956385 0 1 10 11 4 5 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_0 G b0_6))
                                · exact Or.inr (fast10 88688930616865 0 1 5 4 11 2 3 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_2 G b2_11) (b2_3 G) b3_7 b7_8 (b8_9 G) (b9_0 G b0_9))
                        · exact Or.inr (fast10 141464468672545 0 1 6 7 3 5 4 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) b3_5 (b5_4 G) b4_11 (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
                      · exact Or.inr (fast10 88650108143905 0 1 5 4 11 6 7 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_6 G b6_11) (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_9 (b9_0 G b0_9))
              · exact Or.inr (fast10 141465069309985 0 1 5 4 3 7 6 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) b3_7 (b7_6 G) b6_11 (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
            · exact Or.inr (fast10 141465069048865 0 1 5 2 3 7 6 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_2 G b2_5) (b2_3 G) b3_7 (b7_6 G) b6_11 (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
      · rcases e27 G with r2_11|b2_11
        · rcases e28 G with r3_4|b3_4
          · rcases e17 G with r1_9|b1_9
            · exact Or.inl (fast9 148657408465185 0 1 9 8 3 4 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_3 G r3_8) r3_4 r4_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
            · rcases e21 G with r2_5|b2_5
              · rcases e53 G with r7_9|b7_9
                · exact Or.inl (fast9 9239893582080 2 3 4 6 7 9 8 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 r4_6 (r6_7 G) r7_9 (r9_8 G) r8_10 (r10_5 G r5_10) (r5_2 G r2_5))
                · rcases e49 G with r6_9|b6_9
                  · exact Or.inl (fast9 167413621858560 2 3 8 9 6 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_9 G) (r9_6 G r6_9) (r6_4 G r4_6) (r4_5 G) r5_10 (r10_11 G) (r11_2 G r2_11))
                  · rcases e16 G with r1_8|b1_8
                    · exact Or.inl (fast9 148446961289505 0 1 8 3 4 5 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_3 G r3_8) r3_4 (r4_5 G) r5_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
                    · rcases e24 G with r2_8|b2_8
                      · rcases e19 G with r1_11|b1_11
                        · exact Or.inl (fast9 57208970049825 0 1 11 10 5 4 3 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) (r4_3 G r3_4) r3_8 (r8_2 G r2_8) (r2_0 G r0_2))
                        · rcases e52 G with r7_8|b7_8
                          · exact Or.inl (fast9 167139817693440 2 3 8 7 6 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_7 G r7_8) (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_10 (r10_11 G) (r11_2 G r2_11))
                          · rcases e26 G with r2_10|b2_10
                            · rcases e55 G with r7_11|b7_11
                              · exact Or.inl (fast9 162742876381440 2 3 8 10 5 4 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 r8_10 (r10_5 G r5_10) (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_2 G r2_11))
                              · rcases e38 G with r4_8|b4_8
                                · rcases e10 G with r1_2|b1_2
                                  · rcases e2 G with r0_4|b0_4
                                    · rcases e59 G with r9_11|b9_11
                                      · exact Or.inl (fast9 132375187637025 0 1 2 3 8 9 11 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_8 (r8_9 G) r9_11 (r11_10 G) (r10_4 G r4_10) (r4_0 G r0_4))
                                      · rcases e29 G with r3_5|b3_5
                                        · exact Or.inl (fast9 75892081128225 0 1 2 11 10 8 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_11 (r11_10 G) (r10_8 G r8_10) (r8_3 G r3_8) r3_5 (r5_4 G) (r4_0 G r0_4))
                                        · rcases e39 G with r4_9|b4_9
                                          · rcases e23 G with r2_7|b2_7
                                            · rcases e9 G with r0_11|b0_11
                                              · exact Or.inl (fast9 167568149398305 0 1 2 3 4 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_4 r4_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                                              · rcases e34 G with r3_10|b3_10
                                                · exact Or.inl (fast9 76446123516705 0 1 2 11 10 3 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_11 (r11_10 G) (r10_3 G r3_10) r3_8 (r8_9 G) (r9_4 G r4_9) (r4_0 G r0_4))
                                                · exact Or.inr (fast10 111778791964705 0 1 5 3 10 11 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_3 G b3_5) b3_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) b7_8 (b8_9 G) (b9_0 G b0_9))
                                            · exact Or.inr (fast10 151322018989345 0 1 5 3 2 7 6 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_3 G b3_5) (b3_2 G) b2_7 (b7_6 G) b6_11 (b11_10 G) (b10_9 G b9_10) (b9_0 G b0_9))
                                          · rcases e9 G with r0_11|b0_11
                                            · exact Or.inl (fast9 167147250008865 0 1 2 3 8 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_8 (r8_4 G r4_8) (r4_5 G) r5_10 (r10_11 G) (r11_0 G r0_11))
                                            · exact Or.inr (fast10 186368351752225 0 1 6 7 3 5 4 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) b3_5 (b5_4 G) b4_9 b9_10 (b10_11 G) (b11_0 G b0_11))
                                    · exact Or.inr (fast10 148870700073025 0 4 5 1 8 9 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) (b5_1 G b1_5) b1_8 (b8_9 G) b9_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
                                  · rcases e39 G with r4_9|b4_9
                                    · rcases e6 G with r0_8|b0_8
                                      · rcases e11 G with r1_3|b1_3
                                        · exact Or.inl (fast9 7185486001185 0 1 3 2 5 10 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_5 r5_10 (r10_4 G r4_10) r4_9 (r9_8 G) (r8_0 G r0_8))
                                        · rcases e29 G with r3_5|b3_5
                                          · rcases e18 G with r1_10|b1_10
                                            · exact Or.inl (fast9 3886952174625 0 1 10 2 3 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_2 G r2_10) (r2_3 G) r3_5 (r5_4 G) r4_9 (r9_8 G) (r8_0 G r0_8))
                                            · rcases e8 G with r0_10|b0_10
                                              · exact Or.inl (fast9 150847846901505 0 8 9 4 5 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_11 (r11_10 G) (r10_0 G r0_10))
                                              · exact Or.inr (fast10 169833073230625 0 1 2 3 7 8 9 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 b7_8 (b8_9 G) (b9_6 G b6_9) b6_11 (b11_10 G) (b10_0 G b0_10))
                                          · rcases e41 G with r4_11|b4_11
                                            · rcases e12 G with r1_4|b1_4
                                              · exact Or.inl (fast9 111089333536545 0 1 4 5 10 11 2 3 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) r3_8 (r8_0 G r0_8))
                                              · exact Or.inr (fast10 151322020237345 0 1 4 5 3 7 6 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) b3_7 (b7_6 G) b6_11 (b11_10 G) (b10_9 G b9_10) (b9_0 G b0_9))
                                            · exact Or.inr (fast10 123835052868385 0 1 2 3 5 4 11 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 (b5_4 G) b4_11 (b11_6 G b6_11) (b6_7 G) b7_9 (b9_0 G b0_9))
                                      · exact Or.inr (fast10 132604263154465 0 1 2 3 7 6 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 (b7_6 G) b6_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_0 G b0_8))
                                    · exact Or.inr (fast10 113800622191120 1 2 3 7 6 11 10 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_7 (b7_6 G) b6_11 (b11_10 G) (b10_9 G b9_10) (b9_4 G b4_9) (b4_5 G) (b5_1 G b1_5))
                                · exact Or.inr (fast10 151343494070305 0 1 5 4 8 7 6 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_7 G b7_8) (b7_6 G) b6_11 (b11_10 G) (b10_9 G b9_10) (b9_0 G b0_9))
                            · exact Or.inr (fast10 76594349635105 0 1 6 11 10 2 3 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_7 b7_8 (b8_9 G) (b9_0 G b0_9))
                      · exact Or.inr (fast10 76311418673185 0 1 6 11 10 9 8 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_7 (b7_0 G b0_7))
              · exact Or.inr (fast10 151322018993185 0 1 5 2 3 7 6 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_2 G b2_5) (b2_3 G) b3_7 (b7_6 G) b6_11 (b11_10 G) (b10_9 G b9_10) (b9_0 G b0_9))
          · exact Or.inr (fast10 151322019254305 0 1 5 4 3 7 6 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) b3_7 (b7_6 G) b6_11 (b11_10 G) (b10_9 G b9_10) (b9_0 G b0_9))
        · rcases e38 G with r4_8|b4_8
          · rcases e29 G with r3_5|b3_5
            · rcases e39 G with r4_9|b4_9
              · rcases e19 G with r1_11|b1_11
                · exact Or.inl (fast9 57616986638625 0 1 11 10 4 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_4 G r4_10) r4_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                · rcases e48 G with r6_8|b6_8
                  · rcases e55 G with r7_11|b7_11
                    · exact Or.inl (fast9 92395068268800 2 3 5 10 11 7 6 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 r5_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) r6_8 (r8_4 G r4_8) (r4_2 G r2_4))
                    · rcases e6 G with r0_8|b0_8
                      · rcases e9 G with r0_11|b0_11
                        · exact Or.inl (fast9 167155937391105 0 2 3 5 4 6 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_5 (r5_4 G) r4_6 r6_8 r8_10 (r10_11 G) (r11_0 G r0_11))
                        · rcases e18 G with r1_10|b1_10
                          · exact Or.inl (fast9 3886950077985 0 1 10 5 3 2 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_5 G r5_10) (r5_3 G r3_5) (r3_2 G) r2_4 r4_9 (r9_8 G) (r8_0 G r0_8))
                          · rcases e37 G with r4_7|b4_7
                            · rcases e17 G with r1_9|b1_9
                              · exact Or.inl (fast9 6833298508065 0 1 9 4 5 10 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_4 G r4_9) (r4_5 G) r5_10 (r10_8 G r8_10) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                              · rcases e24 G with r2_8|b2_8
                                · rcases e35 G with r3_11|b3_11
                                  · exact Or.inl (fast9 75906970694145 0 2 3 11 10 4 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_10 G) (r10_4 G r4_10) r4_7 (r7_6 G) r6_8 (r8_0 G r0_8))
                                  · rcases e42 G with r5_6|b5_6
                                    · exact Or.inl (fast9 590109684225 0 2 3 5 6 7 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_5 r5_6 (r6_7 G) (r7_4 G r4_7) r4_9 (r9_8 G) (r8_0 G r0_8))
                                    · exact Or.inr (fast10 151321700230945 0 1 5 6 7 3 2 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_11 (b11_10 G) (b10_9 G b9_10) (b9_0 G b0_9))
                                · exact Or.inr (fast10 186398409774625 0 1 6 7 3 2 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_8 (b8_9 G) b9_10 (b10_11 G) (b11_0 G b0_11))
                            · exact Or.inr (fast10 151321633384225 0 1 5 4 7 3 2 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_7 (b7_3 G b3_7) (b3_2 G) b2_11 (b11_10 G) (b10_9 G b9_10) (b9_0 G b0_9))
                      · exact Or.inr (fast10 132603944392225 0 1 6 7 3 2 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_0 G b0_8))
                  · exact Or.inr (fast10 130105884055585 0 1 6 8 9 10 11 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_8 (b8_9 G) b9_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_7 (b7_0 G b0_7))
              · exact Or.inr (fast10 130088657262625 0 1 5 4 9 10 11 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 b9_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_7 (b7_0 G b0_7))
            · rcases e52 G with r7_8|b7_8
              · rcases e12 G with r1_4|b1_4
                · rcases e42 G with r5_6|b5_6
                  · exact Or.inl (fast9 31763695905 0 1 4 5 6 7 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_6 (r6_7 G) r7_8 (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                  · exact Or.inr (fast10 151321700230945 0 1 5 6 7 3 2 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_11 (b11_10 G) (b10_9 G b9_10) (b9_0 G b0_9))
                · exact Or.inr (fast10 151322020237345 0 1 4 5 3 7 6 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) b3_7 (b7_6 G) b6_11 (b11_10 G) (b10_9 G b9_10) (b9_0 G b0_9))
              · exact Or.inr (fast10 106281233827105 0 1 5 3 2 11 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_3 G b3_5) (b3_2 G) b2_11 (b11_6 G b6_11) (b6_7 G) b7_8 (b8_9 G) (b9_0 G b0_9))
          · exact Or.inr (fast10 148870700204065 0 1 5 4 8 9 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_9 G) b9_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))

theorem b910_122 (r0_2 : G.red 0 2) (r4_6 : G.red 4 6) (b1_5 : G.blue 1 5) (b3_7 : G.blue 3 7) (r8_10 : G.red 8 10) (b0_9 : G.blue 0 9) (r2_4 : G.red 2 4) (b6_11 : G.blue 6 11) (r3_8 : G.red 3 8) (r4_10 : G.red 4 10) (b1_7 : G.blue 1 7) (b5_10 : G.blue 5 10) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e25 G with r2_9|b2_9
  · rcases e19 G with r1_11|b1_11
    · rcases e38 G with r4_8|b4_8
      · rcases e55 G with r7_11|b7_11
        · exact Or.inl (fast9 52807780960545 0 1 11 7 6 4 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) r4_8 (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
        · rcases e48 G with r6_8|b6_8
          · exact Or.inl (fast9 57204770441505 0 1 11 10 4 6 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_4 G r4_10) r4_6 r6_8 (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
          · rcases e28 G with r3_4|b3_4
            · exact Or.inl (fast9 57754425583905 0 1 11 10 4 3 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_4 G r4_10) (r4_3 G r3_4) r3_8 (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
            · rcases e23 G with r2_7|b2_7
              · exact Or.inl (fast9 57198344800545 0 1 11 10 8 4 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_8 G r8_10) (r8_4 G r4_8) r4_6 (r6_7 G) (r7_2 G r2_7) (r2_0 G r0_2))
              · exact Or.inr (fast10 727866168865 0 1 5 4 3 2 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_7 (b7_6 G) b6_8 (b8_9 G) (b9_0 G b0_9))
      · exact Or.inr (fast10 95284729741345 0 1 7 6 11 10 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_8 (b8_9 G) (b9_0 G b0_9))
    · rcases e21 G with r2_5|b2_5
      · rcases e55 G with r7_11|b7_11
        · exact Or.inl (fast9 92373599658240 2 3 8 10 11 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 r8_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5))
        · rcases e48 G with r6_8|b6_8
          · rcases e5 G with r0_7|b0_7
            · rcases e9 G with r0_11|b0_11
              · exact Or.inl (fast9 167156419683585 0 7 6 4 2 3 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_6 G) (r6_4 G r4_6) (r4_2 G r2_4) (r2_3 G) r3_8 r8_10 (r10_11 G) (r11_0 G r0_11))
              · rcases e18 G with r1_10|b1_10
                · exact Or.inl (fast9 3331150079265 0 1 10 4 2 3 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_4 G r4_10) (r4_2 G r2_4) (r2_3 G) r3_8 (r8_6 G r6_8) (r6_7 G) (r7_0 G r0_7))
                · rcases e28 G with r3_4|b3_4
                  · rcases e8 G with r0_10|b0_10
                    · exact Or.inl (fast9 10411588212225 0 7 6 4 3 2 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_6 G) (r6_4 G r4_6) (r4_3 G r3_4) (r3_2 G) r2_9 (r9_8 G) r8_10 (r10_0 G r0_10))
                    · rcases e10 G with r1_2|b1_2
                      · exact Or.inl (fast9 6629685019425 0 1 2 3 4 10 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_4 r4_10 (r10_8 G r8_10) (r8_6 G r6_8) (r6_7 G) (r7_0 G r0_7))
                      · rcases e41 G with r4_11|b4_11
                        · exact Or.inl (fast9 94590615171585 0 2 3 4 11 10 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_4 r4_11 (r11_10 G) (r10_8 G r8_10) (r8_6 G r6_8) (r6_7 G) (r7_0 G r0_7))
                        · exact Or.inr (fast10 134141871407905 0 1 2 3 7 6 11 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 (b7_6 G) b6_11 (b11_4 G b4_11) (b4_5 G) b5_10 (b10_0 G b0_10))
                  · rcases e49 G with r6_9|b6_9
                    · exact Or.inl (fast9 6006917825025 0 2 5 4 10 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_5 (r5_4 G) r4_10 (r10_8 G r8_10) (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_0 G r0_7))
                    · exact Or.inr (fast10 57864103555105 0 1 11 10 5 4 3 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_3 G b3_4) b3_7 (b7_6 G) b6_9 (b9_0 G b0_9))
            · rcases e33 G with r3_9|b3_9
              · rcases e14 G with r1_6|b1_6
                · exact Or.inl (fast9 6004414908705 0 1 6 4 10 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) r4_10 (r10_8 G r8_10) (r8_9 G) (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
                · rcases e54 G with r7_10|b7_10
                  · exact Or.inl (fast9 7921624162560 2 3 9 8 6 7 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) r7_10 (r10_4 G r4_10) (r4_5 G) (r5_2 G r2_5))
                  · rcases e24 G with r2_8|b2_8
                    · rcases e9 G with r0_11|b0_11
                      · exact Or.inl (fast9 167422221300225 0 2 3 9 8 6 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_9 (r9_8 G) (r8_6 G r6_8) (r6_4 G r4_6) r4_10 (r10_11 G) (r11_0 G r0_11))
                      · rcases e38 G with r4_8|b4_8
                        · rcases e57 G with r8_11|b8_11
                          · rcases e53 G with r7_9|b7_9
                            · exact Or.inl (fast9 76499927834880 2 3 8 11 10 4 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 r8_11 (r11_10 G) (r10_4 G r4_10) r4_6 (r6_7 G) r7_9 (r9_2 G r2_9))
                            · rcases e18 G with r1_10|b1_10
                              · exact Or.inl (fast9 3805425207585 0 1 10 4 6 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_4 G r4_10) r4_6 r6_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
                              · rcases e11 G with r1_3|b1_3
                                · exact Or.inl (fast9 94575188719905 0 1 3 8 11 10 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_8 r8_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) (r5_2 G r2_5) (r2_0 G r0_2))
                                · rcases e52 G with r7_8|b7_8
                                  · rcases e27 G with r2_11|b2_11
                                    · exact Or.inl (fast9 167350549029120 2 3 9 8 7 6 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_4 G r4_6) r4_10 (r10_11 G) (r11_2 G r2_11))
                                    · rcases e49 G with r6_9|b6_9
                                      · exact Or.inl (fast9 7929928884480 2 3 9 6 7 8 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_6 G r6_9) (r6_7 G) r7_8 r8_10 (r10_4 G r4_10) (r4_5 G) (r5_2 G r2_5))
                                      · exact Or.inr (fast10 93048473155105 0 1 5 10 11 2 3 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_7 (b7_6 G) b6_9 (b9_0 G b0_9))
                                  · rcases e12 G with r1_4|b1_4
                                    · exact Or.inl (fast9 92865783105825 0 1 4 10 11 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
                                    · exact Or.inr (fast10 111778793193505 0 1 4 5 10 11 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) b7_8 (b8_9 G) (b9_0 G b0_9))
                          · rcases e12 G with r1_4|b1_4
                            · rcases e29 G with r3_5|b3_5
                              · rcases e47 G with r5_11|b5_11
                                · exact Or.inl (fast9 94588069185825 0 1 4 5 11 10 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_11 (r11_10 G) (r10_8 G r8_10) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                                · rcases e26 G with r2_10|b2_10
                                  · exact Or.inl (fast9 9238479067425 0 1 4 5 3 9 8 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) r3_9 (r9_8 G) r8_10 (r10_2 G r2_10) (r2_0 G r0_2))
                                  · exact Or.inr (fast10 149161043318305 0 1 6 7 3 2 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
                              · exact Or.inr (fast10 149161049608225 0 1 6 7 3 5 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) b3_5 b5_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
                            · exact Or.inr (fast10 146962628411425 0 1 4 5 10 7 6 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_10 (b10_7 G b7_10) (b7_6 G) b6_11 (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
                        · exact Or.inr (fast10 95284981399585 0 1 6 7 11 10 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_8 (b8_9 G) (b9_0 G b0_9))
                    · exact Or.inr (fast10 93086439995425 0 1 5 10 11 7 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_10 (b10_11 G) (b11_7 G b7_11) (b7_3 G b3_7) (b3_2 G) b2_8 (b8_9 G) (b9_0 G b0_9))
              · rcases e12 G with r1_4|b1_4
                · rcases e23 G with r2_7|b2_7
                  · rcases e9 G with r0_11|b0_11
                    · exact Or.inl (fast9 167157275231265 0 1 4 2 7 6 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) r2_7 (r7_6 G) r6_8 r8_10 (r10_11 G) (r11_0 G r0_11))
                    · rcases e39 G with r4_9|b4_9
                      · rcases e47 G with r5_11|b5_11
                        · exact Or.inl (fast9 94588069185825 0 1 4 5 11 10 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_11 (r11_10 G) (r10_8 G r8_10) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                        · rcases e35 G with r3_11|b3_11
                          · exact Or.inl (fast9 129763914254625 0 1 4 6 8 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 r6_8 r8_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                          · rcases e38 G with r4_8|b4_8
                            · rcases e44 G with r5_8|b5_8
                              · rcases e59 G with r9_11|b9_11
                                · exact Or.inl (fast9 130313607121185 0 1 4 5 8 10 11 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_8 r8_10 (r10_11 G) (r11_9 G r9_11) (r9_2 G r2_9) (r2_0 G r0_2))
                                · rcases e4 G with r0_6|b0_6
                                  · exact Or.inl (fast9 23777732385 0 1 4 5 8 3 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_8 (r8_3 G r3_8) (r3_2 G) r2_7 (r7_6 G) (r6_0 G r0_6))
                                  · rcases e37 G with r4_7|b4_7
                                    · rcases e14 G with r1_6|b1_6
                                      · exact Or.inl (fast9 31195498785 0 1 6 7 4 5 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_4 G r4_7) (r4_5 G) r5_8 (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                                      · rcases e18 G with r1_10|b1_10
                                        · exact Or.inl (fast9 3326575118625 0 1 10 4 5 8 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_4 G r4_10) (r4_5 G) r5_8 (r8_6 G r6_8) (r6_7 G) (r7_2 G r2_7) (r2_0 G r0_2))
                                        · rcases e24 G with r2_8|b2_8
                                          · rcases e6 G with r0_8|b0_8
                                            · rcases e17 G with r1_9|b1_9
                                              · exact Or.inl (fast9 246832038945 0 1 9 2 5 4 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) r2_5 (r5_4 G) r4_7 (r7_6 G) r6_8 (r8_0 G r0_8))
                                              · rcases e57 G with r8_11|b8_11
                                                · exact Or.inl (fast9 92387011660065 0 1 4 10 11 8 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_10 (r10_11 G) (r11_8 G r8_11) (r8_6 G r6_8) (r6_7 G) (r7_2 G r2_7) (r2_0 G r0_2))
                                                · exact Or.inr (fast10 92868369743905 0 1 5 10 11 8 9 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_3 G b3_9) b3_7 (b7_6 G) (b6_0 G b0_6))
                                            · exact Or.inr (fast10 93022384586785 0 1 5 10 11 6 7 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_3 G b3_7) b3_9 (b9_8 G) (b8_0 G b0_8))
                                          · exact Or.inr (fast10 93086439995425 0 1 5 10 11 7 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_10 (b10_11 G) (b11_7 G b7_11) (b7_3 G b3_7) (b3_2 G) b2_8 (b8_9 G) (b9_0 G b0_9))
                                    · rcases e27 G with r2_11|b2_11
                                      · rcases e6 G with r0_8|b0_8
                                        · exact Or.inl (fast9 131981459523105 0 1 4 6 7 2 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) (r7_2 G r2_7) r2_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                                        · exact Or.inr (fast10 123808173555745 0 1 5 4 7 6 11 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_7 (b7_6 G) b6_11 (b11_3 G b3_11) b3_9 (b9_8 G) (b8_0 G b0_8))
                                      · exact Or.inr (fast10 123833943365665 0 1 5 4 7 6 11 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_7 (b7_6 G) b6_11 (b11_2 G b2_11) (b2_3 G) b3_9 (b9_0 G b0_9))
                              · rcases e30 G with r3_6|b3_6
                                · exact Or.inl (fast9 298617891105 0 1 4 9 8 3 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_9 (r9_8 G) (r8_3 G r3_8) r3_6 (r6_7 G) (r7_2 G r2_7) (r2_0 G r0_2))
                                · exact Or.inr (fast10 186260727549985 0 1 7 6 3 9 8 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_3 G b3_6) b3_9 (b9_8 G) (b8_5 G b5_8) b5_10 (b10_11 G) (b11_0 G b0_11))
                            · exact Or.inr (fast10 176357954056225 0 1 5 4 8 9 3 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_9 G) (b9_3 G b3_9) b3_7 (b7_6 G) b6_11 (b11_0 G b0_11))
                      · rcases e6 G with r0_8|b0_8
                        · rcases e27 G with r2_11|b2_11
                          · exact Or.inl (fast9 131981459523105 0 1 4 6 7 2 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) (r7_2 G r2_7) r2_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                          · exact Or.inr (fast10 141083924522785 0 1 5 4 9 3 2 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_3 G b3_9) (b3_2 G) b2_11 (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
                        · exact Or.inr (fast10 93022384586785 0 1 5 10 11 6 7 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_3 G b3_7) b3_9 (b9_8 G) (b8_0 G b0_8))
                  · exact Or.inr (fast10 93048154396705 0 1 5 10 11 6 7 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_9 (b9_0 G b0_9))
                · exact Or.inr (fast10 111740138524705 0 1 4 5 10 11 6 7 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_3 G b3_7) b3_9 (b9_0 G b0_9))
          · rcases e29 G with r3_5|b3_5
            · rcases e37 G with r4_7|b4_7
              · rcases e14 G with r1_6|b1_6
                · exact Or.inl (fast9 579876448545 0 1 6 4 5 3 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) (r5_3 G r3_5) r3_8 (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
                · rcases e27 G with r2_11|b2_11
                  · rcases e2 G with r0_4|b0_4
                    · rcases e17 G with r1_9|b1_9
                      · exact Or.inl (fast9 132164734244385 0 1 9 8 3 2 11 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) r2_11 (r11_10 G) (r10_4 G r4_10) (r4_0 G r0_4))
                      · rcases e53 G with r7_9|b7_9
                        · exact Or.inl (fast9 57610410197505 0 2 11 10 8 9 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
                        · rcases e49 G with r6_9|b6_9
                          · exact Or.inl (fast9 57610661855745 0 2 11 10 8 9 6 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_4 G r4_7) (r4_0 G r0_4))
                          · rcases e35 G with r3_11|b3_11
                            · exact Or.inl (fast9 111274021712385 0 2 9 8 10 11 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_9 (r9_8 G) r8_10 (r10_11 G) (r11_3 G r3_11) r3_5 (r5_4 G) (r4_0 G r0_4))
                            · exact Or.inr (fast10 93086842642465 0 1 5 10 11 3 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_10 (b10_11 G) (b11_3 G b3_11) b3_7 (b7_6 G) b6_8 (b8_9 G) (b9_0 G b0_9))
                    · exact Or.inr (fast10 93086842749025 0 4 5 10 11 1 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) b5_10 (b10_11 G) (b11_1 G b1_11) b1_7 (b7_6 G) b6_8 (b8_9 G) (b9_0 G b0_9))
                  · rcases e17 G with r1_9|b1_9
                    · exact Or.inl (fast9 5720904206625 0 1 9 8 10 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_4 G r4_10) (r4_5 G) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
                    · exact Or.inr (fast10 74395143922960 1 5 10 11 2 3 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 b5_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_7 (b7_6 G) b6_8 (b8_9 G) (b9_1 G b1_9))
              · exact Or.inr (fast10 130469166579745 0 1 7 4 5 10 11 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_4 G b4_7) (b4_5 G) b5_10 (b10_11 G) (b11_6 G b6_11) b6_8 (b8_9 G) (b9_0 G b0_9))
            · exact Or.inr (fast10 57902472650785 0 1 11 10 5 3 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_5 G b5_10) (b5_3 G b3_5) b3_7 (b7_6 G) b6_8 (b8_9 G) (b9_0 G b0_9))
      · rcases e52 G with r7_8|b7_8
        · rcases e57 G with r8_11|b8_11
          · rcases e14 G with r1_6|b1_6
            · exact Or.inl (fast9 111080789805345 0 1 6 4 10 11 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) r4_10 (r10_11 G) (r11_8 G r8_11) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
            · rcases e59 G with r9_11|b9_11
              · exact Or.inl (fast9 149066587971840 2 3 8 7 6 4 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_7 G r7_8) (r7_6 G) (r6_4 G r4_6) r4_10 (r10_11 G) (r11_9 G r9_11) (r9_2 G r2_9))
              · exact Or.inr (fast10 167814093624865 0 1 6 7 3 2 5 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_5 b5_10 (b10_11 G) (b11_9 G b9_11) (b9_0 G b0_9))
          · exact Or.inr (fast10 141465069048865 0 1 5 2 3 7 6 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_2 G b2_5) (b2_3 G) b3_7 (b7_6 G) b6_11 (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
        · exact Or.inr (fast10 57902606874145 0 1 11 10 5 2 3 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_5 G b5_10) (b5_2 G b2_5) (b2_3 G) b3_7 b7_8 (b8_9 G) (b9_0 G b0_9))
  · exact Or.inr (fast10 93048154392865 0 1 5 10 11 6 7 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_9 (b9_0 G b0_9))

theorem b910_123 (r0_2 : G.red 0 2) (r4_6 : G.red 4 6) (b1_5 : G.blue 1 5) (b3_7 : G.blue 3 7) (r8_10 : G.red 8 10) (b0_9 : G.blue 0 9) (r2_4 : G.red 2 4) (b6_11 : G.blue 6 11) (r3_8 : G.red 3 8) (b4_10 : G.blue 4 10) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e52 G with r7_8|b7_8
  · rcases e33 G with r3_9|b3_9
    · rcases e19 G with r1_11|b1_11
      · exact Or.inl (fast9 57197808060705 0 1 11 10 8 7 6 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_8 G r8_10) (r8_7 G r7_8) (r7_6 G) (r6_4 G r4_6) (r4_2 G r2_4) (r2_0 G r0_2))
      · rcases e21 G with r2_5|b2_5
        · rcases e55 G with r7_11|b7_11
          · exact Or.inl (fast9 92373599658240 2 3 8 10 11 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 r8_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5))
          · rcases e48 G with r6_8|b6_8
            · rcases e11 G with r1_3|b1_3
              · exact Or.inl (fast9 18631571745 0 1 3 8 7 6 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_8 (r8_7 G r7_8) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5) (r2_0 G r0_2))
              · rcases e45 G with r5_9|b5_9
                · rcases e15 G with r1_7|b1_7
                  · exact Or.inl (fast9 481915406625 0 1 7 6 4 5 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_9 (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
                  · rcases e14 G with r1_6|b1_6
                    · exact Or.inl (fast9 442437503265 0 1 6 4 5 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) r5_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                    · rcases e27 G with r2_11|b2_11
                      · exact Or.inl (fast9 167362095816960 2 3 9 5 4 6 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_5 G r5_9) (r5_4 G) r4_6 r6_8 r8_10 (r10_11 G) (r11_2 G r2_11))
                      · rcases e3 G with r0_5|b0_5
                        · exact Or.inl (fast9 298090770945 0 2 3 9 8 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                        · exact Or.inr (fast10 131942530504225 0 1 6 7 3 2 11 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) (b5_0 G b0_5))
                · exact Or.inr (fast10 113938060029985 0 1 3 7 6 11 10 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_7 (b7_6 G) b6_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_9 (b9_0 G b0_9))
            · exact Or.inr (fast10 111778540552225 0 1 5 4 10 11 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) b6_8 (b8_9 G) (b9_0 G b0_9))
        · rcases e53 G with r7_9|b7_9
          · rcases e44 G with r5_8|b5_8
            · rcases e14 G with r1_6|b1_6
              · exact Or.inl (fast9 506862012705 0 1 6 4 5 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) r5_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
              · rcases e58 G with r9_10|b9_10
                · rcases e57 G with r8_11|b8_11
                  · exact Or.inl (fast9 76293517943040 2 3 8 11 10 9 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 r8_11 (r11_10 G) (r10_9 G r9_10) (r9_7 G r7_9) (r7_6 G) (r6_4 G r4_6) (r4_2 G r2_4))
                  · exact Or.inr (fast10 141465069048865 0 1 5 2 3 7 6 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_2 G b2_5) (b2_3 G) b3_7 (b7_6 G) b6_11 (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
                · exact Or.inr (fast10 151322018993185 0 1 5 2 3 7 6 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_2 G b2_5) (b2_3 G) b3_7 (b7_6 G) b6_11 (b11_10 G) (b10_9 G b9_10) (b9_0 G b0_9))
            · exact Or.inr (fast10 53503825307425 0 1 11 6 7 3 2 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_6 G b6_11) (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_5 b5_8 (b8_9 G) (b9_0 G b0_9))
          · exact Or.inr (fast10 57864221984545 0 1 11 10 4 5 2 3 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_7 b7_9 (b9_0 G b0_9))
    · exact Or.inr (fast10 111740137541665 0 1 5 4 10 11 6 7 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_3 G b3_7) b3_9 (b9_0 G b0_9))
  · exact Or.inr (fast10 111778792210465 0 1 5 4 10 11 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) b7_8 (b8_9 G) (b9_0 G b0_9))
end WildCycles.Offset
