import OffsetRules
set_option autoImplicit false
set_option maxHeartbeats 80000000
set_option maxRecDepth 8192
namespace WildCycles.Offset
variable (G : Game 12)

theorem b910_747 (b0_2 : G.blue 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (b1_5 : G.blue 1 5) (r3_7 : G.red 3 7) (b3_9 : G.blue 3 9) (r7_8 : G.red 7 8) (r6_11 : G.red 6 11) (b9_11 : G.blue 9 11) (r5_10 : G.red 5 10) (r4_8 : G.red 4 8) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e55 G with r7_11|b7_11
  · rcases e50 G with r6_10|b6_10
    · rcases e25 G with r2_9|b2_9
      · exact Or.inl (fast9 6151272341760 2 3 7 6 10 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) r6_10 (r10_5 G r5_10) (r5_4 G) r4_8 (r8_9 G) (r9_2 G r2_9))
      · rcases e10 G with r1_2|b1_2
        · rcases e2 G with r0_4|b0_4
          · exact Or.inl (fast9 7698033230625 0 1 2 3 7 6 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_7 (r7_6 G) r6_10 (r10_5 G r5_10) (r5_4 G) (r4_0 G r0_4))
          · rcases e7 G with r0_9|b0_9
            · exact Or.inl (fast9 8350859281185 0 1 2 3 7 6 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_7 (r7_6 G) r6_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
            · rcases e3 G with r0_5|b0_5
              · exact Or.inl (fast9 131942847628065 0 1 2 3 7 6 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_7 (r7_6 G) r6_11 (r11_10 G) (r10_5 G r5_10) (r5_0 G r0_5))
              · rcases e16 G with r1_8|b1_8
                · exact Or.inl (fast9 6636889977360 1 2 3 7 6 10 5 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_7 (r7_6 G) r6_10 (r10_5 G r5_10) (r5_4 G) r4_8 (r8_1 G r1_8))
                · rcases e54 G with r7_10|b7_10
                  · rcases e23 G with r2_7|b2_7
                    · rcases e17 G with r1_9|b1_9
                      · exact Or.inl (fast9 113903690330640 1 2 3 7 6 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_7 (r7_6 G) r6_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_1 G r1_9))
                      · rcases e30 G with r3_6|b3_6
                        · exact Or.inl (fast9 75903135064320 2 3 6 11 10 5 4 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 r6_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) r4_8 (r8_7 G r7_8) (r7_2 G r2_7))
                        · rcases e8 G with r0_10|b0_10
                          · exact Or.inl (fast9 9922725495585 0 1 2 3 7 8 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_7 r7_8 (r8_4 G r4_8) (r4_5 G) r5_10 (r10_0 G r0_10))
                          · exact Or.inr (fast10 169874633811745 0 1 5 4 6 3 2 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_3 G b3_6) (b3_2 G) b2_9 b9_11 (b11_10 G) (b10_0 G b0_10))
                    · exact Or.inr (fast10 289787172385 0 1 8 9 3 2 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                  · exact Or.inr (fast10 149054242949665 0 1 5 4 6 7 10 11 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_9 G b9_11) (b9_2 G b2_9) (b2_0 G b0_2))
        · rcases e54 G with r7_10|b7_10
          · rcases e21 G with r2_5|b2_5
            · exact Or.inl (fast9 94588947144960 2 3 7 6 11 10 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) r6_11 (r11_10 G) (r10_8 G r8_10) (r8_4 G r4_8) (r4_5 G) (r5_2 G r2_5))
            · rcases e5 G with r0_7|b0_7
              · rcases e17 G with r1_9|b1_9
                · exact Or.inl (fast9 7922476449825 0 1 9 8 4 5 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) r5_10 (r10_6 G r6_10) (r6_7 G) (r7_0 G r0_7))
                · rcases e7 G with r0_9|b0_9
                  · exact Or.inl (fast9 76519731298305 0 7 6 11 10 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_6 G) r6_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) r4_8 (r8_9 G) (r9_0 G r0_9))
                  · rcases e48 G with r6_8|b6_8
                    · rcases e20 G with r2_4|b2_4
                      · exact Or.inl (fast9 113267775709440 2 3 7 8 6 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 r7_8 (r8_6 G r6_8) r6_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) (r4_2 G r2_4))
                      · rcases e15 G with r1_7|b1_7
                        · rcases e3 G with r0_5|b0_5
                          · exact Or.inl (fast9 94588947136545 0 1 7 6 11 10 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_11 (r11_10 G) (r10_8 G r8_10) (r8_4 G r4_8) (r4_5 G) (r5_0 G r0_5))
                          · rcases e53 G with r7_9|b7_9
                            · rcases e2 G with r0_4|b0_4
                              · exact Or.inl (fast9 113267775701025 0 1 7 8 6 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_8 (r8_6 G r6_8) r6_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) (r4_0 G r0_4))
                              · rcases e12 G with r1_4|b1_4
                                · exact Or.inl (fast9 6079899697185 0 1 4 5 10 6 8 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_10 (r10_6 G r6_10) r6_8 (r8_9 G) (r9_7 G r7_9) (r7_0 G r0_7))
                                · rcases e34 G with r3_10|b3_10
                                  · rcases e22 G with r2_6|b2_6
                                    · exact Or.inl (fast9 148452212547840 2 3 7 8 4 5 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 r7_8 (r8_4 G r4_8) (r4_5 G) r5_10 (r10_11 G) (r11_6 G r6_11) (r6_2 G r2_6))
                                    · rcases e8 G with r0_10|b0_10
                                      · rcases e11 G with r1_3|b1_3
                                        · exact Or.inl (fast9 9922540941345 0 1 3 7 6 8 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_7 (r7_6 G) r6_8 (r8_4 G r4_8) (r4_5 G) r5_10 (r10_0 G r0_10))
                                        · rcases e43 G with r5_7|b5_7
                                          · exact Or.inl (fast9 150659790077985 0 1 7 5 4 8 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) (r5_4 G) r4_8 (r8_6 G r6_8) r6_11 (r11_10 G) (r10_0 G r0_10))
                                          · rcases e16 G with r1_8|b1_8
                                            · exact Or.inl (fast9 129757812621345 0 1 8 4 5 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_4 G r4_8) (r4_5 G) r5_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_0 G r0_7))
                                            · exact Or.inr (fast10 290323912225 0 1 8 9 3 2 4 6 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_4 b4_6 (b6_7 G) (b7_5 G b5_7) (b5_0 G b0_5))
                                      · exact Or.inr (fast10 169874633815585 0 1 5 4 6 2 3 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_2 G b2_6) (b2_3 G) b3_9 b9_11 (b11_10 G) (b10_0 G b0_10))
                                  · rcases e6 G with r0_8|b0_8
                                    · exact Or.inl (fast9 94597534973985 0 1 7 6 11 10 5 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) r4_8 (r8_0 G r0_8))
                                    · exact Or.inr (fast10 149095499130145 0 1 4 5 2 3 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_0 G b0_8))
                            · rcases e26 G with r2_10|b2_10
                              · rcases e35 G with r3_11|b3_11
                                · exact Or.inl (fast9 62699350728960 2 3 11 6 7 8 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_6 G r6_11) (r6_7 G) r7_8 (r8_4 G r4_8) (r4_5 G) r5_10 (r10_2 G r2_10))
                                · exact Or.inr (fast10 88375271441185 0 1 2 3 11 9 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_11 (b11_9 G b9_11) (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                              · exact Or.inr (fast10 92773317935905 0 1 2 10 11 9 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_10 (b10_11 G) (b11_9 G b9_11) (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                        · rcases e26 G with r2_10|b2_10
                          · rcases e32 G with r3_8|b3_8
                            · rcases e47 G with r5_11|b5_11
                              · exact Or.inl (fast9 150655447998720 2 3 7 6 8 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) r6_8 (r8_4 G r4_8) (r4_5 G) r5_11 (r11_10 G) (r10_2 G r2_10))
                              · exact Or.inr (fast10 123695937198625 0 1 7 6 4 5 11 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_11 (b11_9 G b9_11) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                            · exact Or.inr (fast10 726728541985 0 1 7 6 4 5 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_8 (b8_9 G) (b9_0 G b0_9))
                          · exact Or.inr (fast10 167813841225505 0 1 7 6 4 5 2 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) b2_10 (b10_11 G) (b11_9 G b9_11) (b9_0 G b0_9))
                    · rcases e35 G with r3_11|b3_11
                      · rcases e26 G with r2_10|b2_10
                        · exact Or.inl (fast9 62699350728960 2 3 11 6 7 8 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_6 G r6_11) (r6_7 G) r7_8 (r8_4 G r4_8) (r4_5 G) r5_10 (r10_2 G r2_10))
                        · exact Or.inr (fast10 151139986442785 0 1 5 4 6 8 9 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 b6_8 (b8_9 G) b9_11 (b11_10 G) (b10_2 G b2_10) (b2_0 G b0_2))
                      · exact Or.inr (fast10 141244381829665 0 1 5 4 6 8 9 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 b6_8 (b8_9 G) b9_11 (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
              · rcases e16 G with r1_8|b1_8
                · rcases e8 G with r0_10|b0_10
                  · rcases e47 G with r5_11|b5_11
                    · exact Or.inl (fast9 115463876247585 0 1 8 4 5 11 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_4 G r4_8) (r4_5 G) r5_11 (r11_6 G r6_11) (r6_7 G) r7_10 (r10_0 G r0_10))
                    · exact Or.inr (fast10 105899556881185 0 1 2 3 9 11 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_9 b9_11 (b11_5 G b5_11) (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
                  · exact Or.inr (fast10 169875139229185 0 7 6 4 5 2 3 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_9 b9_11 (b11_10 G) (b10_0 G b0_10))
                · exact Or.inr (fast10 290606044705 0 1 8 9 3 2 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_5 (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
          · exact Or.inr (fast10 149054242949665 0 1 5 4 6 7 10 11 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_9 G b9_11) (b9_2 G b2_9) (b2_0 G b0_2))
    · exact Or.inr (fast10 130292215224865 0 1 5 4 6 10 11 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 b6_10 (b10_11 G) (b11_9 G b9_11) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
  · exact Or.inr (fast10 123696756070945 0 1 5 4 6 7 11 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_9 G b9_11) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))

theorem b910_748 (b0_2 : G.blue 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (b1_5 : G.blue 1 5) (r3_7 : G.red 3 7) (b3_9 : G.blue 3 9) (r7_8 : G.red 7 8) (r6_11 : G.red 6 11) (b9_11 : G.blue 9 11) (r5_10 : G.red 5 10) (b4_8 : G.blue 4 8) (r1_7 : G.red 1 7) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e8 G with r0_10|b0_10
  · rcases e34 G with r3_10|b3_10
    · rcases e25 G with r2_9|b2_9
      · rcases e39 G with r4_9|b4_9
        · exact Or.inl (fast9 10308735681825 0 1 7 3 2 9 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_9 (r9_4 G r4_9) (r4_5 G) r5_10 (r10_0 G r0_10))
        · rcases e9 G with r0_11|b0_11
          · exact Or.inl (fast9 167568954377505 0 1 7 3 2 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
          · rcases e23 G with r2_7|b2_7
            · rcases e14 G with r1_6|b1_6
              · exact Or.inl (fast9 10412124821025 0 1 6 7 3 2 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_9 (r9_8 G) r8_10 (r10_0 G r0_10))
              · rcases e43 G with r5_7|b5_7
                · rcases e20 G with r2_4|b2_4
                  · exact Or.inl (fast9 10411810555425 0 1 7 5 4 2 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) (r5_4 G) (r4_2 G r2_4) r2_9 (r9_8 G) r8_10 (r10_0 G r0_10))
                  · rcases e44 G with r5_8|b5_8
                    · exact Or.inl (fast9 10338799994145 0 1 7 3 2 9 8 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_9 (r9_8 G) (r8_5 G r5_8) r5_10 (r10_0 G r0_10))
                    · rcases e30 G with r3_6|b3_6
                      · exact Or.inl (fast9 10411873162785 0 1 7 6 3 2 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_9 (r9_8 G) r8_10 (r10_0 G r0_10))
                      · exact Or.inr (fast10 176574753555745 0 1 6 3 2 4 5 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_3 G b3_6) (b3_2 G) b2_4 (b4_5 G) b5_8 (b8_9 G) b9_11 (b11_0 G b0_11))
                · exact Or.inr (fast10 580981791265 0 1 5 7 6 4 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_7 (b7_6 G) (b6_4 G b4_6) b4_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
            · exact Or.inr (fast10 176542033676065 0 1 5 4 6 7 2 3 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_9 b9_11 (b11_0 G b0_11))
      · rcases e43 G with r5_7|b5_7
        · rcases e39 G with r4_9|b4_9
          · rcases e20 G with r2_4|b2_4
            · exact Or.inl (fast9 10411806442785 0 1 7 3 2 4 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_4 r4_9 (r9_8 G) r8_10 (r10_0 G r0_10))
            · rcases e10 G with r1_2|b1_2
              · exact Or.inl (fast9 4915864154640 1 2 3 10 5 4 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_10 (r10_5 G r5_10) (r5_4 G) r4_9 (r9_8 G) (r8_7 G r7_8) (r7_1 G r1_7))
              · rcases e5 G with r0_7|b0_7
                · rcases e24 G with r2_8|b2_8
                  · exact Or.inl (fast9 10329942078465 0 7 3 2 8 9 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_3 G r3_7) (r3_2 G) r2_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) r5_10 (r10_0 G r0_10))
                  · rcases e9 G with r0_11|b0_11
                    · exact Or.inl (fast9 167568958881825 0 1 7 5 4 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) (r5_4 G) r4_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                    · rcases e30 G with r3_6|b3_6
                      · exact Or.inl (fast9 57692455833600 3 6 11 10 5 4 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_6 r6_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) r4_9 (r9_8 G) (r8_7 G r7_8) (r7_3 G r3_7))
                      · exact Or.inr (fast10 176574782793505 0 1 5 4 6 3 2 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_3 G b3_6) (b3_2 G) b2_8 (b8_9 G) b9_11 (b11_0 G b0_11))
                · rcases e35 G with r3_11|b3_11
                  · exact Or.inl (fast9 160900081520640 3 10 5 4 9 8 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_10 (r10_5 G r5_10) (r5_4 G) r4_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) r6_11 (r11_3 G r3_11))
                  · exact Or.inr (fast10 88406147744545 0 1 2 3 11 9 8 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_11 (b11_9 G b9_11) (b9_8 G) (b8_4 G b4_8) b4_6 (b6_7 G) (b7_0 G b0_7))
          · rcases e20 G with r2_4|b2_4
            · rcases e9 G with r0_11|b0_11
              · exact Or.inl (fast9 167126580479265 0 1 7 3 2 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_4 (r4_5 G) r5_10 (r10_11 G) (r11_0 G r0_11))
              · rcases e30 G with r3_6|b3_6
                · exact Or.inl (fast9 9896485934625 0 1 7 6 3 2 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_4 (r4_5 G) r5_10 (r10_0 G r0_10))
                · rcases e57 G with r8_11|b8_11
                  · exact Or.inl (fast9 95684162822400 2 3 7 6 11 8 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) r6_11 (r11_8 G r8_11) r8_10 (r10_5 G r5_10) (r5_4 G) (r4_2 G r2_4))
                  · exact Or.inr (fast10 176510358284065 0 1 5 4 6 3 2 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_3 G b3_6) (b3_2 G) b2_9 (b9_8 G) b8_11 (b11_0 G b0_11))
            · rcases e22 G with r2_6|b2_6
              · rcases e12 G with r1_4|b1_4
                · exact Or.inl (fast9 9897051916065 0 1 4 5 7 6 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_7 (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_10 (r10_0 G r0_10))
                · rcases e2 G with r0_4|b0_4
                  · exact Or.inl (fast9 7697462813985 0 1 7 6 2 3 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_10 (r10_5 G r5_10) (r5_4 G) (r4_0 G r0_4))
                  · rcases e1 G with r0_3|b0_3
                    · exact Or.inl (fast9 111051601385505 0 1 7 5 10 11 6 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) r5_10 (r10_11 G) (r11_6 G r6_11) (r6_2 G r2_6) (r2_3 G) (r3_0 G r0_3))
                    · rcases e57 G with r8_11|b8_11
                      · rcases e17 G with r1_9|b1_9
                        · exact Or.inl (fast9 10120385824545 0 1 9 8 7 6 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_10 (r10_0 G r0_10))
                        · rcases e54 G with r7_10|b7_10
                          · rcases e45 G with r5_9|b5_9
                            · exact Or.inl (fast9 98364221816865 0 1 7 6 11 8 9 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_11 (r11_8 G r8_11) (r8_9 G) (r9_5 G r5_9) r5_10 (r10_0 G r0_10))
                            · rcases e48 G with r6_8|b6_8
                              · exact Or.inl (fast9 150664063763745 0 1 7 3 2 6 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_6 r6_8 r8_11 (r11_10 G) (r10_0 G r0_10))
                              · rcases e35 G with r3_11|b3_11
                                · exact Or.inl (fast9 133076139140385 0 1 7 6 2 3 11 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_11 (r11_8 G r8_11) r8_10 (r10_0 G r0_10))
                                · exact Or.inr (fast10 141244381829665 0 1 5 4 6 8 9 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 b6_8 (b8_9 G) b9_11 (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                          · exact Or.inr (fast10 130293537417505 0 1 4 6 7 10 11 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_9 G b9_11) (b9_2 G b2_9) (b2_3 G) (b3_0 G b0_3))
                      · rcases e54 G with r7_10|b7_10
                        · rcases e50 G with r6_10|b6_10
                          · rcases e55 G with r7_11|b7_11
                            · rcases e40 G with r4_10|b4_10
                              · rcases e45 G with r5_9|b5_9
                                · exact Or.inl (fast9 148804397441280 2 3 7 5 9 8 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_5 G r5_7) r5_9 (r9_8 G) r8_10 (r10_11 G) (r11_6 G r6_11) (r6_2 G r2_6))
                                · rcases e18 G with r1_10|b1_10
                                  · rcases e7 G with r0_9|b0_9
                                    · exact Or.inl (fast9 8350322410785 0 1 7 3 2 6 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_6 r6_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                                    · rcases e17 G with r1_9|b1_9
                                      · exact Or.inl (fast9 10120419370785 0 1 9 8 7 3 2 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_7 G r7_8) (r7_3 G r3_7) (r3_2 G) r2_6 r6_10 (r10_0 G r0_10))
                                      · rcases e26 G with r2_10|b2_10
                                        · rcases e3 G with r0_5|b0_5
                                          · exact Or.inl (fast9 7697497343265 0 1 7 3 2 6 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_6 r6_10 (r10_4 G r4_10) (r4_5 G) (r5_0 G r0_5))
                                          · rcases e58 G with r9_10|b9_10
                                            · rcases e28 G with r3_4|b3_4
                                              · exact Or.inl (fast9 9896548722465 0 1 7 5 4 3 2 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_6 r6_10 (r10_0 G r0_10))
                                              · rcases e6 G with r0_8|b0_8
                                                · exact Or.inl (fast9 8285897901345 0 1 7 3 2 6 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_6 r6_10 (r10_9 G r9_10) (r9_8 G) (r8_0 G r0_8))
                                                · rcases e23 G with r2_7|b2_7
                                                  · rcases e5 G with r0_7|b0_7
                                                    · rcases e11 G with r1_3|b1_3
                                                      · exact Or.inl (fast9 9897307026465 0 1 3 2 6 7 5 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_6 (r6_7 G) (r7_5 G r5_7) (r5_4 G) r4_10 (r10_0 G r0_10))
                                                      · rcases e53 G with r7_9|b7_9
                                                        · rcases e32 G with r3_8|b3_8
                                                          · exact Or.inl (fast9 10476297676065 0 1 7 6 2 3 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_8 (r8_9 G) r9_10 (r10_0 G r0_10))
                                                          · rcases e16 G with r1_8|b1_8
                                                            · exact Or.inl (fast9 150647169111585 0 1 8 7 3 2 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_7 G r7_8) (r7_3 G r3_7) (r3_2 G) r2_6 r6_11 (r11_10 G) (r10_0 G r0_10))
                                                            · rcases e29 G with r3_5|b3_5
                                                              · exact Or.inl (fast9 150634019968545 0 1 7 5 3 2 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) (r5_3 G r3_5) (r3_2 G) r2_6 r6_11 (r11_10 G) (r10_0 G r0_10))
                                                              · rcases e37 G with r4_7|b4_7
                                                                · rcases e44 G with r5_8|b5_8
                                                                  · exact Or.inl (fast9 9303860977920 2 3 7 4 5 8 9 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_4 G r4_7) (r4_5 G) r5_8 (r8_9 G) r9_10 (r10_6 G r6_10) (r6_2 G r2_6))
                                                                  · rcases e4 G with r0_6|b0_6
                                                                    · exact Or.inl (fast9 6598031603745 0 1 7 4 5 10 3 2 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_4 G r4_7) (r4_5 G) r5_10 (r10_3 G r3_10) (r3_2 G) r2_6 (r6_0 G r0_6))
                                                                    · rcases e27 G with r2_11|b2_11
                                                                      · rcases e19 G with r1_11|b1_11
                                                                        · exact Or.inl (fast9 62673782264865 0 1 11 2 3 7 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_2 G r2_11) (r2_3 G) r3_7 (r7_4 G r4_7) (r4_5 G) r5_10 (r10_0 G r0_10))
                                                                        · exact Or.inr (fast10 53137512166945 0 1 11 8 9 2 3 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_8 G b8_11) (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_5 (b5_4 G) b4_6 (b6_0 G b0_6))
                                                                      · exact Or.inr (fast10 88467913126945 0 1 3 2 11 8 9 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_11 (b11_8 G b8_11) (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_0 G b0_6))
                                                                · rcases e48 G with r6_8|b6_8
                                                                  · exact Or.inl (fast9 10476331222305 0 1 7 3 2 6 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_6 r6_8 (r8_9 G) r9_10 (r10_0 G r0_10))
                                                                  · exact Or.inr (fast10 654573909025 0 1 3 2 4 7 6 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_4 b4_7 (b7_6 G) b6_8 (b8_9 G) (b9_5 G b5_9) (b5_0 G b0_5))
                                                        · exact Or.inr (fast10 663695536705 0 2 3 1 5 4 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) (b3_1 G b1_3) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_9 (b9_8 G) (b8_0 G b0_8))
                                                    · rcases e48 G with r6_8|b6_8
                                                      · exact Or.inl (fast9 10476331222305 0 1 7 3 2 6 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_6 r6_8 (r8_9 G) r9_10 (r10_0 G r0_10))
                                                      · exact Or.inr (fast10 518234858785 0 1 5 4 2 3 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_0 G b0_7))
                                                  · exact Or.inr (fast10 663122904865 0 1 5 4 6 7 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_9 (b9_8 G) (b8_0 G b0_8))
                                            · exact Or.inr (fast10 113820931762465 0 1 5 4 8 11 10 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 b8_11 (b11_10 G) (b10_9 G b9_10) (b9_2 G b2_9) (b2_3 G) (b3_0 G b0_3))
                                        · exact Or.inr (fast10 132310766954785 0 1 4 5 9 8 11 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_8 G) b8_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) (b3_0 G b0_3))
                                  · exact Or.inr (fast10 74238517487905 0 1 10 11 8 4 5 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_8 G b8_11) (b8_4 G b4_8) (b4_5 G) b5_9 (b9_2 G b2_9) (b2_3 G) (b3_0 G b0_3))
                              · exact Or.inr (fast10 111630498441505 0 1 5 4 10 11 8 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_2 G b2_9) (b2_3 G) (b3_0 G b0_3))
                            · exact Or.inr (fast10 106134346377505 0 1 4 6 7 11 8 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 (b6_7 G) b7_11 (b11_8 G b8_11) (b8_9 G) (b9_2 G b2_9) (b2_3 G) (b3_0 G b0_3))
                          · exact Or.inr (fast10 111630562339105 0 1 4 6 10 11 8 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 b6_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_2 G b2_9) (b2_3 G) (b3_0 G b0_3))
                        · exact Or.inr (fast10 130396616591905 0 1 4 6 7 10 11 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_2 G b2_9) (b2_0 G b0_2))
              · rcases e9 G with r0_11|b0_11
                · rcases e12 G with r1_4|b1_4
                  · exact Or.inl (fast9 163829250220065 0 1 4 5 10 3 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_10 (r10_3 G r3_10) r3_7 (r7_6 G) r6_11 (r11_0 G r0_11))
                  · rcases e54 G with r7_10|b7_10
                    · rcases e10 G with r1_2|b1_2
                      · exact Or.inl (fast9 163829252113185 0 1 2 3 10 5 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_10 (r10_5 G r5_10) r5_7 (r7_6 G) r6_11 (r11_0 G r0_11))
                      · rcases e24 G with r2_8|b2_8
                        · rcases e17 G with r1_9|b1_9
                          · exact Or.inl (fast9 10120830412065 0 1 9 8 2 3 7 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) r3_7 (r7_5 G r5_7) r5_10 (r10_0 G r0_10))
                          · rcases e18 G with r1_10|b1_10
                            · exact Or.inl (fast9 161655992370465 0 1 10 3 2 8 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_3 G r3_10) (r3_2 G) r2_8 (r8_7 G r7_8) (r7_6 G) r6_11 (r11_0 G r0_11))
                            · rcases e30 G with r3_6|b3_6
                              · exact Or.inl (fast9 167156704630305 0 1 7 6 3 2 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_8 r8_10 (r10_11 G) (r11_0 G r0_11))
                              · exact Or.inr (fast10 74036780964385 0 1 10 11 9 8 4 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_4 G b4_8) b4_6 (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
                        · rcases e40 G with r4_10|b4_10
                          · rcases e17 G with r1_9|b1_9
                            · exact Or.inl (fast9 167350454648865 0 1 9 8 7 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_7 G r7_8) (r7_5 G r5_7) (r5_4 G) r4_10 (r10_11 G) (r11_0 G r0_11))
                            · rcases e1 G with r0_3|b0_3
                              · rcases e21 G with r2_5|b2_5
                                · exact Or.inl (fast9 167126579496225 0 1 7 3 2 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_5 (r5_4 G) r4_10 (r10_11 G) (r11_0 G r0_11))
                                · rcases e45 G with r5_9|b5_9
                                  · exact Or.inl (fast9 9157682368545 0 1 7 8 9 5 4 10 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_10 (r10_3 G r3_10) (r3_0 G r0_3))
                                  · rcases e30 G with r3_6|b3_6
                                    · exact Or.inl (fast9 129743316160545 0 1 7 5 4 10 11 6 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) (r5_4 G) r4_10 (r10_11 G) (r11_6 G r6_11) (r6_3 G r3_6) (r3_0 G r0_3))
                                    · rcases e5 G with r0_7|b0_7
                                      · rcases e55 G with r7_11|b7_11
                                        · rcases e53 G with r7_9|b7_9
                                          · rcases e18 G with r1_10|b1_10
                                            · rcases e27 G with r2_11|b2_11
                                              · exact Or.inl (fast9 164927554025505 0 1 7 5 4 10 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) (r5_4 G) r4_10 (r10_3 G r3_10) (r3_2 G) r2_11 (r11_0 G r0_11))
                                              · rcases e44 G with r5_8|b5_8
                                                · exact Or.inl (fast9 9093257859105 0 1 7 9 8 5 4 10 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) r4_10 (r10_3 G r3_10) (r3_0 G r0_3))
                                                · rcases e50 G with r6_10|b6_10
                                                  · rcases e23 G with r2_7|b2_7
                                                    · rcases e28 G with r3_4|b3_4
                                                      · exact Or.inl (fast9 167126580483105 0 1 7 2 3 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) (r2_3 G) r3_4 (r4_5 G) r5_10 (r10_11 G) (r11_0 G r0_11))
                                                      · rcases e37 G with r4_7|b4_7
                                                        · rcases e16 G with r1_8|b1_8
                                                          · exact Or.inl (fast9 167414872438305 0 1 8 9 7 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_7 G r7_9) (r7_2 G r2_7) (r2_3 G) r3_10 (r10_11 G) (r11_0 G r0_11))
                                                          · rcases e47 G with r5_11|b5_11
                                                            · exact Or.inl (fast9 164927558341665 0 1 7 2 3 10 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) (r2_3 G) r3_10 (r10_4 G r4_10) (r4_5 G) r5_11 (r11_0 G r0_11))
                                                            · exact Or.inr (fast10 88248834038305 0 1 8 9 11 5 4 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_11 (b11_5 G b5_11) (b5_4 G) b4_6 (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
                                                        · exact Or.inr (fast10 589856799265 0 1 5 4 7 6 3 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_7 (b7_6 G) (b6_3 G b3_6) b3_9 (b9_8 G) (b8_2 G b2_8) (b2_0 G b0_2))
                                                    · exact Or.inr (fast10 436346255905 0 1 4 5 8 9 3 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 (b8_9 G) (b9_3 G b3_9) b3_6 (b6_7 G) (b7_2 G b2_7) (b2_0 G b0_2))
                                                  · exact Or.inr (fast10 132375342418465 0 1 4 5 8 9 11 10 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 (b8_9 G) b9_11 (b11_10 G) (b10_6 G b6_10) (b6_2 G b2_6) (b2_0 G b0_2))
                                            · exact Or.inr (fast10 74011017452065 0 1 10 11 9 5 4 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_9 G b9_11) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
                                          · exact Or.inr (fast10 435808410145 0 1 5 4 8 9 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
                                        · exact Or.inr (fast10 105898731346465 0 1 4 5 9 11 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 b9_11 (b11_7 G b7_11) (b7_6 G) (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
                                      · exact Or.inr (fast10 509646045985 0 1 2 5 4 8 9 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_5 (b5_4 G) b4_8 (b8_9 G) (b9_3 G b3_9) b3_6 (b6_7 G) (b7_0 G b0_7))
                              · rcases e55 G with r7_11|b7_11
                                · rcases e50 G with r6_10|b6_10
                                  · rcases e45 G with r5_9|b5_9
                                    · exact Or.inl (fast9 167487356731425 0 1 7 8 9 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_10 (r10_11 G) (r11_0 G r0_11))
                                    · rcases e23 G with r2_7|b2_7
                                      · rcases e18 G with r1_10|b1_10
                                        · rcases e53 G with r7_9|b7_9
                                          · rcases e21 G with r2_5|b2_5
                                            · exact Or.inl (fast9 167126579496225 0 1 7 3 2 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_5 (r5_4 G) r4_10 (r10_11 G) (r11_0 G r0_11))
                                            · rcases e28 G with r3_4|b3_4
                                              · exact Or.inl (fast9 167126580483105 0 1 7 2 3 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) (r2_3 G) r3_4 (r4_5 G) r5_10 (r10_11 G) (r11_0 G r0_11))
                                              · rcases e44 G with r5_8|b5_8
                                                · exact Or.inl (fast9 167422932221985 0 1 7 9 8 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) r4_10 (r10_11 G) (r11_0 G r0_11))
                                                · rcases e5 G with r0_7|b0_7
                                                  · rcases e26 G with r2_10|b2_10
                                                    · rcases e11 G with r1_3|b1_3
                                                      · exact Or.inl (fast9 167127116362785 0 1 3 2 7 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_7 (r7_5 G r5_7) (r5_4 G) r4_10 (r10_11 G) (r11_0 G r0_11))
                                                      · rcases e37 G with r4_7|b4_7
                                                        · rcases e29 G with r3_5|b3_5
                                                          · exact Or.inl (fast9 167126579500065 0 1 7 2 3 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) (r2_3 G) r3_5 (r5_4 G) r4_10 (r10_11 G) (r11_0 G r0_11))
                                                          · rcases e16 G with r1_8|b1_8
                                                            · exact Or.inl (fast9 167414872438305 0 1 8 9 7 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_7 G r7_9) (r7_2 G r2_7) (r2_3 G) r3_10 (r10_11 G) (r11_0 G r0_11))
                                                            · rcases e47 G with r5_11|b5_11
                                                              · exact Or.inl (fast9 164927558341665 0 1 7 2 3 10 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) (r2_3 G) r3_10 (r10_4 G r4_10) (r4_5 G) r5_11 (r11_0 G r0_11))
                                                              · exact Or.inr (fast10 88248834042145 0 1 8 9 11 5 4 6 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_11 (b11_5 G b5_11) (b5_4 G) b4_6 (b6_2 G b2_6) (b2_3 G) (b3_0 G b0_3))
                                                        · exact Or.inr (fast10 654252090145 0 1 2 6 7 4 5 8 9 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_8 (b8_9 G) (b9_3 G b3_9) (b3_0 G b0_3))
                                                    · exact Or.inr (fast10 92801367384865 0 1 2 10 11 9 8 5 4 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_5 G b5_8) (b5_4 G) (b4_3 G b3_4) (b3_0 G b0_3))
                                                  · exact Or.inr (fast10 372210418465 0 1 2 3 9 8 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
                                          · exact Or.inr (fast10 517094025505 0 1 5 4 6 7 9 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) (b3_0 G b0_3))
                                        · exact Or.inr (fast10 74011017455905 0 1 10 11 9 5 4 6 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_9 G b9_11) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_2 G b2_6) (b2_3 G) (b3_0 G b0_3))
                                      · exact Or.inr (fast10 654532978465 0 1 5 4 6 7 2 8 9 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) (b7_2 G b2_7) b2_8 (b8_9 G) (b9_3 G b3_9) (b3_0 G b0_3))
                                  · exact Or.inr (fast10 111566137829665 0 1 4 6 10 11 9 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 b6_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_2 G b2_8) (b2_3 G) (b3_0 G b0_3))
                                · exact Or.inr (fast10 106069921868065 0 1 4 6 7 11 9 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 (b6_7 G) b7_11 (b11_9 G b9_11) (b9_8 G) (b8_2 G b2_8) (b2_3 G) (b3_0 G b0_3))
                          · rcases e5 G with r0_7|b0_7
                            · rcases e55 G with r7_11|b7_11
                              · rcases e1 G with r0_3|b0_3
                                · rcases e17 G with r1_9|b1_9
                                  · exact Or.inl (fast9 132166176509985 0 1 9 8 7 6 11 10 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) r6_11 (r11_10 G) (r10_3 G r3_10) (r3_0 G r0_3))
                                  · rcases e53 G with r7_9|b7_9
                                    · rcases e21 G with r2_5|b2_5
                                      · exact Or.inl (fast9 94558879782945 0 1 7 6 11 10 5 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_11 (r11_10 G) (r10_5 G r5_10) (r5_2 G r2_5) (r2_3 G) (r3_0 G r0_3))
                                      · rcases e6 G with r0_8|b0_8
                                        · rcases e28 G with r3_4|b3_4
                                          · exact Or.inl (fast9 94558880305185 0 1 7 6 11 10 5 4 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) (r4_3 G r3_4) (r3_0 G r0_3))
                                          · rcases e27 G with r2_11|b2_11
                                            · exact Or.inl (fast9 96796550395425 0 1 7 6 11 2 3 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_11 (r11_2 G r2_11) (r2_3 G) r3_10 (r10_8 G r8_10) (r8_0 G r0_8))
                                            · rcases e48 G with r6_8|b6_8
                                              · exact Or.inl (fast9 132238654083105 0 1 7 9 8 6 11 10 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_9 (r9_8 G) (r8_6 G r6_8) r6_11 (r11_10 G) (r10_3 G r3_10) (r3_0 G r0_3))
                                              · exact Or.inr (fast10 111566224886305 0 1 5 4 10 11 9 8 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_6 G b6_8) (b6_2 G b2_6) (b2_0 G b0_2))
                                        · exact Or.inr (fast10 111574663858465 0 1 5 4 10 11 9 3 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_11 G) (b11_9 G b9_11) (b9_3 G b3_9) (b3_2 G) b2_8 (b8_0 G b0_8))
                                    · exact Or.inr (fast10 111534012631585 0 1 5 4 10 11 9 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_11 G) (b11_9 G b9_11) (b9_7 G b7_9) (b7_6 G) (b6_2 G b2_6) (b2_0 G b0_2))
                                · exact Or.inr (fast10 111566073932065 0 1 5 4 10 11 9 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_2 G b2_8) (b2_3 G) (b3_0 G b0_3))
                              · exact Or.inr (fast10 123696756070945 0 1 5 4 6 7 11 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_9 G b9_11) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                            · exact Or.inr (fast10 113596130935585 0 1 2 3 9 11 10 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_9 b9_11 (b11_10 G) (b10_4 G b4_10) b4_6 (b6_7 G) (b7_0 G b0_7))
                    · exact Or.inr (fast10 130293537413665 0 1 4 6 7 10 11 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_9 G b9_11) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                · rcases e54 G with r7_10|b7_10
                  · rcases e32 G with r3_8|b3_8
                    · rcases e26 G with r2_10|b2_10
                      · rcases e12 G with r1_4|b1_4
                        · exact Or.inl (fast9 9922721052705 0 1 4 5 7 8 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_7 r7_8 (r8_3 G r3_8) (r3_2 G) r2_10 (r10_0 G r0_10))
                        · rcases e57 G with r8_11|b8_11
                          · exact Or.inl (fast9 97883177121825 0 1 7 6 11 8 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_11 (r11_8 G r8_11) (r8_3 G r3_8) (r3_2 G) r2_10 (r10_0 G r0_10))
                          · exact Or.inr (fast10 176510358287905 0 1 5 4 6 2 3 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_2 G b2_6) (b2_3 G) b3_9 (b9_8 G) b8_11 (b11_0 G b0_11))
                      · exact Or.inr (fast10 186251260229665 0 1 5 4 8 9 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_10 (b10_11 G) (b11_0 G b0_11))
                    · exact Or.inr (fast10 176574782797345 0 1 5 4 6 2 3 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_2 G b2_6) (b2_3 G) b3_8 (b8_9 G) b9_11 (b11_0 G b0_11))
                  · exact Or.inr (fast10 149054242949665 0 1 5 4 6 7 10 11 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_9 G b9_11) (b9_2 G b2_9) (b2_0 G b0_2))
        · exact Or.inr (fast10 580981791265 0 1 5 7 6 4 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_7 (b7_6 G) (b6_4 G b4_6) b4_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
    · exact Or.inr (fast10 132375190477345 0 1 5 4 8 9 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_9 G) b9_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
  · rcases e22 G with r2_6|b2_6
    · rcases e27 G with r2_11|b2_11
      · rcases e43 G with r5_7|b5_7
        · rcases e39 G with r4_9|b4_9
          · exact Or.inl (fast9 167568958890240 2 3 7 5 4 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_5 G r5_7) (r5_4 G) r4_9 (r9_8 G) r8_10 (r10_11 G) (r11_2 G r2_11))
          · rcases e11 G with r1_3|b1_3
            · rcases e2 G with r0_4|b0_4
              · exact Or.inl (fast9 113249790538785 0 1 3 2 6 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_6 r6_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) (r4_0 G r0_4))
              · rcases e7 G with r0_9|b0_9
                · exact Or.inl (fast9 113902616589345 0 1 3 2 6 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_6 r6_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                · rcases e12 G with r1_4|b1_4
                  · exact Or.inl (fast9 7723769471760 1 3 2 6 7 8 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_6 (r6_7 G) r7_8 r8_10 (r10_5 G r5_10) (r5_4 G) (r4_1 G r1_4))
                  · rcases e3 G with r0_5|b0_5
                    · exact Or.inl (fast9 8827861742625 0 1 3 2 6 7 8 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_6 (r6_7 G) r7_8 r8_10 (r10_5 G r5_10) (r5_0 G r0_5))
                    · rcases e32 G with r3_8|b3_8
                      · rcases e45 G with r5_9|b5_9
                        · exact Or.inl (fast9 76384120611600 1 3 2 11 10 5 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_11 (r11_10 G) (r10_5 G r5_10) r5_9 (r9_8 G) (r8_7 G r7_8) (r7_1 G r1_7))
                        · rcases e28 G with r3_4|b3_4
                          · exact Or.inl (fast9 111053228943120 1 3 4 5 10 11 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 r3_4 (r4_5 G) r5_10 (r10_11 G) (r11_2 G r2_11) r2_6 (r6_7 G) (r7_1 G r1_7))
                          · rcases e53 G with r7_9|b7_9
                            · exact Or.inl (fast9 95140303610640 1 3 2 6 11 10 8 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_6 r6_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_7 G r7_9) (r7_1 G r1_7))
                            · rcases e44 G with r5_8|b5_8
                              · rcases e19 G with r1_11|b1_11
                                · exact Or.inl (fast9 167157247779600 1 3 2 6 7 5 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_6 (r6_7 G) (r7_5 G r5_7) r5_8 r8_10 (r10_11 G) (r11_1 G r1_11))
                                · exact Or.inr (fast10 169621151167105 0 2 3 9 8 4 5 1 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_1 G b1_5) b1_11 (b11_10 G) (b10_0 G b0_10))
                              · exact Or.inr (fast10 362509015585 0 1 5 8 9 7 6 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
                      · rcases e53 G with r7_9|b7_9
                        · exact Or.inl (fast9 95140303610640 1 3 2 6 11 10 8 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_6 r6_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_7 G r7_9) (r7_1 G r1_7))
                        · exact Or.inr (fast10 517094021665 0 1 5 4 6 7 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
            · exact Or.inr (fast10 169904616911425 0 2 3 1 5 4 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) (b3_1 G b1_3) b1_5 (b5_4 G) b4_8 (b8_9 G) b9_11 (b11_10 G) (b10_0 G b0_10))
        · exact Or.inr (fast10 580981791265 0 1 5 7 6 4 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_7 (b7_6 G) (b6_4 G b4_6) b4_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
      · exact Or.inr (fast10 169758585813025 0 1 5 4 8 9 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_11 (b11_10 G) (b10_0 G b0_10))
    · exact Or.inr (fast10 169874633815585 0 1 5 4 6 2 3 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_2 G b2_6) (b2_3 G) b3_9 b9_11 (b11_10 G) (b10_0 G b0_10))

theorem b910_749 (b0_2 : G.blue 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (b1_5 : G.blue 1 5) (r3_7 : G.red 3 7) (b3_9 : G.blue 3 9) (r7_8 : G.red 7 8) (b6_11 : G.blue 6 11) (r9_10 : G.red 9 10) (r8_11 : G.red 8 11) (r2_10 : G.red 2 10) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e38 G with r4_8|b4_8
  · rcases e42 G with r5_6|b5_6
    · exact Or.inl (fast9 10476303294720 2 3 7 6 5 4 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) (r6_5 G r5_6) (r5_4 G) r4_8 (r8_9 G) r9_10 (r10_2 G r2_10))
    · rcases e18 G with r1_10|b1_10
      · rcases e3 G with r0_5|b0_5
        · exact Or.inl (fast9 3330220250145 0 1 10 2 3 7 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_2 G r2_10) (r2_3 G) r3_7 r7_8 (r8_4 G r4_8) (r4_5 G) (r5_0 G r0_5))
        · rcases e4 G with r0_6|b0_6
          · rcases e2 G with r0_4|b0_4
            · exact Or.inl (fast9 5787619587585 0 4 8 9 10 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 r4_8 (r8_9 G) r9_10 (r10_2 G r2_10) (r2_3 G) r3_7 (r7_6 G) (r6_0 G r0_6))
            · rcases e16 G with r1_8|b1_8
              · exact Or.inl (fast9 5787619456545 0 1 8 9 10 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) r9_10 (r10_2 G r2_10) (r2_3 G) r3_7 (r7_6 G) (r6_0 G r0_6))
              · rcases e27 G with r2_11|b2_11
                · exact Or.inl (fast9 91278943483425 0 1 10 8 11 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) r8_11 (r11_2 G r2_11) (r2_3 G) r3_7 (r7_6 G) (r6_0 G r0_6))
                · exact Or.inr (fast10 123433210435105 0 1 8 9 3 2 11 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_11 (b11_6 G b6_11) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
          · rcases e59 G with r9_11|b9_11
            · rcases e16 G with r1_8|b1_8
              · rcases e14 G with r1_6|b1_6
                · exact Or.inl (fast9 130331621475600 1 6 7 3 2 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_10 (r10_11 G) (r11_9 G r9_11) (r9_8 G) (r8_1 G r1_8))
                · rcases e5 G with r0_7|b0_7
                  · exact Or.inl (fast9 94848178751265 0 1 8 9 11 10 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) r9_11 (r11_10 G) (r10_2 G r2_10) (r2_3 G) r3_7 (r7_0 G r0_7))
                  · rcases e44 G with r5_8|b5_8
                    · rcases e2 G with r0_4|b0_4
                      · exact Or.inl (fast9 3330219267105 0 1 10 2 3 7 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_2 G r2_10) (r2_3 G) r3_7 r7_8 (r8_5 G r5_8) (r5_4 G) (r4_0 G r0_4))
                      · rcases e48 G with r6_8|b6_8
                        · rcases e39 G with r4_9|b4_9
                          · exact Or.inl (fast9 151136476995840 2 3 7 6 8 4 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) r6_8 (r8_4 G r4_8) r4_9 r9_11 (r11_10 G) (r10_2 G r2_10))
                          · rcases e27 G with r2_11|b2_11
                            · rcases e46 G with r5_10|b5_10
                              · exact Or.inl (fast9 167148122415360 2 3 7 6 8 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) r6_8 (r8_4 G r4_8) (r4_5 G) r5_10 (r10_11 G) (r11_2 G r2_11))
                              · exact Or.inr (fast10 76416115251745 0 1 6 11 10 5 4 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_9 (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                            · exact Or.inr (fast10 141083924522785 0 1 5 4 9 3 2 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_3 G b3_9) (b3_2 G) b2_11 (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
                        · rcases e41 G with r4_11|b4_11
                          · rcases e46 G with r5_10|b5_10
                            · exact Or.inl (fast9 115810312331520 2 3 7 8 9 11 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 r7_8 (r8_9 G) r9_11 (r11_4 G r4_11) (r4_5 G) r5_10 (r10_2 G r2_10))
                            · exact Or.inr (fast10 92938901166625 0 1 5 10 11 6 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_10 (b10_11 G) (b11_6 G b6_11) b6_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                          · exact Or.inr (fast10 88540854917665 0 1 5 4 11 6 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_6 G b6_11) b6_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                    · rcases e27 G with r2_11|b2_11
                      · rcases e46 G with r5_10|b5_10
                        · rcases e41 G with r4_11|b4_11
                          · exact Or.inl (fast9 165288334598400 2 3 7 8 9 10 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 r7_8 (r8_9 G) r9_10 (r10_5 G r5_10) (r5_4 G) r4_11 (r11_2 G r2_11))
                          · exact Or.inr (fast10 70948621752865 0 1 6 11 4 5 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_11 (b11_4 G b4_11) (b4_5 G) b5_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                        · exact Or.inr (fast10 76446179564065 0 1 6 11 10 5 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_11 (b11_10 G) (b10_5 G b5_10) b5_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                      · exact Or.inr (fast10 141101104129825 0 1 5 8 9 3 2 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_11 (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
              · rcases e27 G with r2_11|b2_11
                · rcases e5 G with r0_7|b0_7
                  · exact Or.inl (fast9 109214844356385 0 1 10 8 9 11 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_9 G) r9_11 (r11_2 G r2_11) (r2_3 G) r3_7 (r7_0 G r0_7))
                  · exact Or.inr (fast10 299195970145 0 2 3 9 8 1 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_9 (b9_8 G) (b8_1 G b1_8) b1_5 (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
                · exact Or.inr (fast10 123433210435105 0 1 8 9 3 2 11 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_11 (b11_6 G b6_11) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
            · rcases e37 G with r4_7|b4_7
              · rcases e50 G with r6_10|b6_10
                · rcases e32 G with r3_8|b3_8
                  · rcases e21 G with r2_5|b2_5
                    · exact Or.inl (fast9 5940822155520 2 3 7 6 10 9 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) r6_10 (r10_9 G r9_10) (r9_8 G) (r8_4 G r4_8) (r4_5 G) (r5_2 G r2_5))
                    · rcases e16 G with r1_8|b1_8
                      · rcases e2 G with r0_4|b0_4
                        · exact Or.inl (fast9 6612220200225 0 1 8 3 2 10 6 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_3 G r3_8) (r3_2 G) r2_10 (r10_6 G r6_10) (r6_7 G) (r7_4 G r4_7) (r4_0 G r0_4))
                        · rcases e15 G with r1_7|b1_7
                          · rcases e29 G with r3_5|b3_5
                            · exact Or.inl (fast9 8285533197840 1 7 4 5 3 2 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_7 (r7_4 G r4_7) (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_10 (r10_9 G r9_10) (r9_8 G) (r8_1 G r1_8))
                            · rcases e47 G with r5_11|b5_11
                              · exact Or.inl (fast9 111089873859600 1 7 3 2 10 11 5 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_7 (r7_3 G r3_7) (r3_2 G) r2_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) r4_8 (r8_1 G r1_8))
                              · rcases e1 G with r0_3|b0_3
                                · exact Or.inl (fast9 8131178698785 0 1 7 4 8 9 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_4 G r4_7) r4_8 (r8_9 G) r9_10 (r10_2 G r2_10) (r2_3 G) (r3_0 G r0_3))
                                · rcases e6 G with r0_8|b0_8
                                  · rcases e45 G with r5_9|b5_9
                                    · exact Or.inl (fast9 148885852127265 0 1 7 4 5 9 10 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_4 G r4_7) (r4_5 G) r5_9 r9_10 (r10_11 G) (r11_8 G r8_11) (r8_0 G r0_8))
                                    · rcases e10 G with r1_2|b1_2
                                      · exact Or.inl (fast9 8286434771745 0 1 2 3 7 6 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_7 (r7_6 G) r6_10 (r10_9 G r9_10) (r9_8 G) (r8_0 G r0_8))
                                      · rcases e54 G with r7_10|b7_10
                                        · rcases e46 G with r5_10|b5_10
                                          · exact Or.inl (fast9 6636537660705 0 1 7 3 2 10 5 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_10 (r10_5 G r5_10) (r5_4 G) r4_8 (r8_0 G r0_8))
                                          · exact Or.inr (fast10 113593471812385 0 1 2 3 9 11 10 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_9 b9_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_6 (b6_0 G b0_6))
                                        · exact Or.inr (fast10 132356301144865 0 1 2 3 5 9 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 b5_9 b9_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
                                  · rcases e54 G with r7_10|b7_10
                                    · rcases e23 G with r2_7|b2_7
                                      · rcases e9 G with r0_11|b0_11
                                        · exact Or.inl (fast9 167633378890785 0 1 7 2 3 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) (r2_3 G) r3_8 (r8_9 G) r9_10 (r10_11 G) (r11_0 G r0_11))
                                        · rcases e7 G with r0_9|b0_9
                                          · exact Or.inl (fast9 132586445755425 0 1 7 2 3 8 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) (r2_3 G) r3_8 r8_11 (r11_10 G) (r10_9 G r9_10) (r9_0 G r0_9))
                                          · rcases e10 G with r1_2|b1_2
                                            · rcases e45 G with r5_9|b5_9
                                              · exact Or.inl (fast9 10412081099280 1 2 3 7 4 5 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_7 (r7_4 G r4_7) (r4_5 G) r5_9 (r9_8 G) r8_10 (r10_1 G r1_10))
                                              · rcases e8 G with r0_10|b0_10
                                                · exact Or.inl (fast9 10476767822625 0 1 2 3 7 4 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_7 (r7_4 G r4_7) r4_8 (r8_9 G) r9_10 (r10_0 G r0_10))
                                                · exact Or.inr (fast10 169539680027905 0 8 9 3 2 5 4 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_5 (b5_4 G) b4_6 b6_11 (b11_10 G) (b10_0 G b0_10))
                                            · exact Or.inr (fast10 141399036412705 0 1 2 3 5 4 6 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 (b5_4 G) b4_6 b6_11 (b11_9 G b9_11) (b9_8 G) (b8_0 G b0_8))
                                      · exact Or.inr (fast10 141400644535585 0 1 5 3 2 7 6 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_3 G b3_5) (b3_2 G) b2_7 (b7_6 G) b6_11 (b11_9 G b9_11) (b9_8 G) (b8_0 G b0_8))
                                    · exact Or.inr (fast10 132356299052065 0 1 5 2 3 9 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_2 G b2_5) (b2_3 G) b3_9 b9_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
                          · exact Or.inr (fast10 88374129621025 0 1 7 6 11 9 3 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_11 (b11_9 G b9_11) (b9_3 G b3_9) (b3_2 G) b2_5 (b5_4 G) (b4_0 G b0_4))
                      · rcases e5 G with r0_7|b0_7
                        · rcases e29 G with r3_5|b3_5
                          · exact Or.inl (fast9 3335317312545 0 1 10 2 3 5 4 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_2 G r2_10) (r2_3 G) r3_5 (r5_4 G) r4_8 (r8_7 G r7_8) (r7_0 G r0_7))
                          · exact Or.inr (fast10 88248802581025 0 1 8 9 11 6 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_11 (b11_6 G b6_11) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
                        · exact Or.inr (fast10 290606044705 0 1 8 9 3 2 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_5 (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
                  · exact Or.inr (fast10 106068599675425 0 1 5 4 6 11 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 b6_11 (b11_9 G b9_11) (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                · exact Or.inr (fast10 130292215224865 0 1 5 4 6 10 11 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 b6_10 (b10_11 G) (b11_9 G b9_11) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
              · exact Or.inr (fast10 123696504412705 0 1 5 4 7 6 11 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_7 (b7_6 G) b6_11 (b11_9 G b9_11) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
      · rcases e45 G with r5_9|b5_9
        · rcases e53 G with r7_9|b7_9
          · exact Or.inl (fast9 150938846634240 2 3 7 9 5 4 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 r7_9 (r9_5 G r5_9) (r5_4 G) r4_8 r8_11 (r11_10 G) (r10_2 G r2_10))
          · rcases e41 G with r4_11|b4_11
            · exact Or.inl (fast9 150994682323200 2 3 7 8 9 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 r7_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_11 (r11_10 G) (r10_2 G r2_10))
            · exact Or.inr (fast10 88512669194785 0 1 5 4 11 6 7 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_6 G b6_11) (b6_7 G) b7_9 (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
        · exact Or.inr (fast10 74217126533665 0 1 10 11 6 4 5 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_6 G b6_11) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
  · rcases e43 G with r5_7|b5_7
    · rcases e18 G with r1_10|b1_10
      · rcases e4 G with r0_6|b0_6
        · rcases e41 G with r4_11|b4_11
          · exact Or.inl (fast9 91278951186465 0 1 10 8 11 4 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) r8_11 (r11_4 G r4_11) (r4_5 G) r5_7 (r7_6 G) (r6_0 G r0_6))
          · rcases e53 G with r7_9|b7_9
            · rcases e2 G with r0_4|b0_4
              · exact Or.inl (fast9 74102958784545 0 1 10 11 8 9 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_7 G r7_9) (r7_5 G r5_7) (r5_4 G) (r4_0 G r0_4))
              · rcases e27 G with r2_11|b2_11
                · exact Or.inl (fast9 91768569725985 0 1 10 2 11 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_2 G r2_10) r2_11 (r11_8 G r8_11) (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_0 G r0_6))
                · rcases e15 G with r1_7|b1_7
                  · rcases e48 G with r6_8|b6_8
                    · exact Or.inl (fast9 7113422161185 0 1 7 3 2 10 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_10 (r10_9 G r9_10) (r9_8 G) (r8_6 G r6_8) (r6_0 G r0_6))
                    · exact Or.inr (fast10 88540854917665 0 1 5 4 11 6 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_6 G b6_11) b6_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                  · exact Or.inr (fast10 88550213842465 0 1 7 6 11 2 3 9 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_11 (b11_2 G b2_11) (b2_3 G) b3_9 (b9_8 G) (b8_4 G b4_8) (b4_0 G b0_4))
            · exact Or.inr (fast10 88512669194785 0 1 5 4 11 6 7 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_6 G b6_11) (b6_7 G) b7_9 (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
        · rcases e27 G with r2_11|b2_11
          · rcases e2 G with r0_4|b0_4
            · exact Or.inl (fast9 73669167113505 0 1 10 11 2 3 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) r3_7 (r7_5 G r5_7) (r5_4 G) (r4_0 G r0_4))
            · rcases e15 G with r1_7|b1_7
              · rcases e7 G with r0_9|b0_9
                · exact Or.inl (fast9 130396012430625 0 1 7 3 2 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_0 G r0_9))
                · rcases e46 G with r5_10|b5_10
                  · rcases e39 G with r4_9|b4_9
                    · exact Or.inl (fast9 167568958890240 2 3 7 5 4 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_5 G r5_7) (r5_4 G) r4_9 (r9_8 G) r8_10 (r10_11 G) (r11_2 G r2_11))
                    · rcases e41 G with r4_11|b4_11
                      · exact Or.inl (fast9 116029351338240 2 3 7 5 4 11 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_5 G r5_7) (r5_4 G) r4_11 (r11_8 G r8_11) (r8_9 G) r9_10 (r10_2 G r2_10))
                      · rcases e53 G with r7_9|b7_9
                        · rcases e1 G with r0_3|b0_3
                          · exact Or.inl (fast9 130103954675745 0 1 7 8 9 10 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_8 (r8_9 G) r9_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) (r3_0 G r0_3))
                          · rcases e28 G with r3_4|b3_4
                            · exact Or.inl (fast9 167633920139520 2 3 4 5 7 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 (r4_5 G) r5_7 r7_8 (r8_9 G) r9_10 (r10_11 G) (r11_2 G r2_11))
                            · rcases e48 G with r6_8|b6_8
                              · rcases e9 G with r0_11|b0_11
                                · exact Or.inl (fast9 165442945565985 0 1 7 3 2 10 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_10 (r10_9 G r9_10) (r9_8 G) r8_11 (r11_0 G r0_11))
                                · rcases e20 G with r2_4|b2_4
                                  · exact Or.inl (fast9 8131254493440 2 3 7 6 8 9 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) r6_8 (r8_9 G) r9_10 (r10_5 G r5_10) (r5_4 G) (r4_2 G r2_4))
                                  · rcases e44 G with r5_8|b5_8
                                    · rcases e12 G with r1_4|b1_4
                                      · exact Or.inl (fast9 9914482325520 1 4 5 8 6 7 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) r5_8 (r8_6 G r6_8) (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_10 (r10_1 G r1_10))
                                      · rcases e3 G with r0_5|b0_5
                                        · exact Or.inl (fast9 7113280603425 0 1 7 3 2 10 9 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_10 (r10_9 G r9_10) (r9_8 G) (r8_5 G r5_8) (r5_0 G r0_5))
                                        · rcases e30 G with r3_6|b3_6
                                          · exact Or.inl (fast9 116029128721680 1 7 6 3 2 11 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_7 (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_11 (r11_8 G r8_11) (r8_9 G) r9_10 (r10_1 G r1_10))
                                          · rcases e54 G with r7_10|b7_10
                                            · rcases e8 G with r0_10|b0_10
                                              · exact Or.inl (fast9 116029346825505 0 1 7 3 2 11 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_11 (r11_8 G r8_11) (r8_9 G) r9_10 (r10_0 G r0_10))
                                              · exact Or.inr (fast10 169758720028705 0 1 5 4 8 9 3 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_9 G) (b9_3 G b3_9) b3_6 b6_11 (b11_10 G) (b10_0 G b0_10))
                                            · exact Or.inr (fast10 186180507492385 0 1 4 8 9 3 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_8 (b8_9 G) (b9_3 G b3_9) b3_6 (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
                                    · rcases e8 G with r0_10|b0_10
                                      · exact Or.inl (fast9 116029346825505 0 1 7 3 2 11 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_11 (r11_8 G r8_11) (r8_9 G) r9_10 (r10_0 G r0_10))
                                      · exact Or.inr (fast10 169685571626785 0 1 5 8 9 3 2 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_4 b4_11 (b11_10 G) (b10_0 G b0_10))
                              · exact Or.inr (fast10 88540854917665 0 1 5 4 11 6 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_6 G b6_11) b6_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                        · exact Or.inr (fast10 88512669194785 0 1 5 4 11 6 7 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_6 G b6_11) (b6_7 G) b7_9 (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                  · exact Or.inr (fast10 167422295683585 0 2 3 9 8 4 5 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_10 (b10_11 G) (b11_6 G b6_11) (b6_0 G b0_6))
              · exact Or.inr (fast10 298944180865 0 2 3 9 8 4 5 1 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_1 G b1_5) b1_7 (b7_6 G) (b6_0 G b0_6))
          · exact Or.inr (fast10 158763637307425 0 1 5 4 8 9 3 2 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_11 (b11_6 G b6_11) (b6_0 G b0_6))
      · exact Or.inr (fast10 74247183964705 0 1 10 11 6 4 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_6 G b6_11) (b6_4 G b4_6) b4_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
    · exact Or.inr (fast10 580981791265 0 1 5 7 6 4 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_7 (b7_6 G) (b6_4 G b4_6) b4_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))

theorem b910_750 (b0_2 : G.blue 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (b1_5 : G.blue 1 5) (r3_7 : G.red 3 7) (b3_9 : G.blue 3 9) (r7_8 : G.red 7 8) (b6_11 : G.blue 6 11) (r9_10 : G.red 9 10) (r8_11 : G.red 8 11) (b2_10 : G.blue 2 10) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e7 G with r0_9|b0_9
  · rcases e16 G with r1_8|b1_8
    · rcases e48 G with r6_8|b6_8
      · rcases e10 G with r1_2|b1_2
        · exact Or.inl (fast9 9446075941665 0 1 2 3 7 6 8 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_7 (r7_6 G) r6_8 r8_10 (r10_9 G r9_10) (r9_0 G r0_9))
        · rcases e27 G with r2_11|b2_11
          · exact Or.inl (fast9 132573829289505 0 1 8 7 3 2 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_7 G r7_8) (r7_3 G r3_7) (r3_2 G) r2_11 (r11_10 G) (r10_9 G r9_10) (r9_0 G r0_9))
          · rcases e5 G with r0_7|b0_7
            · rcases e38 G with r4_8|b4_8
              · rcases e21 G with r2_5|b2_5
                · rcases e41 G with r4_11|b4_11
                  · exact Or.inl (fast9 70384051652385 0 1 8 11 4 5 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_11 (r11_4 G r4_11) (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_7 (r7_0 G r0_7))
                  · rcases e53 G with r7_9|b7_9
                    · exact Or.inl (fast9 633513211425 0 1 8 4 5 2 3 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_4 G r4_8) (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_7 r7_9 (r9_0 G r0_9))
                    · exact Or.inr (fast10 88512669194785 0 1 5 4 11 6 7 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_6 G b6_11) (b6_7 G) b7_9 (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                · rcases e42 G with r5_6|b5_6
                  · exact Or.inl (fast9 132586232152065 0 7 6 5 4 8 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_6 G) (r6_5 G r5_6) (r5_4 G) r4_8 r8_11 (r11_10 G) (r10_9 G r9_10) (r9_0 G r0_9))
                  · rcases e8 G with r0_10|b0_10
                    · rcases e25 G with r2_9|b2_9
                      · exact Or.inl (fast9 10459654678305 0 1 8 6 7 3 2 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_6 G r6_8) (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_9 r9_10 (r10_0 G r0_10))
                      · rcases e20 G with r2_4|b2_4
                        · rcases e47 G with r5_11|b5_11
                          · exact Or.inl (fast9 70384050669345 0 1 8 11 5 4 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_11 (r11_5 G r5_11) (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_7 (r7_0 G r0_7))
                          · rcases e45 G with r5_9|b5_9
                            · exact Or.inl (fast9 632442803745 0 1 8 7 3 2 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_7 G r7_8) (r7_3 G r3_7) (r3_2 G) r2_4 (r4_5 G) r5_9 (r9_0 G r0_9))
                            · rcases e15 G with r1_7|b1_7
                              · exact Or.inl (fast9 10476230952225 0 1 7 3 2 4 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_4 r4_8 (r8_9 G) r9_10 (r10_0 G r0_10))
                              · rcases e40 G with r4_10|b4_10
                                · exact Or.inl (fast9 9909899388705 0 1 8 6 7 3 2 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_6 G r6_8) (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_4 r4_10 (r10_0 G r0_10))
                                · exact Or.inr (fast10 95177356544545 0 1 7 6 11 10 4 5 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_9 (b9_2 G b2_9) (b2_0 G b0_2))
                        · rcases e6 G with r0_8|b0_8
                          · rcases e29 G with r3_5|b3_5
                            · rcases e41 G with r4_11|b4_11
                              · exact Or.inl (fast9 150647058419745 0 1 8 7 3 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_7 G r7_8) (r7_3 G r3_7) r3_5 (r5_4 G) r4_11 (r11_10 G) (r10_0 G r0_10))
                              · rcases e53 G with r7_9|b7_9
                                · rcases e22 G with r2_6|b2_6
                                  · exact Or.inl (fast9 15440570145 0 1 8 4 5 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_4 G r4_8) (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_6 (r6_7 G) (r7_0 G r0_7))
                                  · rcases e47 G with r5_11|b5_11
                                    · exact Or.inl (fast9 113814759800865 0 1 8 4 5 11 10 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_4 G r4_8) (r4_5 G) r5_11 (r11_10 G) (r10_9 G r9_10) (r9_7 G r7_9) (r7_0 G r0_7))
                                    · rcases e12 G with r1_4|b1_4
                                      · exact Or.inl (fast9 654567493665 0 1 4 5 3 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) r3_7 (r7_6 G) r6_8 (r8_9 G) (r9_0 G r0_9))
                                      · rcases e49 G with r6_9|b6_9
                                        · exact Or.inl (fast9 633378988065 0 1 8 4 5 3 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_4 G r4_8) (r4_5 G) (r5_3 G r3_5) r3_7 (r7_6 G) r6_9 (r9_0 G r0_9))
                                        · rcases e18 G with r1_10|b1_10
                                          · exact Or.inl (fast9 3597311311905 0 1 10 9 8 4 5 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_9 G r9_10) (r9_8 G) (r8_4 G r4_8) (r4_5 G) (r5_3 G r3_5) r3_7 (r7_0 G r0_7))
                                          · exact Or.inr (fast10 74217158973985 0 1 10 11 4 5 6 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_6 b6_9 (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                                · exact Or.inr (fast10 88512669194785 0 1 5 4 11 6 7 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_6 G b6_11) (b6_7 G) b7_9 (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                            · rcases e15 G with r1_7|b1_7
                              · rcases e47 G with r5_11|b5_11
                                · exact Or.inl (fast9 150655447990305 0 1 7 6 8 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_8 (r8_4 G r4_8) (r4_5 G) r5_11 (r11_10 G) (r10_0 G r0_10))
                                · rcases e35 G with r3_11|b3_11
                                  · exact Or.inl (fast9 132574164836385 0 1 8 6 7 3 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_6 G r6_8) (r6_7 G) (r7_3 G r3_7) r3_11 (r11_10 G) (r10_9 G r9_10) (r9_0 G r0_9))
                                  · rcases e37 G with r4_7|b4_7
                                    · rcases e45 G with r5_9|b5_9
                                      · exact Or.inl (fast9 151076285448225 0 1 7 4 5 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_4 G r4_7) (r4_5 G) r5_9 (r9_8 G) r8_11 (r11_10 G) (r10_0 G r0_10))
                                      · rcases e44 G with r5_8|b5_8
                                        · exact Or.inl (fast9 132586451238945 0 1 7 4 5 8 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_4 G r4_7) (r4_5 G) r5_8 r8_11 (r11_10 G) (r10_9 G r9_10) (r9_0 G r0_9))
                                        · rcases e19 G with r1_11|b1_11
                                          · rcases e4 G with r0_6|b0_6
                                            · exact Or.inl (fast9 57546270769185 0 1 11 10 9 8 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_4 G r4_8) r4_7 (r7_6 G) (r6_0 G r0_6))
                                            · exact Or.inr (fast10 167486715619105 0 1 5 8 9 3 2 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_10 (b10_11 G) (b11_6 G b6_11) (b6_0 G b0_6))
                                          · exact Or.inr (fast10 53356452485665 0 1 11 6 4 5 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_6 G b6_11) (b6_4 G b4_6) (b4_5 G) b5_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                                    · rcases e24 G with r2_8|b2_8
                                      · exact Or.inl (fast9 132586445751585 0 1 7 3 2 8 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_8 r8_11 (r11_10 G) (r10_9 G r9_10) (r9_0 G r0_9))
                                      · exact Or.inr (fast10 169541557960960 2 8 9 3 5 4 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b2_8 (b8_9 G) (b9_3 G b3_9) b3_5 (b5_4 G) b4_7 (b7_6 G) b6_11 (b11_10 G) (b10_2 G b2_10))
                              · rcases e34 G with r3_10|b3_10
                                · rcases e59 G with r9_11|b9_11
                                  · exact Or.inl (fast9 149066839253025 0 1 8 6 7 3 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_6 G r6_8) (r6_7 G) (r7_3 G r3_7) r3_10 (r10_11 G) (r11_9 G r9_11) (r9_0 G r0_9))
                                  · rcases e46 G with r5_10|b5_10
                                    · rcases e2 G with r0_4|b0_4
                                      · exact Or.inl (fast9 7710884585505 0 1 8 6 7 3 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_6 G r6_8) (r6_7 G) (r7_3 G r3_7) r3_10 (r10_5 G r5_10) (r5_4 G) (r4_0 G r0_4))
                                      · exact Or.inr (fast10 88374129624865 0 1 7 6 11 9 2 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_11 (b11_9 G b9_11) (b9_2 G b2_9) (b2_3 G) b3_5 (b5_4 G) (b4_0 G b0_4))
                                    · exact Or.inr (fast10 149053424077345 0 1 7 6 4 5 10 11 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_11 G) (b11_9 G b9_11) (b9_2 G b2_9) (b2_0 G b0_2))
                                · exact Or.inr (fast10 167126646487585 0 1 7 6 4 5 3 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) b3_10 (b10_11 G) (b11_2 G b2_11) (b2_0 G b0_2))
                          · exact Or.inr (fast10 106214628558625 0 1 5 4 6 11 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 b6_11 (b11_2 G b2_11) (b2_3 G) b3_9 (b9_8 G) (b8_0 G b0_8))
                    · rcases e45 G with r5_9|b5_9
                      · rcases e55 G with r7_11|b7_11
                        · exact Or.inl (fast9 148861692936225 0 1 8 4 5 9 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_4 G r4_8) (r4_5 G) r5_9 r9_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
                        · rcases e28 G with r3_4|b3_4
                          · exact Or.inl (fast9 632778350625 0 1 8 6 7 3 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_6 G r6_8) (r6_7 G) (r7_3 G r3_7) r3_4 (r4_5 G) r5_9 (r9_0 G r0_9))
                          · exact Or.inr (fast10 169327062237985 0 1 2 3 4 5 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 (b4_5 G) b5_6 (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
                      · exact Or.inr (fast10 169668529046305 0 1 2 3 9 5 4 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_9 (b9_5 G b5_9) (b5_4 G) b4_6 b6_11 (b11_10 G) (b10_0 G b0_10))
              · rcases e43 G with r5_7|b5_7
                · rcases e8 G with r0_10|b0_10
                  · rcases e41 G with r4_11|b4_11
                    · exact Or.inl (fast9 150647393943585 0 1 8 6 7 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_6 G r6_8) (r6_7 G) (r7_5 G r5_7) (r5_4 G) r4_11 (r11_10 G) (r10_0 G r0_10))
                    · rcases e12 G with r1_4|b1_4
                      · exact Or.inl (fast9 10476872466465 0 1 4 5 7 6 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_7 (r7_6 G) r6_8 (r8_9 G) r9_10 (r10_0 G r0_10))
                      · rcases e49 G with r6_9|b6_9
                        · rcases e35 G with r3_11|b3_11
                          · exact Or.inl (fast9 132574164836385 0 1 8 6 7 3 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_6 G r6_8) (r6_7 G) (r7_3 G r3_7) r3_11 (r11_10 G) (r10_9 G r9_10) (r9_0 G r0_9))
                          · exact Or.inr (fast10 151066888141345 0 1 5 4 8 9 3 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_9 G) (b9_3 G b3_9) b3_11 (b11_10 G) (b10_2 G b2_10) (b2_0 G b0_2))
                        · exact Or.inr (fast10 151067005553185 0 1 5 4 8 9 6 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_9 G) (b9_6 G b6_9) b6_11 (b11_10 G) (b10_2 G b2_10) (b2_0 G b0_2))
                  · exact Or.inr (fast10 169694292558625 0 1 2 3 9 8 4 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_9 (b9_8 G) (b8_4 G b4_8) b4_6 b6_11 (b11_10 G) (b10_0 G b0_10))
                · exact Or.inr (fast10 580981791265 0 1 5 7 6 4 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_7 (b7_6 G) (b6_4 G b4_6) b4_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
            · rcases e39 G with r4_9|b4_9
              · rcases e44 G with r5_8|b5_8
                · rcases e45 G with r5_9|b5_9
                  · rcases e20 G with r2_4|b2_4
                    · exact Or.inl (fast9 632770029345 0 1 8 6 7 3 2 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_6 G r6_8) (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_4 r4_9 (r9_0 G r0_9))
                    · rcases e34 G with r3_10|b3_10
                      · rcases e21 G with r2_5|b2_5
                        · exact Or.inl (fast9 632777893665 0 1 8 6 7 3 2 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_6 G r6_8) (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_5 r5_9 (r9_0 G r0_9))
                        · rcases e59 G with r9_11|b9_11
                          · exact Or.inl (fast9 149066839253025 0 1 8 6 7 3 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_6 G r6_8) (r6_7 G) (r7_3 G r3_7) r3_10 (r10_11 G) (r11_9 G r9_11) (r9_0 G r0_9))
                          · exact Or.inr (fast10 141221363475745 0 1 5 4 2 3 9 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_9 b9_11 (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
                      · exact Or.inr (fast10 148436908533025 0 1 5 4 2 3 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
                  · exact Or.inr (fast10 148711786173985 0 1 5 9 3 2 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_9 (b9_3 G b3_9) (b3_2 G) b2_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
                · exact Or.inr (fast10 372210418465 0 1 2 3 9 8 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
              · exact Or.inr (fast10 141083924522785 0 1 5 4 9 3 2 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_3 G b3_9) (b3_2 G) b2_11 (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
      · rcases e41 G with r4_11|b4_11
        · rcases e37 G with r4_7|b4_7
          · rcases e10 G with r1_2|b1_2
            · exact Or.inl (fast9 123799479927585 0 1 2 3 7 4 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_7 (r7_4 G r4_7) r4_11 (r11_8 G r8_11) (r8_9 G) (r9_0 G r0_9))
            · rcases e46 G with r5_10|b5_10
              · rcases e1 G with r0_3|b0_3
                · exact Or.inl (fast9 5787475218465 0 1 8 9 10 5 4 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) r9_10 (r10_5 G r5_10) (r5_4 G) r4_7 (r7_3 G r3_7) (r3_0 G r0_3))
                · rcases e55 G with r7_11|b7_11
                  · rcases e4 G with r0_6|b0_6
                    · exact Or.inl (fast9 5787626176545 0 1 8 9 10 5 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) r9_10 (r10_5 G r5_10) (r5_4 G) r4_7 (r7_6 G) (r6_0 G r0_6))
                    · rcases e39 G with r4_9|b4_9
                      · exact Or.inl (fast9 95190441787425 0 1 8 7 11 10 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_7 G r7_8) r7_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) r4_9 (r9_0 G r0_9))
                      · exact Or.inr (fast10 167469536012065 0 1 5 4 9 3 2 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_3 G b3_9) (b3_2 G) b2_10 (b10_11 G) (b11_6 G b6_11) (b6_0 G b0_6))
                  · exact Or.inr (fast10 93013539857185 0 1 2 10 11 7 6 8 9 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) b6_8 (b8_9 G) (b9_3 G b3_9) (b3_0 G b0_3))
              · exact Or.inr (fast10 92938901166625 0 1 5 10 11 6 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_10 (b10_11 G) (b11_6 G b6_11) b6_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
          · exact Or.inr (fast10 581266872865 0 1 5 4 7 6 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_7 (b7_6 G) b6_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
        · exact Or.inr (fast10 88540854917665 0 1 5 4 11 6 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_6 G b6_11) b6_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
    · exact Or.inr (fast10 95219494389520 1 5 4 6 11 10 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_6 b6_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_9 (b9_8 G) (b8_1 G b1_8))
  · exact Or.inr (fast10 113936979761185 0 1 5 4 6 11 10 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 b6_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_9 (b9_0 G b0_9))

theorem b910_751 (b0_2 : G.blue 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (b1_5 : G.blue 1 5) (b3_7 : G.blue 3 7) (r9_11 : G.red 9 11) (r0_8 : G.red 0 8) (r4_10 : G.red 4 10) (r3_9 : G.red 3 9) (r1_11 : G.red 1 11) (b2_5 : G.blue 2 5) (b2_4 : G.blue 2 4) (r6_8 : G.red 6 8) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e43 G with r5_7|b5_7
  · exact Or.inl (fast9 57215279235105 0 1 11 10 4 5 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) r5_7 (r7_6 G) r6_8 (r8_0 G r0_8))
  · rcases e23 G with r2_7|b2_7
    · exact Or.inl (fast9 53092104033825 0 1 11 9 3 2 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_9 G r9_11) (r9_3 G r3_9) (r3_2 G) r2_7 (r7_6 G) r6_8 (r8_0 G r0_8))
    · rcases e8 G with r0_10|b0_10
      · rcases e29 G with r3_5|b3_5
        · exact Or.inl (fast9 57763021811745 0 1 11 10 4 5 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) (r5_3 G r3_5) r3_9 (r9_8 G) (r8_0 G r0_8))
        · rcases e49 G with r6_9|b6_9
          · rcases e37 G with r4_7|b4_7
            · exact Or.inl (fast9 62970495762465 0 1 11 9 8 6 7 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_9 G r9_11) (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_4 G r4_7) r4_10 (r10_0 G r0_10))
            · rcases e42 G with r5_6|b5_6
              · exact Or.inl (fast9 62968624054305 0 1 11 9 8 6 5 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_9 G r9_11) (r9_8 G) (r8_6 G r6_8) (r6_5 G r5_6) (r5_4 G) r4_10 (r10_0 G r0_10))
              · rcases e34 G with r3_10|b3_10
                · rcases e55 G with r7_11|b7_11
                  · exact Or.inl (fast9 63180126584865 0 1 11 7 6 8 9 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_7 G r7_11) (r7_6 G) r6_8 (r8_9 G) (r9_3 G r3_9) r3_10 (r10_0 G r0_10))
                  · rcases e15 G with r1_7|b1_7
                    · rcases e22 G with r2_6|b2_6
                      · exact Or.inl (fast9 10411873166625 0 1 7 6 2 3 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_9 (r9_8 G) r8_10 (r10_0 G r0_10))
                      · rcases e32 G with r3_8|b3_8
                        · exact Or.inl (fast9 151136476618785 0 1 7 6 8 3 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_8 (r8_3 G r3_8) r3_9 r9_11 (r11_10 G) (r10_0 G r0_10))
                        · rcases e58 G with r9_10|b9_10
                          · rcases e39 G with r4_9|b4_9
                            · rcases e57 G with r8_11|b8_11
                              · exact Or.inl (fast9 148817194278945 0 1 7 6 9 3 10 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_9 (r9_3 G r3_9) r3_10 (r10_11 G) (r11_8 G r8_11) (r8_0 G r0_8))
                              · exact Or.inr (fast10 123181359995425 0 1 5 4 6 7 11 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_8 G b8_11) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                            · exact Or.inr (fast10 371669105185 0 1 5 4 9 8 3 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_8 G) (b8_3 G b3_8) b3_7 (b7_6 G) (b6_2 G b2_6) (b2_0 G b0_2))
                          · exact Or.inr (fast10 95074472991265 0 1 5 7 11 10 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_7 b7_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                    · rcases e26 G with r2_10|b2_10
                      · exact Or.inl (fast9 57694429930785 0 1 11 10 2 3 9 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_2 G r2_10) (r2_3 G) r3_9 (r9_6 G r6_9) r6_8 (r8_0 G r0_8))
                      · rcases e44 G with r5_8|b5_8
                        · rcases e1 G with r0_3|b0_3
                          · exact Or.inl (fast9 61869010685985 0 1 11 9 8 5 4 10 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_9 G r9_11) (r9_8 G) (r8_5 G r5_8) (r5_4 G) r4_10 (r10_3 G r3_10) (r3_0 G r0_3))
                          · exact Or.inr (fast10 131943093283105 0 1 5 4 6 7 11 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) (b3_0 G b0_3))
                        · rcases e58 G with r9_10|b9_10
                          · rcases e7 G with r0_9|b0_9
                            · rcases e53 G with r7_9|b7_9
                              · exact Or.inl (fast9 57627589496865 0 1 11 10 3 9 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_3 G r3_10) r3_9 (r9_7 G r7_9) (r7_6 G) r6_8 (r8_0 G r0_8))
                              · rcases e57 G with r8_11|b8_11
                                · rcases e30 G with r3_6|b3_6
                                  · rcases e10 G with r1_2|b1_2
                                    · exact Or.inl (fast9 151139983049505 0 1 2 3 6 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_6 r6_8 (r8_9 G) r9_11 (r11_10 G) (r10_0 G r0_10))
                                    · rcases e28 G with r3_4|b3_4
                                      · exact Or.inl (fast9 57827557466145 0 1 11 10 4 3 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_4 G r4_10) (r4_3 G r3_4) r3_6 r6_8 (r8_9 G) (r9_0 G r0_9))
                                      · exact Or.inr (fast10 362509015585 0 1 5 8 9 7 6 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
                                  · exact Or.inr (fast10 297299057185 0 1 7 9 8 5 4 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_6 (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
                                · exact Or.inr (fast10 151076820224545 0 1 5 4 7 9 8 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_7 b7_9 (b9_8 G) b8_11 (b11_10 G) (b10_2 G b2_10) (b2_0 G b0_2))
                            · exact Or.inr (fast10 726730634785 0 1 7 6 4 2 3 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_2 G b2_4) (b2_3 G) b3_5 b5_8 (b8_9 G) (b9_0 G b0_9))
                          · exact Or.inr (fast10 130105299999265 0 1 5 8 9 10 11 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_8 (b8_9 G) b9_10 (b10_11 G) (b11_7 G b7_11) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
                · rcases e55 G with r7_11|b7_11
                  · rcases e41 G with r4_11|b4_11
                    · rcases e17 G with r1_9|b1_9
                      · exact Or.inl (fast9 133265940283425 0 1 9 8 6 7 11 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) r7_11 (r11_4 G r4_11) r4_10 (r10_0 G r0_10))
                      · rcases e44 G with r5_8|b5_8
                        · exact Or.inl (fast9 62699098079265 0 1 11 7 6 8 5 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_7 G r7_11) (r7_6 G) r6_8 (r8_5 G r5_8) (r5_4 G) r4_10 (r10_0 G r0_10))
                        · exact Or.inr (fast10 225608899105 0 1 9 8 5 4 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
                    · exact Or.inr (fast10 131942808197665 0 1 5 6 7 4 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_6 (b6_7 G) (b7_4 G b4_7) b4_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
                  · exact Or.inr (fast10 131943093279265 0 1 5 4 6 7 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
          · rcases e54 G with r7_10|b7_10
            · rcases e38 G with r4_8|b4_8
              · rcases e10 G with r1_2|b1_2
                · exact Or.inl (fast9 10267236778785 0 1 2 3 9 8 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) r7_10 (r10_0 G r0_10))
                · rcases e47 G with r5_11|b5_11
                  · exact Or.inl (fast9 62700202033185 0 1 11 5 4 8 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_5 G r5_11) (r5_4 G) r4_8 (r8_6 G r6_8) (r6_7 G) r7_10 (r10_0 G r0_10))
                  · rcases e2 G with r0_4|b0_4
                    · exact Or.inl (fast9 61870984200225 0 1 11 9 8 6 7 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_9 G r9_11) (r9_8 G) (r8_6 G r6_8) (r6_7 G) r7_10 (r10_4 G r4_10) (r4_0 G r0_4))
                    · rcases e16 G with r1_8|b1_8
                      · rcases e24 G with r2_8|b2_8
                        · rcases e34 G with r3_10|b3_10
                          · rcases e3 G with r0_5|b0_5
                            · exact Or.inl (fast9 53081510794785 0 1 11 9 3 2 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_9 G r9_11) (r9_3 G r3_9) (r3_2 G) r2_8 (r8_4 G r4_8) (r4_5 G) (r5_0 G r0_5))
                            · rcases e5 G with r0_7|b0_7
                              · exact Or.inl (fast9 132369013036065 0 1 8 2 3 9 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) (r2_3 G) r3_9 r9_11 (r11_10 G) (r10_7 G r7_10) (r7_0 G r0_7))
                              · rcases e35 G with r3_11|b3_11
                                · exact Or.inl (fast9 62700197528865 0 1 11 3 2 8 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) (r3_2 G) r2_8 (r8_6 G r6_8) (r6_7 G) r7_10 (r10_0 G r0_10))
                                · rcases e17 G with r1_9|b1_9
                                  · exact Or.inl (fast9 10129797825825 0 1 9 3 2 8 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) (r3_2 G) r2_8 (r8_6 G r6_8) (r6_7 G) r7_10 (r10_0 G r0_10))
                                  · exact Or.inr (fast10 140945066194465 0 1 9 6 7 2 3 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_6 G b6_9) (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_11 (b11_5 G b5_11) (b5_4 G) (b4_0 G b0_4))
                          · exact Or.inr (fast10 111052980896545 0 1 2 3 10 11 5 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_10 (b10_11 G) (b11_5 G b5_11) b5_7 (b7_6 G) (b6_4 G b4_6) (b4_0 G b0_4))
                        · exact Or.inr (fast10 362767090465 0 1 2 8 9 6 7 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_3 G b3_7) b3_5 (b5_4 G) (b4_0 G b0_4))
                      · exact Or.inr (fast10 290001951265 0 1 8 9 6 4 5 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_6 G b6_9) (b6_4 G b4_6) (b4_5 G) b5_7 (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
              · exact Or.inr (fast10 436060068385 0 1 5 4 8 9 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
            · rcases e27 G with r2_11|b2_11
              · rcases e38 G with r4_8|b4_8
                · exact Or.inl (fast9 63114544960545 0 1 11 2 3 9 8 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_2 G r2_11) (r2_3 G) r3_9 (r9_8 G) (r8_4 G r4_8) r4_10 (r10_0 G r0_10))
                · exact Or.inr (fast10 436060068385 0 1 5 4 8 9 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
              · rcases e16 G with r1_8|b1_8
                · rcases e44 G with r5_8|b5_8
                  · rcases e1 G with r0_3|b0_3
                    · exact Or.inl (fast9 130305017352225 0 1 8 5 4 10 11 9 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_5 G r5_8) (r5_4 G) r4_10 (r10_11 G) (r11_9 G r9_11) (r9_3 G r3_9) (r3_0 G r0_3))
                    · exact Or.inr (fast10 148435767699745 0 1 5 4 6 7 10 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) (b3_0 G b0_3))
                  · exact Or.inr (fast10 167488527534625 0 1 5 8 9 6 7 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) b7_10 (b10_11 G) (b11_2 G b2_11) (b2_0 G b0_2))
                · exact Or.inr (fast10 290001951265 0 1 8 9 6 4 5 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_6 G b6_9) (b6_4 G b4_6) (b4_5 G) b5_7 (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
      · rcases e27 G with r2_11|b2_11
        · rcases e49 G with r6_9|b6_9
          · rcases e32 G with r3_8|b3_8
            · rcases e5 G with r0_7|b0_7
              · exact Or.inl (fast9 53285914432545 0 1 11 2 3 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_2 G r2_11) (r2_3 G) r3_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_0 G r0_7))
              · rcases e45 G with r5_9|b5_9
                · exact Or.inl (fast9 57694302339105 0 1 11 10 4 5 9 3 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) r5_9 (r9_3 G r3_9) r3_8 (r8_0 G r0_8))
                · rcases e55 G with r7_11|b7_11
                  · rcases e29 G with r3_5|b3_5
                    · exact Or.inl (fast9 61611312632865 0 1 11 2 3 5 4 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_2 G r2_11) (r2_3 G) r3_5 (r5_4 G) r4_10 (r10_8 G r8_10) (r8_0 G r0_8))
                    · rcases e18 G with r1_10|b1_10
                      · exact Or.inl (fast9 74187104347425 0 1 10 11 2 3 9 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) r3_9 (r9_6 G r6_9) r6_8 (r8_0 G r0_8))
                      · rcases e57 G with r8_11|b8_11
                        · rcases e47 G with r5_11|b5_11
                          · rcases e37 G with r4_7|b4_7
                            · exact Or.inl (fast9 53366701228065 0 1 11 5 4 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_5 G r5_11) (r5_4 G) r4_7 (r7_6 G) r6_9 (r9_8 G) (r8_0 G r0_8))
                            · rcases e51 G with r6_11|b6_11
                              · rcases e58 G with r9_10|b9_10
                                · rcases e15 G with r1_7|b1_7
                                  · exact Or.inl (fast9 141120612886305 0 1 7 6 9 3 2 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_9 (r9_3 G r3_9) (r3_2 G) r2_11 (r11_8 G r8_11) (r8_0 G r0_8))
                                  · rcases e42 G with r5_6|b5_6
                                    · exact Or.inl (fast9 61061622792225 0 1 11 6 5 4 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_6 G r6_11) (r6_5 G r5_6) (r5_4 G) r4_10 (r10_9 G r9_10) (r9_8 G) (r8_0 G r0_8))
                                    · rcases e35 G with r3_11|b3_11
                                      · rcases e10 G with r1_2|b1_2
                                        · exact Or.inl (fast9 141121720173345 0 1 2 3 9 6 7 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_9 (r9_6 G r6_9) (r6_7 G) r7_11 (r11_8 G r8_11) (r8_0 G r0_8))
                                        · rcases e41 G with r4_11|b4_11
                                          · rcases e3 G with r0_5|b0_5
                                            · exact Or.inl (fast9 60498919314465 0 1 11 2 3 8 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_2 G r2_11) (r2_3 G) r3_8 r8_10 (r10_4 G r4_10) (r4_5 G) (r5_0 G r0_5))
                                            · rcases e26 G with r2_10|b2_10
                                              · exact Or.inl (fast9 58862527084065 0 1 11 4 10 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_4 G r4_11) r4_10 (r10_2 G r2_10) (r2_3 G) r3_9 (r9_8 G) (r8_0 G r0_8))
                                              · rcases e24 G with r2_8|b2_8
                                                · exact Or.inl (fast9 53228687357985 0 1 11 7 6 9 3 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_7 G r7_11) (r7_6 G) r6_9 (r9_3 G r3_9) (r3_2 G) r2_8 (r8_0 G r0_8))
                                                · exact Or.inr (fast10 11511391389985 0 1 7 6 4 5 9 8 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) (b8_2 G b2_8) b2_10 (b10_0 G b0_10))
                                          · exact Or.inr (fast10 169326776173345 0 1 2 3 5 6 7 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 b5_6 (b6_7 G) (b7_4 G b4_7) b4_11 (b11_10 G) (b10_0 G b0_10))
                                      · exact Or.inr (fast10 169326488618785 0 1 5 4 6 7 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_11 (b11_10 G) (b10_0 G b0_10))
                                · exact Or.inr (fast10 3575683389985 0 1 10 9 5 4 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_9 G b9_10) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
                              · exact Or.inr (fast10 169326807500065 0 1 5 3 2 4 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_3 G b3_5) (b3_2 G) b2_4 b4_7 (b7_6 G) b6_11 (b11_10 G) (b10_0 G b0_10))
                          · exact Or.inr (fast10 73670120204065 0 1 10 11 5 3 2 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_5 G b5_11) (b5_3 G b3_5) (b3_2 G) b2_4 b4_6 (b6_7 G) (b7_0 G b0_7))
                        · exact Or.inr (fast10 74103762491425 0 1 10 11 8 9 5 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_5 G b5_9) (b5_2 G b2_5) (b2_3 G) b3_7 (b7_0 G b0_7))
                  · rcases e11 G with r1_3|b1_3
                    · rcases e30 G with r3_6|b3_6
                      · rcases e24 G with r2_8|b2_8
                        · rcases e37 G with r4_7|b4_7
                          · exact Or.inl (fast9 57214987763745 0 1 11 10 4 7 6 3 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_4 G r4_10) r4_7 (r7_6 G) (r6_3 G r3_6) r3_8 (r8_0 G r0_8))
                          · rcases e42 G with r5_6|b5_6
                            · exact Or.inl (fast9 57213383442465 0 1 11 10 4 5 6 3 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) r5_6 (r6_3 G r3_6) r3_8 (r8_0 G r0_8))
                            · rcases e17 G with r1_9|b1_9
                              · exact Or.inl (fast9 132186275599905 0 1 9 6 3 2 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) (r6_3 G r3_6) (r3_2 G) r2_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                              · exact Or.inr (fast10 169533101143585 0 1 9 5 4 2 3 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_5 G b5_9) (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_7 b7_11 (b11_10 G) (b10_0 G b0_10))
                        · exact Or.inr (fast10 169623294080545 0 1 5 9 8 2 3 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_7 b7_11 (b11_10 G) (b10_0 G b0_10))
                      · exact Or.inr (fast10 169327059035425 0 1 5 4 2 3 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_6 (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
                    · exact Or.inr (fast10 169327061251105 0 1 3 2 5 4 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_5 (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
            · rcases e53 G with r7_9|b7_9
              · exact Or.inl (fast9 53229542986785 0 1 11 2 3 9 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_2 G r2_11) (r2_3 G) r3_9 (r9_7 G r7_9) (r7_6 G) r6_8 (r8_0 G r0_8))
              · exact Or.inr (fast10 517094021665 0 1 5 4 6 7 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
          · rcases e44 G with r5_8|b5_8
            · rcases e11 G with r1_3|b1_3
              · exact Or.inl (fast9 94596663555105 0 1 3 2 11 10 4 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) r5_8 (r8_0 G r0_8))
              · rcases e55 G with r7_11|b7_11
                · rcases e57 G with r8_11|b8_11
                  · rcases e47 G with r5_11|b5_11
                    · rcases e58 G with r9_10|b9_10
                      · rcases e10 G with r1_2|b1_2
                        · exact Or.inl (fast9 6979330720545 0 1 2 3 9 10 4 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_9 r9_10 (r10_4 G r4_10) (r4_5 G) r5_8 (r8_0 G r0_8))
                        · rcases e32 G with r3_8|b3_8
                          · rcases e22 G with r2_6|b2_6
                            · exact Or.inl (fast9 53366126310945 0 1 11 7 6 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_7 G r7_11) (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_9 (r9_8 G) (r8_0 G r0_8))
                            · rcases e2 G with r0_4|b0_4
                              · exact Or.inl (fast9 62079457907745 0 1 11 2 3 8 9 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_2 G r2_11) (r2_3 G) r3_8 (r8_9 G) r9_10 (r10_4 G r4_10) (r4_0 G r0_4))
                              · rcases e51 G with r6_11|b6_11
                                · rcases e37 G with r4_7|b4_7
                                  · exact Or.inl (fast9 61062959726625 0 1 11 6 7 4 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_6 G r6_11) (r6_7 G) (r7_4 G r4_7) r4_10 (r10_9 G r9_10) (r9_8 G) (r8_0 G r0_8))
                                  · rcases e24 G with r2_8|b2_8
                                    · rcases e42 G with r5_6|b5_6
                                      · exact Or.inl (fast9 61061622792225 0 1 11 6 5 4 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_6 G r6_11) (r6_5 G r5_6) (r5_4 G) r4_10 (r10_9 G r9_10) (r9_8 G) (r8_0 G r0_8))
                                      · rcases e16 G with r1_8|b1_8
                                        · rcases e3 G with r0_5|b0_5
                                          · exact Or.inl (fast9 8121793139745 0 1 8 2 3 9 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) (r2_3 G) r3_9 r9_10 (r10_4 G r4_10) (r4_5 G) (r5_0 G r0_5))
                                          · rcases e5 G with r0_7|b0_7
                                            · exact Or.inl (fast9 148861687452705 0 1 8 2 3 9 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) (r2_3 G) r3_9 r9_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
                                            · rcases e1 G with r0_3|b0_3
                                              · exact Or.inl (fast9 129755261540385 0 1 8 5 4 10 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_5 G r5_8) (r5_4 G) r4_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) (r3_0 G r0_3))
                                              · rcases e38 G with r4_8|b4_8
                                                · rcases e52 G with r7_8|b7_8
                                                  · rcases e4 G with r0_6|b0_6
                                                    · exact Or.inl (fast9 148859422528545 0 1 8 2 3 9 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) (r2_3 G) r3_9 r9_10 (r10_11 G) (r11_6 G r6_11) (r6_0 G r0_6))
                                                    · rcases e41 G with r4_11|b4_11
                                                      · rcases e30 G with r3_6|b3_6
                                                        · exact Or.inl (fast9 57559121682465 0 1 11 10 9 3 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_9 G r9_10) (r9_3 G r3_9) r3_6 (r6_7 G) r7_8 (r8_0 G r0_8))
                                                        · rcases e35 G with r3_11|b3_11
                                                          · rcases e29 G with r3_5|b3_5
                                                            · exact Or.inl (fast9 61611312632865 0 1 11 2 3 5 4 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_2 G r2_11) (r2_3 G) r3_5 (r5_4 G) r4_10 (r10_8 G r8_10) (r8_0 G r0_8))
                                                            · rcases e9 G with r0_11|b0_11
                                                              · rcases e14 G with r1_6|b1_6
                                                                · exact Or.inl (fast9 158902029153825 0 1 6 7 8 2 3 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_8 (r8_2 G r2_8) (r2_3 G) r3_9 r9_11 (r11_0 G r0_11))
                                                                · rcases e15 G with r1_7|b1_7
                                                                  · exact Or.inl (fast9 158901777495585 0 1 7 6 8 2 3 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_8 (r8_2 G r2_8) (r2_3 G) r3_9 r9_11 (r11_0 G r0_11))
                                                                  · rcases e45 G with r5_9|b5_9
                                                                    · exact Or.inl (fast9 158754884047905 0 1 8 2 3 9 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) (r2_3 G) r3_9 (r9_5 G r5_9) (r5_4 G) r4_11 (r11_0 G r0_11))
                                                                    · rcases e26 G with r2_10|b2_10
                                                                      · exact Or.inl (fast9 164939637933345 0 1 8 3 2 10 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_3 G r3_8) (r3_2 G) r2_10 (r10_4 G r4_10) (r4_5 G) r5_11 (r11_0 G r0_11))
                                                                      · rcases e17 G with r1_9|b1_9
                                                                        · exact Or.inl (fast9 158561611498785 0 1 9 3 2 8 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) (r3_2 G) r2_8 (r8_4 G r4_8) (r4_5 G) r5_11 (r11_0 G r0_11))
                                                                        · exact Or.inr (fast10 11203258976545 0 1 9 5 4 6 7 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_10 (b10_0 G b0_10))
                                                              · rcases e54 G with r7_10|b7_10
                                                                · exact Or.inl (fast9 59414300393505 0 1 11 5 4 10 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_5 G r5_11) (r5_4 G) r4_10 (r10_7 G r7_10) (r7_6 G) r6_8 (r8_0 G r0_8))
                                                                · exact Or.inr (fast10 185819735671585 0 1 2 3 5 4 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
                                                          · exact Or.inr (fast10 169326775927585 0 1 2 4 5 6 7 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_4 (b4_5 G) b5_6 (b6_7 G) (b7_3 G b3_7) b3_11 (b11_10 G) (b10_0 G b0_10))
                                                      · exact Or.inr (fast10 169326241399585 0 1 2 3 7 6 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_11 (b11_10 G) (b10_0 G b0_10))
                                                  · exact Or.inr (fast10 508293628705 0 1 2 3 7 8 9 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 b7_8 (b8_9 G) (b9_6 G b6_9) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                                                · exact Or.inr (fast10 516850008865 0 1 2 3 7 6 9 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 (b7_6 G) b6_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_0 G b0_5))
                                        · exact Or.inr (fast10 290004301345 0 1 8 9 6 2 3 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_6 G b6_9) (b6_2 G b2_6) (b2_3 G) b3_7 (b7_5 G b5_7) (b5_4 G) (b4_0 G b0_4))
                                    · exact Or.inr (fast10 436066726945 0 1 3 2 8 9 6 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_5 G b5_7) (b5_4 G) (b4_0 G b0_4))
                                · exact Or.inr (fast10 169326273839905 0 1 2 3 7 5 4 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 (b7_5 G b5_7) (b5_4 G) b4_6 b6_11 (b11_10 G) (b10_0 G b0_10))
                          · exact Or.inr (fast10 362765957665 0 1 3 8 9 6 7 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_5 G b5_7) (b5_4 G) (b4_2 G b2_4) (b2_0 G b0_2))
                      · exact Or.inr (fast10 11615611466785 0 1 3 2 4 5 7 6 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_4 (b4_5 G) b5_7 (b7_6 G) b6_9 b9_10 (b10_0 G b0_10))
                    · exact Or.inr (fast10 169326779118625 0 1 3 2 4 6 7 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_4 b4_6 (b6_7 G) (b7_5 G b5_7) b5_11 (b11_10 G) (b10_0 G b0_10))
                  · exact Or.inr (fast10 169840287757345 0 1 3 2 4 6 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_4 b4_6 b6_9 (b9_8 G) b8_11 (b11_10 G) (b10_0 G b0_10))
                · exact Or.inr (fast10 169327061251105 0 1 3 2 5 4 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_5 (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
            · rcases e12 G with r1_4|b1_4
              · exact Or.inl (fast9 92947387479585 0 1 4 10 11 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) r3_9 (r9_8 G) (r8_0 G r0_8))
              · exact Or.inr (fast10 436061051425 0 1 4 5 8 9 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
        · exact Or.inr (fast10 169326488614945 0 1 5 4 6 7 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_11 (b11_10 G) (b10_0 G b0_10))

theorem b910_752 (b0_2 : G.blue 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (b1_5 : G.blue 1 5) (b3_7 : G.blue 3 7) (r9_11 : G.red 9 11) (r0_8 : G.red 0 8) (r4_10 : G.red 4 10) (r3_9 : G.red 3 9) (r1_11 : G.red 1 11) (_b2_5 : G.blue 2 5) (b2_4 : G.blue 2 4) (b6_8 : G.blue 6 8) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e53 G with r7_9|b7_9
  · rcases e39 G with r4_9|b4_9
    · rcases e42 G with r5_6|b5_6
      · rcases e7 G with r0_9|b0_9
        · exact Or.inl (fast9 57795351478305 0 1 11 10 4 5 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) r5_6 (r6_7 G) r7_9 (r9_0 G r0_9))
        · exact Or.inr (fast10 727866172705 0 1 5 4 2 3 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_7 (b7_6 G) b6_8 (b8_9 G) (b9_0 G b0_9))
      · rcases e8 G with r0_10|b0_10
        · rcases e29 G with r3_5|b3_5
          · exact Or.inl (fast9 57763021811745 0 1 11 10 4 5 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) (r5_3 G r3_5) r3_9 (r9_8 G) (r8_0 G r0_8))
          · rcases e43 G with r5_7|b5_7
            · exact Or.inl (fast9 57764900831265 0 1 11 10 4 5 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) r5_7 r7_9 (r9_8 G) (r8_0 G r0_8))
            · rcases e27 G with r2_11|b2_11
              · rcases e17 G with r1_9|b1_9
                · rcases e30 G with r3_6|b3_6
                  · exact Or.inl (fast9 150840409089825 0 1 9 7 6 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_7 G r7_9) (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_11 (r11_10 G) (r10_0 G r0_10))
                  · rcases e22 G with r2_6|b2_6
                    · exact Or.inl (fast9 132187366098465 0 1 9 7 6 2 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_7 G r7_9) (r7_6 G) (r6_2 G r2_6) r2_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                    · rcases e3 G with r0_5|b0_5
                      · exact Or.inl (fast9 113455866070305 0 1 9 3 2 11 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) (r3_2 G) r2_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) (r5_0 G r0_5))
                      · rcases e47 G with r5_11|b5_11
                        · exact Or.inl (fast9 115654887228705 0 1 9 3 2 11 5 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) (r3_2 G) r2_11 (r11_5 G r5_11) (r5_4 G) r4_10 (r10_0 G r0_10))
                        · rcases e34 G with r3_10|b3_10
                          · exact Or.inl (fast9 59962038899745 0 1 11 2 3 10 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_2 G r2_11) (r2_3 G) r3_10 (r10_4 G r4_10) r4_9 (r9_8 G) (r8_0 G r0_8))
                          · rcases e12 G with r1_4|b1_4
                            · exact Or.inl (fast9 132254928164385 0 1 4 9 3 2 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_9 (r9_3 G r3_9) (r3_2 G) r2_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                            · exact Or.inr (fast10 94560302889505 0 1 4 5 11 10 3 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_11 (b11_10 G) (b10_3 G b3_10) b3_7 (b7_6 G) (b6_2 G b2_6) (b2_0 G b0_2))
                · exact Or.inr (fast10 225577441825 0 1 9 8 6 4 5 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_6 G b6_8) (b6_4 G b4_6) (b4_5 G) b5_7 (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
              · rcases e58 G with r9_10|b9_10
                · rcases e54 G with r7_10|b7_10
                  · rcases e22 G with r2_6|b2_6
                    · exact Or.inl (fast9 62949305636385 0 1 11 9 3 2 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_9 G r9_11) (r9_3 G r3_9) (r3_2 G) r2_6 (r6_7 G) r7_10 (r10_0 G r0_10))
                    · rcases e50 G with r6_10|b6_10
                      · rcases e10 G with r1_2|b1_2
                        · exact Or.inl (fast9 9180073181985 0 1 2 3 9 7 6 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_9 (r9_7 G r7_9) (r7_6 G) r6_10 (r10_8 G r8_10) (r8_0 G r0_8))
                        · rcases e7 G with r0_9|b0_9
                          · rcases e23 G with r2_7|b2_7
                            · exact Or.inl (fast9 62949053978145 0 1 11 9 3 2 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_9 G r9_11) (r9_3 G r3_9) (r3_2 G) r2_7 (r7_6 G) r6_10 (r10_0 G r0_10))
                            · rcases e47 G with r5_11|b5_11
                              · exact Or.inl (fast9 63086497431585 0 1 11 5 4 9 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_5 G r5_11) (r5_4 G) r4_9 (r9_7 G r7_9) (r7_6 G) r6_10 (r10_0 G r0_10))
                              · rcases e2 G with r0_4|b0_4
                                · rcases e44 G with r5_8|b5_8
                                  · exact Or.inl (fast9 57626927235105 0 1 11 10 7 9 4 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_7 G r7_10) r7_9 (r9_4 G r4_9) (r4_5 G) r5_8 (r8_0 G r0_8))
                                  · rcases e57 G with r8_11|b8_11
                                    · exact Or.inl (fast9 61935157051425 0 1 11 8 9 7 6 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_8 G r8_11) (r8_9 G) (r9_7 G r7_9) (r7_6 G) r6_10 (r10_4 G r4_10) (r4_0 G r0_4))
                                    · rcases e18 G with r1_10|b1_10
                                      · rcases e46 G with r5_10|b5_10
                                        · exact Or.inl (fast9 60749469253665 0 1 11 9 7 6 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_9 G r9_11) (r9_7 G r7_9) (r7_6 G) r6_10 (r10_5 G r5_10) (r5_4 G) (r4_0 G r0_4))
                                        · exact Or.inr (fast10 92387014646305 0 1 5 10 11 8 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_10 (b10_11 G) (b11_8 G b8_11) (b8_6 G b6_8) (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
                                      · exact Or.inr (fast10 73669549660705 0 1 10 11 5 4 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
                                · rcases e17 G with r1_9|b1_9
                                  · rcases e45 G with r5_9|b5_9
                                    · rcases e18 G with r1_10|b1_10
                                      · rcases e37 G with r4_7|b4_7
                                        · exact Or.inl (fast9 9042638733345 0 1 9 5 4 7 6 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_5 G r5_9) (r5_4 G) r4_7 (r7_6 G) r6_10 (r10_8 G r8_10) (r8_0 G r0_8))
                                        · rcases e34 G with r3_10|b3_10
                                          · rcases e24 G with r2_8|b2_8
                                            · exact Or.inl (fast9 6841887455265 0 1 9 5 4 10 3 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_5 G r5_9) (r5_4 G) r4_10 (r10_3 G r3_10) (r3_2 G) r2_8 (r8_0 G r0_8))
                                            · rcases e25 G with r2_9|b2_9
                                              · rcases e30 G with r3_6|b3_6
                                                · exact Or.inl (fast9 9042885891105 0 1 9 2 3 6 7 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) (r2_3 G) r3_6 (r6_7 G) r7_10 (r10_8 G r8_10) (r8_0 G r0_8))
                                                · rcases e26 G with r2_10|b2_10
                                                  · rcases e44 G with r5_8|b5_8
                                                    · exact Or.inl (fast9 6841891771425 0 1 9 2 3 10 4 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) (r2_3 G) r3_10 (r10_4 G r4_10) (r4_5 G) r5_8 (r8_0 G r0_8))
                                                    · rcases e49 G with r6_9|b6_9
                                                      · rcases e35 G with r3_11|b3_11
                                                        · exact Or.inl (fast9 63084487525665 0 1 11 3 2 9 5 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) (r3_2 G) r2_9 (r9_5 G r5_9) (r5_4 G) r4_10 (r10_0 G r0_10))
                                                        · rcases e46 G with r5_10|b5_10
                                                          · rcases e55 G with r7_11|b7_11
                                                            · exact Or.inl (fast9 63085637306145 0 1 11 7 6 9 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_7 G r7_11) (r7_6 G) r6_9 (r9_2 G r2_9) (r2_3 G) r3_10 (r10_0 G r0_10))
                                                            · exact Or.inr (fast10 87997028123425 0 1 2 3 11 7 6 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_11 (b11_7 G b7_11) (b7_6 G) b6_8 (b8_5 G b5_8) (b5_4 G) (b4_0 G b0_4))
                                                          · exact Or.inr (fast10 94560558138145 0 1 2 3 11 10 5 6 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_11 (b11_10 G) (b10_5 G b5_10) b5_6 (b6_7 G) (b7_4 G b4_7) (b4_0 G b0_4))
                                                      · exact Or.inr (fast10 509362193185 0 1 2 3 5 8 9 6 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 b5_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_4 G b4_7) (b4_0 G b0_4))
                                                  · exact Or.inr (fast10 75868856284705 0 1 5 11 10 2 3 6 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_6 (b6_7 G) (b7_4 G b4_7) (b4_0 G b0_4))
                                              · exact Or.inr (fast10 298342581025 0 1 2 9 8 6 7 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_3 G b3_7) b3_5 (b5_4 G) (b4_0 G b0_4))
                                          · exact Or.inr (fast10 111053232554785 0 1 2 3 10 11 5 6 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_10 (b10_11 G) (b11_5 G b5_11) b5_6 (b6_7 G) (b7_4 G b4_7) (b4_0 G b0_4))
                                      · exact Or.inr (fast10 73669585560865 0 1 10 11 2 3 5 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_5 b5_7 (b7_6 G) (b6_4 G b4_6) (b4_0 G b0_4))
                                    · exact Or.inr (fast10 581273535265 0 1 2 3 7 6 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 (b7_6 G) b6_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))
                                  · exact Or.inr (fast10 225579791905 0 1 9 8 6 2 3 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_6 G b6_8) (b6_2 G b2_6) (b2_3 G) b3_7 (b7_5 G b5_7) (b5_4 G) (b4_0 G b0_4))
                          · exact Or.inr (fast10 727332635425 0 1 2 3 7 5 4 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 (b7_5 G b5_7) (b5_4 G) b4_6 b6_8 (b8_9 G) (b9_0 G b0_9))
                      · rcases e12 G with r1_4|b1_4
                        · rcases e41 G with r4_11|b4_11
                          · rcases e4 G with r0_6|b0_6
                            · exact Or.inl (fast9 78436991434785 0 1 4 11 9 8 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_11 (r11_9 G r9_11) (r9_8 G) r8_10 (r10_7 G r7_10) (r7_6 G) (r6_0 G r0_6))
                            · rcases e45 G with r5_9|b5_9
                              · rcases e14 G with r1_6|b1_6
                                · exact Or.inl (fast9 132324771889185 0 1 6 7 9 4 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_9 (r9_4 G r4_9) r4_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                                · rcases e51 G with r6_11|b6_11
                                  · exact Or.inl (fast9 150978422833185 0 1 4 5 9 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_9 (r9_7 G r7_9) (r7_6 G) r6_11 (r11_10 G) (r10_0 G r0_10))
                                  · rcases e34 G with r3_10|b3_10
                                    · rcases e24 G with r2_8|b2_8
                                      · exact Or.inl (fast9 10273566189345 0 1 4 5 9 3 2 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_9 (r9_3 G r3_9) (r3_2 G) r2_8 r8_10 (r10_0 G r0_10))
                                      · rcases e10 G with r1_2|b1_2
                                        · exact Or.inl (fast9 132323647832865 0 1 2 3 9 4 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_9 (r9_4 G r4_9) r4_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                                        · rcases e7 G with r0_9|b0_9
                                          · rcases e30 G with r3_6|b3_6
                                            · exact Or.inl (fast9 10241471373345 0 1 4 5 9 3 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_9 (r9_3 G r3_9) r3_6 (r6_7 G) r7_10 (r10_0 G r0_10))
                                            · rcases e23 G with r2_7|b2_7
                                              · exact Or.inl (fast9 10241353934625 0 1 4 5 9 3 2 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_9 (r9_3 G r3_9) (r3_2 G) r2_7 r7_10 (r10_0 G r0_10))
                                              · rcases e25 G with r2_9|b2_9
                                                · exact Or.inl (fast9 9178349532705 0 1 4 5 9 2 3 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_9 (r9_2 G r2_9) (r2_3 G) r3_10 (r10_8 G r8_10) (r8_0 G r0_8))
                                                · rcases e57 G with r8_11|b8_11
                                                  · exact Or.inl (fast9 148816326254625 0 1 4 5 9 3 10 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_9 (r9_3 G r3_9) r3_10 (r10_11 G) (r11_8 G r8_11) (r8_0 G r0_8))
                                                  · exact Or.inr (fast10 151075645572385 0 1 5 3 2 9 8 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_3 G b3_5) (b3_2 G) b2_9 (b9_8 G) b8_11 (b11_10 G) (b10_6 G b6_10) (b6_0 G b0_6))
                                          · exact Or.inr (fast10 727332635425 0 1 2 3 7 5 4 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 (b7_5 G b5_7) (b5_4 G) b4_6 b6_8 (b8_9 G) (b9_0 G b0_9))
                                    · exact Or.inr (fast10 113252284794145 0 1 5 4 2 11 10 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) b2_11 (b11_10 G) (b10_3 G b3_10) b3_7 (b7_6 G) (b6_0 G b0_6))
                              · rcases e1 G with r0_3|b0_3
                                · rcases e24 G with r2_8|b2_8
                                  · exact Or.inl (fast9 94862942902305 0 1 4 9 11 10 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_9 r9_11 (r11_10 G) (r10_8 G r8_10) (r8_2 G r2_8) (r2_3 G) (r3_0 G r0_3))
                                  · rcases e37 G with r4_7|b4_7
                                    · rcases e23 G with r2_7|b2_7
                                      · exact Or.inl (fast9 10412074689825 0 1 4 7 2 3 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_7 (r7_2 G r2_7) (r2_3 G) r3_9 (r9_8 G) r8_10 (r10_0 G r0_10))
                                      · rcases e30 G with r3_6|b3_6
                                        · exact Or.inl (fast9 10412158574625 0 1 4 7 6 3 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_7 (r7_6 G) (r6_3 G r3_6) r3_9 (r9_8 G) r8_10 (r10_0 G r0_10))
                                        · rcases e14 G with r1_6|b1_6
                                          · exact Or.inl (fast9 132393491300385 0 1 6 7 4 9 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_4 G r4_7) r4_9 r9_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                                          · rcases e32 G with r3_8|b3_8
                                            · exact Or.inl (fast9 111567144456225 0 1 4 7 10 11 9 8 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_7 r7_10 (r10_11 G) (r11_9 G r9_11) (r9_8 G) (r8_3 G r3_8) (r3_0 G r0_3))
                                            · exact Or.inr (fast10 150929616693025 0 1 5 9 8 3 2 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_11 (b11_10 G) (b10_6 G b6_10) (b6_0 G b0_6))
                                    · exact Or.inr (fast10 150634606389025 0 1 5 4 7 3 2 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_7 (b7_3 G b3_7) (b3_2 G) b2_11 (b11_10 G) (b10_6 G b6_10) (b6_0 G b0_6))
                                · exact Or.inr (fast10 113252251247905 0 1 5 4 2 11 10 6 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) b2_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_3 G b3_7) (b3_0 G b0_3))
                          · exact Or.inr (fast10 94560268360225 0 1 5 4 11 10 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
                        · exact Or.inr (fast10 167127499889185 0 1 4 5 3 7 6 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) b3_7 (b7_6 G) b6_10 (b10_11 G) (b11_2 G b2_11) (b2_0 G b0_2))
                  · rcases e11 G with r1_3|b1_3
                    · rcases e45 G with r5_9|b5_9
                      · rcases e57 G with r8_11|b8_11
                        · exact Or.inl (fast9 148747608010785 0 1 3 9 5 4 10 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_9 (r9_5 G r5_9) (r5_4 G) r4_10 (r10_11 G) (r11_8 G r8_11) (r8_0 G r0_8))
                        · rcases e25 G with r2_9|b2_9
                          · exact Or.inl (fast9 9178351875105 0 1 3 2 9 5 4 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_9 (r9_5 G r5_9) (r5_4 G) r4_10 (r10_8 G r8_10) (r8_0 G r0_8))
                          · exact Or.inr (fast10 130396619541025 0 1 5 6 7 10 11 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_6 (b6_7 G) b7_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_2 G b2_9) (b2_0 G b0_2))
                      · exact Or.inr (fast10 167424103025185 0 1 5 9 8 6 7 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) b7_10 (b10_11 G) (b11_2 G b2_11) (b2_0 G b0_2))
                    · exact Or.inr (fast10 167127751670305 0 1 3 5 4 6 7 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_5 (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_2 G b2_11) (b2_0 G b0_2))
                · exact Or.inr (fast10 167632660859425 0 1 5 4 6 8 9 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 b6_8 (b8_9 G) b9_10 (b10_11 G) (b11_2 G b2_11) (b2_0 G b0_2))
        · rcases e27 G with r2_11|b2_11
          · rcases e51 G with r6_11|b6_11
            · rcases e3 G with r0_5|b0_5
              · exact Or.inl (fast9 132254930261505 0 5 4 9 3 2 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) r4_9 (r9_3 G r3_9) (r3_2 G) r2_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
              · rcases e17 G with r1_9|b1_9
                · rcases e29 G with r3_5|b3_5
                  · exact Or.inl (fast9 53364975424545 0 1 11 2 3 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_2 G r2_11) (r2_3 G) r3_5 (r5_4 G) r4_9 (r9_8 G) (r8_0 G r0_8))
                  · rcases e43 G with r5_7|b5_7
                    · exact Or.inl (fast9 53366384689185 0 1 11 6 7 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_6 G r6_11) (r6_7 G) (r7_5 G r5_7) (r5_4 G) r4_9 (r9_8 G) (r8_0 G r0_8))
                    · rcases e11 G with r1_3|b1_3
                      · exact Or.inl (fast9 88551320466465 0 1 3 2 11 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_11 (r11_6 G r6_11) (r6_7 G) r7_9 (r9_8 G) (r8_0 G r0_8))
                      · rcases e47 G with r5_11|b5_11
                        · rcases e58 G with r9_10|b9_10
                          · rcases e55 G with r7_11|b7_11
                            · rcases e14 G with r1_6|b1_6
                              · exact Or.inl (fast9 88550464845345 0 1 6 7 11 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_11 (r11_2 G r2_11) (r2_3 G) r3_9 (r9_8 G) (r8_0 G r0_8))
                              · rcases e15 G with r1_7|b1_7
                                · exact Or.inl (fast9 88550213187105 0 1 7 6 11 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_11 (r11_2 G r2_11) (r2_3 G) r3_9 (r9_8 G) (r8_0 G r0_8))
                                · rcases e38 G with r4_8|b4_8
                                  · exact Or.inl (fast9 105797937284385 0 1 9 3 2 11 5 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) (r3_2 G) r2_11 (r11_5 G r5_11) (r5_4 G) r4_8 (r8_0 G r0_8))
                                  · rcases e26 G with r2_10|b2_10
                                    · exact Or.inl (fast9 115656044847360 2 3 9 7 6 11 5 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_7 G r7_9) (r7_6 G) r6_11 (r11_5 G r5_11) (r5_4 G) r4_10 (r10_2 G r2_10))
                                    · exact Or.inr (fast10 11018574268705 0 1 5 4 8 6 7 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_6 G b6_8) (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_10 (b10_0 G b0_10))
                            · exact Or.inr (fast10 169327062234145 0 1 3 2 4 5 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_4 (b4_5 G) b5_6 (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
                          · exact Or.inr (fast10 11648075379745 0 1 3 2 4 5 6 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_4 (b4_5 G) b5_6 b6_8 (b8_9 G) b9_10 (b10_0 G b0_10))
                        · exact Or.inr (fast10 169326779118625 0 1 3 2 4 6 7 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_4 b4_6 (b6_7 G) (b7_5 G b5_7) b5_11 (b11_10 G) (b10_0 G b0_10))
                · exact Or.inr (fast10 225043904545 0 1 9 8 6 7 3 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_4 (b4_5 G) (b5_0 G b0_5))
            · exact Or.inr (fast10 169326807377185 0 1 5 4 2 3 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_7 (b7_6 G) b6_11 (b11_10 G) (b10_0 G b0_10))
          · exact Or.inr (fast10 169326488614945 0 1 5 4 6 7 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_11 (b11_10 G) (b10_0 G b0_10))
    · exact Or.inr (fast10 371635558945 0 1 5 4 9 8 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
  · exact Or.inr (fast10 509040957985 0 1 5 4 6 8 9 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 b6_8 (b8_9 G) (b9_7 G b7_9) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))

theorem b910_753 (b0_2 : G.blue 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (b1_5 : G.blue 1 5) (b3_7 : G.blue 3 7) (r9_11 : G.red 9 11) (r0_8 : G.red 0 8) (r4_10 : G.red 4 10) (r3_9 : G.red 3 9) (b1_11 : G.blue 1 11) (r5_10 : G.red 5 10) (r0_10 : G.red 0 10) (b1_2 : G.blue 1 2) (r5_8 : G.red 5 8) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e22 G with r2_6|b2_6
  · rcases e37 G with r4_7|b4_7
    · exact Or.inl (fast9 10112333268225 0 8 9 3 2 6 7 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_6 (r6_7 G) (r7_4 G r4_7) r4_10 (r10_0 G r0_10))
    · rcases e43 G with r5_7|b5_7
      · exact Or.inl (fast9 10112341132545 0 8 9 3 2 6 7 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_6 (r6_7 G) (r7_5 G r5_7) r5_10 (r10_0 G r0_10))
      · rcases e50 G with r6_10|b6_10
        · rcases e15 G with r1_7|b1_7
          · exact Or.inl (fast9 10411873166625 0 1 7 6 2 3 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_9 (r9_8 G) r8_10 (r10_0 G r0_10))
          · rcases e11 G with r1_3|b1_3
            · exact Or.inl (fast9 6635817219105 0 1 3 2 6 10 4 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_6 r6_10 (r10_4 G r4_10) (r4_5 G) r5_8 (r8_0 G r0_8))
            · rcases e5 G with r0_7|b0_7
              · exact Or.inl (fast9 10338581894145 0 7 6 2 3 9 8 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_9 (r9_8 G) (r8_5 G r5_8) r5_10 (r10_0 G r0_10))
              · rcases e48 G with r6_8|b6_8
                · exact Or.inl (fast9 76106979221760 2 3 9 11 10 4 5 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 r9_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) r5_8 (r8_6 G r6_8) (r6_2 G r2_6))
                · rcases e39 G with r4_9|b4_9
                  · rcases e14 G with r1_6|b1_6
                    · exact Or.inl (fast9 451030766625 0 1 6 2 3 9 4 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) (r2_3 G) r3_9 (r9_4 G r4_9) (r4_5 G) r5_8 (r8_0 G r0_8))
                    · rcases e28 G with r3_4|b3_4
                      · exact Or.inl (fast9 132375342424320 2 3 4 5 8 9 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 (r4_5 G) r5_8 (r8_9 G) r9_11 (r11_10 G) (r10_6 G r6_10) (r6_2 G r2_6))
                      · rcases e58 G with r9_10|b9_10
                        · rcases e17 G with r1_9|b1_9
                          · rcases e57 G with r8_11|b8_11
                            · exact Or.inl (fast9 148678983566625 0 1 9 3 2 6 10 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) (r3_2 G) r2_6 r6_10 (r10_11 G) (r11_8 G r8_11) (r8_0 G r0_8))
                            · exact Or.inr (fast10 52795440405025 0 1 11 8 6 7 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_8 G b8_11) (b8_6 G b6_8) (b6_7 G) (b7_5 G b5_7) (b5_4 G) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
                          · exact Or.inr (fast10 225577441825 0 1 9 8 6 4 5 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_6 G b6_8) (b6_4 G b4_6) (b4_5 G) b5_7 (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
                        · exact Or.inr (fast10 57544089836065 0 1 11 10 9 8 6 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_6 G b6_8) (b6_4 G b4_6) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
                  · exact Or.inr (fast10 371635558945 0 1 5 4 9 8 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
        · exact Or.inr (fast10 57176843786785 0 1 11 10 6 4 5 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_6 G b6_10) (b6_4 G b4_6) (b4_5 G) b5_7 (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
  · rcases e23 G with r2_7|b2_7
    · rcases e14 G with r1_6|b1_6
      · exact Or.inl (fast9 10412124824865 0 1 6 7 2 3 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_9 (r9_8 G) r8_10 (r10_0 G r0_10))
      · rcases e42 G with r5_6|b5_6
        · exact Or.inl (fast9 10112089474305 0 8 9 3 2 7 6 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_7 (r7_6 G) (r6_5 G r5_6) r5_10 (r10_0 G r0_10))
        · rcases e38 G with r4_8|b4_8
          · rcases e15 G with r1_7|b1_7
            · exact Or.inl (fast9 10338792133665 0 1 7 2 3 9 8 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) (r2_3 G) r3_9 (r9_8 G) (r8_4 G r4_8) r4_10 (r10_0 G r0_10))
            · rcases e4 G with r0_6|b0_6
              · exact Or.inl (fast9 10338825688065 0 6 7 2 3 9 8 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_9 (r9_8 G) (r8_4 G r4_8) r4_10 (r10_0 G r0_10))
              · rcases e54 G with r7_10|b7_10
                · rcases e11 G with r1_3|b1_3
                  · exact Or.inl (fast9 6637075510305 0 1 3 2 7 10 4 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_7 r7_10 (r10_4 G r4_10) (r4_5 G) r5_8 (r8_0 G r0_8))
                  · rcases e32 G with r3_8|b3_8
                    · rcases e12 G with r1_4|b1_4
                      · exact Or.inl (fast9 9919231387425 0 1 4 5 8 3 2 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_8 (r8_3 G r3_8) (r3_2 G) r2_7 r7_10 (r10_0 G r0_10))
                      · rcases e51 G with r6_11|b6_11
                        · exact Or.inl (fast9 150849569441025 0 8 9 3 2 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_7 (r7_6 G) r6_11 (r11_10 G) (r10_0 G r0_10))
                        · rcases e39 G with r4_9|b4_9
                          · exact Or.inl (fast9 132369017544960 2 3 8 5 4 9 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_5 G r5_8) (r5_4 G) r4_9 r9_11 (r11_10 G) (r10_7 G r7_10) (r7_2 G r2_7))
                          · rcases e48 G with r6_8|b6_8
                            · exact Or.inl (fast9 151123843376385 0 8 6 7 2 3 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_8 (r8_6 G r6_8) (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_9 r9_11 (r11_10 G) (r10_0 G r0_10))
                            · exact Or.inr (fast10 371635558945 0 1 5 4 9 8 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
                    · rcases e41 G with r4_11|b4_11
                      · exact Or.inl (fast9 132167155196160 2 3 9 8 5 4 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) r4_11 (r11_10 G) (r10_7 G r7_10) (r7_2 G r2_7))
                      · rcases e58 G with r9_10|b9_10
                        · rcases e50 G with r6_10|b6_10
                          · exact Or.inl (fast9 7922476458240 2 3 9 8 4 5 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) r5_10 (r10_6 G r6_10) (r6_7 G) (r7_2 G r2_7))
                          · exact Or.inr (fast10 94560268360225 0 1 5 4 11 10 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
                        · exact Or.inr (fast10 148868029825825 0 1 2 3 8 9 10 11 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 (b8_9 G) b9_10 (b10_11 G) (b11_4 G b4_11) b4_6 (b6_0 G b0_6))
                · rcases e28 G with r3_4|b3_4
                  · rcases e51 G with r6_11|b6_11
                    · exact Or.inl (fast9 150643411207425 0 8 4 3 2 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_8 (r8_4 G r4_8) (r4_3 G r3_4) (r3_2 G) r2_7 (r7_6 G) r6_11 (r11_10 G) (r10_0 G r0_10))
                    · exact Or.inr (fast10 113251932477985 0 1 5 4 6 11 10 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 b6_11 (b11_10 G) (b10_7 G b7_10) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
                  · exact Or.inr (fast10 57176055388705 0 1 11 10 7 6 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_5 G b5_6) (b5_4 G) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
          · rcases e49 G with r6_9|b6_9
            · rcases e34 G with r3_10|b3_10
              · exact Or.inl (fast9 3807896674560 2 3 10 4 5 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_4 G r4_10) (r4_5 G) r5_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_2 G r2_7))
              · rcases e17 G with r1_9|b1_9
                · rcases e55 G with r7_11|b7_11
                  · exact Or.inl (fast9 132187819099425 0 1 9 3 2 7 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) (r3_2 G) r2_7 r7_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                  · exact Or.inr (fast10 131943093279265 0 1 5 4 6 7 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
                · exact Or.inr (fast10 225609882145 0 1 9 8 4 5 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
            · exact Or.inr (fast10 436060068385 0 1 5 4 8 9 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
    · rcases e39 G with r4_9|b4_9
      · rcases e11 G with r1_3|b1_3
        · exact Or.inl (fast9 94871541461025 0 1 3 9 11 10 4 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_9 r9_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) r5_8 (r8_0 G r0_8))
        · rcases e54 G with r7_10|b7_10
          · rcases e14 G with r1_6|b1_6
            · exact Or.inl (fast9 6087099482145 0 1 6 7 10 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_10 (r10_5 G r5_10) (r5_4 G) r4_9 (r9_8 G) (r8_0 G r0_8))
            · rcases e15 G with r1_7|b1_7
              · exact Or.inl (fast9 92810762453025 0 1 7 10 11 9 4 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_10 (r10_11 G) (r11_9 G r9_11) (r9_4 G r4_9) (r4_5 G) r5_8 (r8_0 G r0_8))
              · rcases e27 G with r2_11|b2_11
                · exact Or.inl (fast9 150985283757825 0 8 5 4 9 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_8 (r8_5 G r5_8) (r5_4 G) r4_9 (r9_3 G r3_9) (r3_2 G) r2_11 (r11_10 G) (r10_0 G r0_10))
                · rcases e48 G with r6_8|b6_8
                  · rcases e21 G with r2_5|b2_5
                    · exact Or.inl (fast9 7921624162560 2 3 9 8 6 7 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) r7_10 (r10_4 G r4_10) (r4_5 G) (r5_2 G r2_5))
                    · rcases e17 G with r1_9|b1_9
                      · exact Or.inl (fast9 10129803313185 0 1 9 4 5 8 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_4 G r4_9) (r4_5 G) r5_8 (r8_6 G r6_8) (r6_7 G) r7_10 (r10_0 G r0_10))
                      · rcases e3 G with r0_5|b0_5
                        · exact Or.inl (fast9 94873548161025 0 5 4 9 11 10 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) r4_9 r9_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) r6_8 (r8_0 G r0_8))
                        · rcases e24 G with r2_8|b2_8
                          · exact Or.inl (fast9 6843901681920 2 3 9 4 5 10 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_4 G r4_9) (r4_5 G) r5_10 (r10_7 G r7_10) (r7_6 G) r6_8 (r8_2 G r2_8))
                          · exact Or.inr (fast10 225362666785 0 1 9 8 2 3 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                  · rcases e58 G with r9_10|b9_10
                    · rcases e3 G with r0_5|b0_5
                      · rcases e20 G with r2_4|b2_4
                        · exact Or.inl (fast9 132392369214465 0 5 4 2 3 9 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_9 r9_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                        · rcases e30 G with r3_6|b3_6
                          · exact Or.inl (fast9 4987902193665 0 5 4 10 7 6 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) r4_10 (r10_7 G r7_10) (r7_6 G) (r6_3 G r3_6) r3_9 (r9_8 G) (r8_0 G r0_8))
                          · rcases e26 G with r2_10|b2_10
                            · rcases e57 G with r8_11|b8_11
                              · exact Or.inl (fast9 148747604678145 0 5 4 9 3 2 10 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) r4_9 (r9_3 G r3_9) (r3_2 G) r2_10 (r10_11 G) (r11_8 G r8_11) (r8_0 G r0_8))
                              · rcases e45 G with r5_9|b5_9
                                · rcases e17 G with r1_9|b1_9
                                  · exact Or.inl (fast9 6841891767585 0 1 9 3 2 10 4 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) (r3_2 G) r2_10 (r10_4 G r4_10) (r4_5 G) r5_8 (r8_0 G r0_8))
                                  · exact Or.inr (fast10 141464749434640 1 5 4 6 7 3 2 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_11 (b11_8 G b8_11) (b8_9 G) (b9_1 G b1_9))
                                · exact Or.inr (fast10 507972762145 0 1 3 7 6 8 9 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_7 (b7_6 G) b6_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_2 G b2_4) (b2_0 G b0_2))
                            · rcases e45 G with r5_9|b5_9
                              · rcases e17 G with r1_9|b1_9
                                · rcases e9 G with r0_11|b0_11
                                  · rcases e51 G with r6_11|b6_11
                                    · exact Or.inl (fast9 165134921367585 0 1 9 4 5 10 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_4 G r4_9) (r4_5 G) r5_10 (r10_7 G r7_10) (r7_6 G) r6_11 (r11_0 G r0_11))
                                    · rcases e38 G with r4_8|b4_8
                                      · rcases e4 G with r0_6|b0_6
                                        · exact Or.inl (fast9 7930813612065 0 1 9 4 5 8 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_4 G r4_9) (r4_5 G) r5_8 r8_10 (r10_7 G r7_10) (r7_6 G) (r6_0 G r0_6))
                                        · rcases e42 G with r5_6|b5_6
                                          · exact Or.inl (fast9 9042891374625 0 1 9 4 5 6 7 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_4 G r4_9) (r4_5 G) r5_6 (r6_7 G) r7_10 (r10_8 G r8_10) (r8_0 G r0_8))
                                          · rcases e34 G with r3_10|b3_10
                                            · rcases e24 G with r2_8|b2_8
                                              · exact Or.inl (fast9 10127541749025 0 1 9 3 2 8 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) (r3_2 G) r2_8 (r8_4 G r4_8) (r4_5 G) r5_10 (r10_0 G r0_10))
                                              · rcases e21 G with r2_5|b2_5
                                                · exact Or.inl (fast9 10136129586465 0 1 9 3 2 5 4 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) (r3_2 G) r2_5 (r5_4 G) r4_8 r8_10 (r10_0 G r0_10))
                                                · rcases e7 G with r0_9|b0_9
                                                  · rcases e49 G with r6_9|b6_9
                                                    · exact Or.inl (fast9 6843301036065 0 1 9 6 7 10 4 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) (r6_7 G) r7_10 (r10_4 G r4_10) (r4_5 G) r5_8 (r8_0 G r0_8))
                                                    · rcases e32 G with r3_8|b3_8
                                                      · exact Or.inl (fast9 167353408438305 0 1 9 3 8 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) r3_8 (r8_4 G r4_8) (r4_5 G) r5_10 (r10_11 G) (r11_0 G r0_11))
                                                      · exact Or.inr (fast10 186186901714960 1 5 4 6 9 8 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_6 b6_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_10 (b10_11 G) (b11_1 G b1_11))
                                                  · exact Or.inr (fast10 727014848545 0 1 3 7 6 4 5 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) b2_8 (b8_9 G) (b9_0 G b0_9))
                                            · exact Or.inr (fast10 113252284794145 0 1 5 4 2 11 10 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) b2_11 (b11_10 G) (b10_3 G b3_10) b3_7 (b7_6 G) (b6_0 G b0_6))
                                      · exact Or.inr (fast10 185836341786640 1 5 4 8 6 7 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_8 (b8_6 G b6_8) (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_10 (b10_11 G) (b11_1 G b1_11))
                                  · exact Or.inr (fast10 185819163031585 0 1 5 4 6 7 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_10 (b10_11 G) (b11_0 G b0_11))
                                · rcases e47 G with r5_11|b5_11
                                  · rcases e55 G with r7_11|b7_11
                                    · rcases e4 G with r0_6|b0_6
                                      · exact Or.inl (fast9 130041025593345 0 5 4 9 8 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) r4_9 (r9_8 G) r8_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
                                      · rcases e42 G with r5_6|b5_6
                                        · exact Or.inl (fast9 95147537137665 0 5 6 7 11 10 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 r5_6 (r6_7 G) r7_11 (r11_10 G) (r10_4 G r4_10) r4_9 (r9_8 G) (r8_0 G r0_8))
                                        · rcases e41 G with r4_11|b4_11
                                          · rcases e5 G with r0_7|b0_7
                                            · rcases e49 G with r6_9|b6_9
                                              · exact Or.inl (fast9 132256624738305 0 5 4 9 6 7 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) r4_9 (r9_6 G r6_9) (r6_7 G) r7_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                                              · rcases e57 G with r8_11|b8_11
                                                · rcases e51 G with r6_11|b6_11
                                                  · exact Or.inl (fast9 130041277251585 0 5 4 9 8 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) r4_9 (r9_8 G) r8_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_0 G r0_7))
                                                  · rcases e28 G with r3_4|b3_4
                                                    · exact Or.inl (fast9 148805855166465 0 5 4 3 9 8 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) (r4_3 G r3_4) r3_9 (r9_8 G) r8_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
                                                    · exact Or.inr (fast10 150634824489505 0 1 5 4 3 7 6 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) b3_7 (b7_6 G) b6_11 (b11_10 G) (b10_2 G b2_10) (b2_0 G b0_2))
                                                · exact Or.inr (fast10 151076632279585 0 1 3 7 6 9 8 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_7 (b7_6 G) b6_9 (b9_8 G) b8_11 (b11_10 G) (b10_2 G b2_10) (b2_0 G b0_2))
                                            · exact Or.inr (fast10 226113329185 0 1 9 8 6 5 4 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_6 G b6_8) (b6_5 G b5_6) (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_7 (b7_0 G b0_7))
                                          · exact Or.inr (fast10 150634257398305 0 1 3 7 6 5 4 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_11 (b11_10 G) (b10_2 G b2_10) (b2_0 G b0_2))
                                    · exact Or.inr (fast10 111778539439120 1 5 4 2 10 11 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) (b4_2 G b2_4) b2_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) b6_8 (b8_9 G) (b9_1 G b1_9))
                                  · exact Or.inr (fast10 150634258381345 0 1 3 7 6 4 5 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_11 (b11_10 G) (b10_2 G b2_10) (b2_0 G b0_2))
                              · exact Or.inr (fast10 507972762145 0 1 3 7 6 8 9 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_7 (b7_6 G) b6_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_2 G b2_4) (b2_0 G b0_2))
                      · rcases e34 G with r3_10|b3_10
                        · rcases e25 G with r2_9|b2_9
                          · rcases e18 G with r1_10|b1_10
                            · exact Or.inl (fast9 3749515314465 0 1 10 3 2 9 4 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_3 G r3_10) (r3_2 G) r2_9 (r9_4 G r4_9) (r4_5 G) r5_8 (r8_0 G r0_8))
                            · exact Or.inr (fast10 73669303428385 0 1 10 11 2 3 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                          · exact Or.inr (fast10 443332248865 0 1 7 3 2 9 8 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_3 G b3_7) (b3_2 G) b2_9 (b9_8 G) (b8_6 G b6_8) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                        · exact Or.inr (fast10 75868326683425 0 1 2 11 10 3 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_11 (b11_10 G) (b10_3 G b3_10) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                    · exact Or.inr (fast10 167633731205665 0 1 3 7 6 8 9 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_7 (b7_6 G) b6_8 (b8_9 G) b9_10 (b10_11 G) (b11_2 G b2_11) (b2_0 G b0_2))
          · rcases e9 G with r0_11|b0_11
            · rcases e3 G with r0_5|b0_5
              · rcases e27 G with r2_11|b2_11
                · exact Or.inl (fast9 132254930261505 0 5 4 9 3 2 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) r4_9 (r9_3 G r3_9) (r3_2 G) r2_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                · rcases e24 G with r2_8|b2_8
                  · exact Or.inl (fast9 167430712415745 0 5 4 9 3 2 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) r4_9 (r9_3 G r3_9) (r3_2 G) r2_8 r8_10 (r10_11 G) (r11_0 G r0_11))
                  · rcases e49 G with r6_9|b6_9
                    · rcases e15 G with r1_7|b1_7
                      · exact Or.inl (fast9 10274441920545 0 1 7 6 9 4 5 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_9 (r9_4 G r4_9) (r4_5 G) r5_8 r8_10 (r10_0 G r0_10))
                      · rcases e37 G with r4_7|b4_7
                        · exact Or.inl (fast9 167569308975105 0 5 4 7 6 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) r4_7 (r7_6 G) r6_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                        · rcases e17 G with r1_9|b1_9
                          · rcases e55 G with r7_11|b7_11
                            · exact Or.inl (fast9 113457275338785 0 1 9 6 7 11 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) (r6_7 G) r7_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) (r5_0 G r0_5))
                            · rcases e32 G with r3_8|b3_8
                              · exact Or.inl (fast9 167353407455265 0 1 9 3 8 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) r3_8 (r8_5 G r5_8) (r5_4 G) r4_10 (r10_11 G) (r11_0 G r0_11))
                              · rcases e58 G with r9_10|b9_10
                                · rcases e45 G with r5_9|b5_9
                                  · rcases e53 G with r7_9|b7_9
                                    · rcases e14 G with r1_6|b1_6
                                      · exact Or.inl (fast9 10274693578785 0 1 6 7 9 4 5 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_9 (r9_4 G r4_9) (r4_5 G) r5_8 r8_10 (r10_0 G r0_10))
                                      · rcases e38 G with r4_8|b4_8
                                        · rcases e51 G with r6_11|b6_11
                                          · exact Or.inl (fast9 94802889080865 0 1 9 6 11 10 4 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) r6_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) r5_8 (r8_0 G r0_8))
                                          · exact Or.inr (fast10 113251932477985 0 1 5 4 6 11 10 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 b6_11 (b11_10 G) (b10_7 G b7_10) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
                                        · exact Or.inr (fast10 57210407721505 0 1 11 10 7 6 4 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) b4_8 (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                                    · exact Or.inr (fast10 517094021665 0 1 5 4 6 7 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                                  · exact Or.inr (fast10 589575895585 0 1 3 7 6 4 5 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) (b8_2 G b2_8) (b2_0 G b0_2))
                                · exact Or.inr (fast10 130105447823905 0 1 3 8 9 10 11 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_8 (b8_9 G) b9_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_2 G b2_6) (b2_0 G b0_2))
                          · exact Or.inr (fast10 130469633132560 1 5 4 6 7 10 11 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_2 G b2_11) b2_8 (b8_9 G) (b9_1 G b1_9))
                    · rcases e20 G with r2_4|b2_4
                      · exact Or.inl (fast9 167568151368705 0 5 4 2 3 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                      · exact Or.inr (fast10 186253524010000 1 5 4 2 8 9 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) (b4_2 G b2_4) b2_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) b7_10 (b10_11 G) (b11_1 G b1_11))
              · exact Or.inr (fast10 57176092141345 0 1 11 10 7 3 2 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_7 G b7_10) (b7_3 G b3_7) (b3_2 G) b2_6 (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
            · exact Or.inr (fast10 185819699901985 0 1 5 4 6 2 3 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_2 G b2_6) (b2_3 G) b3_7 b7_10 (b10_11 G) (b11_0 G b0_11))
      · rcases e48 G with r6_8|b6_8
        · rcases e54 G with r7_10|b7_10
          · rcases e32 G with r3_8|b3_8
            · rcases e20 G with r2_4|b2_4
              · exact Or.inl (fast9 151122722710785 0 8 5 4 2 3 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_8 (r8_5 G r5_8) (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_9 r9_11 (r11_10 G) (r10_0 G r0_10))
              · rcases e21 G with r2_5|b2_5
                · exact Or.inl (fast9 7921624162560 2 3 9 8 6 7 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) r7_10 (r10_4 G r4_10) (r4_5 G) (r5_2 G r2_5))
                · rcases e11 G with r1_3|b1_3
                  · exact Or.inl (fast9 94871541461025 0 1 3 9 11 10 4 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_9 r9_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) r5_8 (r8_0 G r0_8))
                  · rcases e7 G with r0_9|b0_9
                    · rcases e12 G with r1_4|b1_4
                      · exact Or.inl (fast9 151135608594465 0 1 4 5 8 3 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_8 (r8_3 G r3_8) r3_9 r9_11 (r11_10 G) (r10_0 G r0_10))
                      · rcases e14 G with r1_6|b1_6
                        · exact Or.inl (fast9 6151524974625 0 1 6 7 10 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_10 (r10_4 G r4_10) (r4_5 G) r5_8 (r8_9 G) (r9_0 G r0_9))
                        · rcases e9 G with r0_11|b0_11
                          · rcases e15 G with r1_7|b1_7
                            · exact Or.inl (fast9 151136476618785 0 1 7 6 8 3 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_8 (r8_3 G r3_8) r3_9 r9_11 (r11_10 G) (r10_0 G r0_10))
                            · rcases e27 G with r2_11|b2_11
                              · exact Or.inl (fast9 111677743073025 0 8 5 4 10 11 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_8 (r8_5 G r5_8) (r5_4 G) r4_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) r3_9 (r9_0 G r0_9))
                              · rcases e3 G with r0_5|b0_5
                                · exact Or.inl (fast9 163308986630145 0 5 4 10 7 6 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) r4_10 (r10_7 G r7_10) (r7_6 G) r6_8 (r8_9 G) r9_11 (r11_0 G r0_11))
                                · rcases e24 G with r2_8|b2_8
                                  · exact Or.inl (fast9 167284687975425 0 9 3 2 8 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_9 (r9_3 G r3_9) (r3_2 G) r2_8 (r8_5 G r5_8) (r5_4 G) r4_10 (r10_11 G) (r11_0 G r0_11))
                                  · exact Or.inr (fast10 580989302305 0 1 3 7 6 2 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_7 (b7_6 G) (b6_2 G b2_6) b2_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_0 G b0_5))
                          · rcases e58 G with r9_10|b9_10
                            · rcases e57 G with r8_11|b8_11
                              · rcases e26 G with r2_10|b2_10
                                · rcases e15 G with r1_7|b1_7
                                  · exact Or.inl (fast9 9436915590945 0 1 7 6 8 3 2 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_8 (r8_3 G r3_8) (r3_2 G) r2_10 (r10_9 G r9_10) (r9_0 G r0_9))
                                  · rcases e16 G with r1_8|b1_8
                                    · exact Or.inl (fast9 7228434515745 0 1 8 5 4 10 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_5 G r5_8) (r5_4 G) r4_10 (r10_2 G r2_10) (r2_3 G) r3_9 (r9_0 G r0_9))
                                    · rcases e51 G with r6_11|b6_11
                                      · rcases e37 G with r4_7|b4_7
                                        · exact Or.inl (fast9 132569906806785 0 8 5 4 7 6 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_8 (r8_5 G r5_8) (r5_4 G) r4_7 (r7_6 G) r6_11 (r11_10 G) (r10_9 G r9_10) (r9_0 G r0_9))
                                        · rcases e43 G with r5_7|b5_7
                                          · exact Or.inl (fast9 149062264684545 0 8 6 7 5 4 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_8 (r8_6 G r6_8) (r6_7 G) (r7_5 G r5_7) (r5_4 G) r4_10 (r10_11 G) (r11_9 G r9_11) (r9_0 G r0_9))
                                          · rcases e34 G with r3_10|b3_10
                                            · rcases e27 G with r2_11|b2_11
                                              · exact Or.inl (fast9 111677743073025 0 8 5 4 10 11 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_8 (r8_5 G r5_8) (r5_4 G) r4_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) r3_9 (r9_0 G r0_9))
                                              · exact Or.inr (fast10 176211508955425 0 1 8 9 4 5 7 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_7 (b7_3 G b3_7) (b3_2 G) b2_11 (b11_0 G b0_11))
                                            · exact Or.inr (fast10 185819449361185 0 1 2 5 4 6 7 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_5 (b5_4 G) b4_6 (b6_7 G) (b7_3 G b3_7) b3_10 (b10_11 G) (b11_0 G b0_11))
                                      · exact Or.inr (fast10 176211922089505 0 1 8 9 4 2 3 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_4 G b4_9) (b4_2 G b2_4) (b2_3 G) b3_7 (b7_6 G) b6_11 (b11_0 G b0_11))
                                · exact Or.inr (fast10 185818630469665 0 1 3 7 6 4 5 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) b2_10 (b10_11 G) (b11_0 G b0_11))
                              · exact Or.inr (fast10 176511714280225 0 1 2 3 7 6 4 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) b4_9 (b9_8 G) b8_11 (b11_0 G b0_11))
                            · exact Or.inr (fast10 186368664224545 0 1 2 3 7 6 4 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) b4_9 b9_10 (b10_11 G) (b11_0 G b0_11))
                    · rcases e51 G with r6_11|b6_11
                      · rcases e26 G with r2_10|b2_10
                        · rcases e52 G with r7_8|b7_8
                          · rcases e12 G with r1_4|b1_4
                            · exact Or.inl (fast9 151135608594465 0 1 4 5 8 3 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_8 (r8_3 G r3_8) r3_9 r9_11 (r11_10 G) (r10_0 G r0_10))
                            · rcases e14 G with r1_6|b1_6
                              · exact Or.inl (fast9 151136728277025 0 1 6 7 8 3 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_8 (r8_3 G r3_8) r3_9 r9_11 (r11_10 G) (r10_0 G r0_10))
                              · rcases e47 G with r5_11|b5_11
                                · exact Or.inl (fast9 115462771319040 2 3 8 7 6 11 5 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_7 G r7_8) (r7_6 G) r6_11 (r11_5 G r5_11) (r5_4 G) r4_10 (r10_2 G r2_10))
                                · rcases e49 G with r6_9|b6_9
                                  · exact Or.inl (fast9 10128950042880 2 3 9 6 7 8 5 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_6 G r6_9) (r6_7 G) r7_8 (r8_5 G r5_8) (r5_4 G) r4_10 (r10_2 G r2_10))
                                  · exact Or.inr (fast10 53466055931425 0 1 11 5 4 2 3 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_5 G b5_11) (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_7 (b7_6 G) b6_9 (b9_0 G b0_9))
                          · exact Or.inr (fast10 728120046625 0 1 3 2 5 4 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_5 (b5_4 G) b4_6 (b6_7 G) b7_8 (b8_9 G) (b9_0 G b0_9))
                        · exact Or.inr (fast10 57863813293345 0 1 11 10 2 3 7 6 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) b4_9 (b9_0 G b0_9))
                      · exact Or.inr (fast10 53465171191585 0 1 11 6 7 3 2 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_6 G b6_11) (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_5 (b5_4 G) b4_9 (b9_0 G b0_9))
            · exact Or.inr (fast10 371669105185 0 1 5 4 9 8 3 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_8 G) (b8_3 G b3_8) b3_7 (b7_6 G) (b6_2 G b2_6) (b2_0 G b0_2))
          · rcases e24 G with r2_8|b2_8
            · rcases e3 G with r0_5|b0_5
              · exact Or.inl (fast9 92809950623745 0 5 4 10 11 9 3 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) r4_10 (r10_11 G) (r11_9 G r9_11) (r9_3 G r3_9) (r3_2 G) r2_8 (r8_0 G r0_8))
              · exact Or.inr (fast10 57176092141345 0 1 11 10 7 3 2 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_7 G b7_10) (b7_3 G b3_7) (b3_2 G) b2_6 (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
            · exact Or.inr (fast10 57764458465825 0 1 11 10 7 6 4 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) b4_9 (b9_8 G) (b8_2 G b2_8) (b2_0 G b0_2))
        · exact Or.inr (fast10 371635558945 0 1 5 4 9 8 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))

theorem b910_754 (b0_2 : G.blue 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (b1_5 : G.blue 1 5) (b3_7 : G.blue 3 7) (_r9_11 : G.red 9 11) (r0_8 : G.red 0 8) (r4_10 : G.red 4 10) (r3_9 : G.red 3 9) (b1_11 : G.blue 1 11) (r5_10 : G.red 5 10) (r0_10 : G.red 0 10) (b1_2 : G.blue 1 2) (b5_8 : G.blue 5 8) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e17 G with r1_9|b1_9
  · rcases e57 G with r8_11|b8_11
    · rcases e21 G with r2_5|b2_5
      · exact Or.inl (fast9 9040912925985 0 1 9 3 2 5 4 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) (r3_2 G) r2_5 (r5_4 G) r4_10 (r10_8 G r8_10) (r8_0 G r0_8))
      · rcases e50 G with r6_10|b6_10
        · rcases e23 G with r2_7|b2_7
          · exact Or.inl (fast9 9042634229025 0 1 9 3 2 7 6 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) (r3_2 G) r2_7 (r7_6 G) r6_10 (r10_8 G r8_10) (r8_0 G r0_8))
          · rcases e20 G with r2_4|b2_4
            · exact Or.inl (fast9 9040913909025 0 1 9 3 2 4 5 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) (r3_2 G) r2_4 (r4_5 G) r5_10 (r10_8 G r8_10) (r8_0 G r0_8))
            · rcases e49 G with r6_9|b6_9
              · rcases e43 G with r5_7|b5_7
                · exact Or.inl (fast9 9042322194465 0 1 9 6 7 5 4 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) (r6_7 G) (r7_5 G r5_7) (r5_4 G) r4_10 (r10_8 G r8_10) (r8_0 G r0_8))
                · rcases e37 G with r4_7|b4_7
                  · exact Or.inl (fast9 9042323177505 0 1 9 6 7 4 5 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) (r6_7 G) (r7_4 G r4_7) (r4_5 G) r5_10 (r10_8 G r8_10) (r8_0 G r0_8))
                  · rcases e58 G with r9_10|b9_10
                    · rcases e54 G with r7_10|b7_10
                      · rcases e22 G with r2_6|b2_6
                        · exact Or.inl (fast9 9042885887265 0 1 9 3 2 6 7 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) (r3_2 G) r2_6 (r6_7 G) r7_10 (r10_8 G r8_10) (r8_0 G r0_8))
                        · rcases e12 G with r1_4|b1_4
                          · exact Or.inl (fast9 6087701102625 0 1 4 5 10 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_10 (r10_7 G r7_10) (r7_6 G) r6_9 (r9_8 G) (r8_0 G r0_8))
                          · rcases e39 G with r4_9|b4_9
                            · rcases e15 G with r1_7|b1_7
                              · exact Or.inl (fast9 9179225260065 0 1 7 6 9 4 5 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_9 (r9_4 G r4_9) (r4_5 G) r5_10 (r10_8 G r8_10) (r8_0 G r0_8))
                              · rcases e7 G with r0_9|b0_9
                                · rcases e42 G with r5_6|b5_6
                                  · exact Or.inl (fast9 9042891374625 0 1 9 4 5 6 7 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_4 G r4_9) (r4_5 G) r5_6 (r6_7 G) r7_10 (r10_8 G r8_10) (r8_0 G r0_8))
                                  · rcases e34 G with r3_10|b3_10
                                    · rcases e24 G with r2_8|b2_8
                                      · exact Or.inl (fast9 6841888438305 0 1 9 4 5 10 3 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_4 G r4_9) (r4_5 G) r5_10 (r10_3 G r3_10) (r3_2 G) r2_8 (r8_0 G r0_8))
                                      · rcases e26 G with r2_10|b2_10
                                        · rcases e11 G with r1_3|b1_3
                                          · exact Or.inl (fast9 6085975421985 0 1 3 2 10 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_10 (r10_5 G r5_10) (r5_4 G) r4_9 (r9_8 G) (r8_0 G r0_8))
                                          · rcases e14 G with r1_6|b1_6
                                            · exact Or.inl (fast9 6087092762145 0 1 6 7 10 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_10 (r10_2 G r2_10) (r2_3 G) r3_9 (r9_8 G) (r8_0 G r0_8))
                                            · rcases e1 G with r0_3|b0_3
                                              · rcases e29 G with r3_5|b3_5
                                                · exact Or.inl (fast9 148678888538145 0 1 9 3 5 4 10 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) r3_5 (r5_4 G) r4_10 (r10_11 G) (r11_8 G r8_11) (r8_0 G r0_8))
                                                · rcases e53 G with r7_9|b7_9
                                                  · rcases e27 G with r2_11|b2_11
                                                    · exact Or.inl (fast9 129948536051745 0 1 9 4 5 10 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_4 G r4_9) (r4_5 G) r5_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) (r3_0 G r0_3))
                                                    · rcases e25 G with r2_9|b2_9
                                                      · exact Or.inl (fast9 148747608990465 0 3 2 9 4 5 10 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_9 (r9_4 G r4_9) (r4_5 G) r5_10 (r10_11 G) (r11_8 G r8_11) (r8_0 G r0_8))
                                                      · exact Or.inr (fast10 654000405025 0 1 3 7 6 4 5 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_8 (b8_9 G) (b9_2 G b2_9) (b2_0 G b0_2))
                                                  · exact Or.inr (fast10 590394767905 0 1 3 5 4 6 7 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_5 (b5_4 G) b4_6 (b6_7 G) b7_9 (b9_8 G) (b8_2 G b2_8) (b2_0 G b0_2))
                                              · rcases e53 G with r7_9|b7_9
                                                · rcases e25 G with r2_9|b2_9
                                                  · rcases e30 G with r3_6|b3_6
                                                    · exact Or.inl (fast9 9042885891105 0 1 9 2 3 6 7 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) (r2_3 G) r3_6 (r6_7 G) r7_10 (r10_8 G r8_10) (r8_0 G r0_8))
                                                    · rcases e45 G with r5_9|b5_9
                                                      · rcases e29 G with r3_5|b3_5
                                                        · exact Or.inl (fast9 9040912929825 0 1 9 2 3 5 4 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) (r2_3 G) r3_5 (r5_4 G) r4_10 (r10_8 G r8_10) (r8_0 G r0_8))
                                                        · rcases e28 G with r3_4|b3_4
                                                          · exact Or.inl (fast9 9040913912865 0 1 9 2 3 4 5 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) (r2_3 G) r3_4 (r4_5 G) r5_10 (r10_8 G r8_10) (r8_0 G r0_8))
                                                          · rcases e18 G with r1_10|b1_10
                                                            · rcases e32 G with r3_8|b3_8
                                                              · exact Or.inl (fast9 6841888442145 0 1 9 4 5 10 2 3 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_4 G r4_9) (r4_5 G) r5_10 (r10_2 G r2_10) (r2_3 G) r3_8 (r8_0 G r0_8))
                                                              · rcases e51 G with r6_11|b6_11
                                                                · rcases e5 G with r0_7|b0_7
                                                                  · exact Or.inl (fast9 129951080666145 0 1 9 2 3 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) (r2_3 G) r3_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_0 G r0_7))
                                                                  · rcases e41 G with r4_11|b4_11
                                                                    · exact Or.inl (fast9 115657148792865 0 1 9 5 4 11 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_5 G r5_9) (r5_4 G) r4_11 (r11_6 G r6_11) (r6_7 G) r7_10 (r10_0 G r0_10))
                                                                    · exact Or.inr (fast10 52805168826145 0 1 11 4 5 8 2 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_4 G b4_11) (b4_5 G) b5_8 (b8_2 G b2_8) (b2_3 G) b3_6 (b6_7 G) (b7_0 G b0_7))
                                                                · exact Or.inr (fast10 52812334934305 0 1 11 6 7 4 5 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_6 G b6_11) (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_8 (b8_2 G b2_8) (b2_3 G) (b3_0 G b0_3))
                                                            · rcases e51 G with r6_11|b6_11
                                                              · rcases e41 G with r4_11|b4_11
                                                                · exact Or.inl (fast9 115657148792865 0 1 9 5 4 11 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_5 G r5_9) (r5_4 G) r4_11 (r11_6 G r6_11) (r6_7 G) r7_10 (r10_0 G r0_10))
                                                                · exact Or.inr (fast10 73669835859745 0 1 10 11 4 5 2 6 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_2 G b2_5) b2_6 (b6_7 G) (b7_3 G b3_7) (b3_0 G b0_3))
                                                              · exact Or.inr (fast10 73669518207265 0 1 10 11 6 4 5 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_6 G b6_11) (b6_4 G b4_6) (b4_5 G) b5_7 (b7_2 G b2_7) (b2_3 G) (b3_0 G b0_3))
                                                      · exact Or.inr (fast10 363334181665 0 1 2 8 9 5 4 6 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) (b7_3 G b3_7) (b3_0 G b0_3))
                                                  · exact Or.inr (fast10 298909672225 0 1 2 9 8 5 4 6 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_6 (b6_7 G) (b7_3 G b3_7) (b3_0 G b0_3))
                                                · exact Or.inr (fast10 517095008545 0 1 4 5 6 7 9 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 (b6_7 G) b7_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) (b3_0 G b0_3))
                                        · rcases e4 G with r0_6|b0_6
                                          · rcases e1 G with r0_3|b0_3
                                            · rcases e27 G with r2_11|b2_11
                                              · exact Or.inl (fast9 113458154587425 0 1 9 3 2 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) (r3_2 G) r2_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_0 G r0_6))
                                              · rcases e29 G with r3_5|b3_5
                                                · exact Or.inl (fast9 7905043955745 0 1 9 3 5 4 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) r3_5 (r5_4 G) r4_10 (r10_7 G r7_10) (r7_6 G) (r6_0 G r0_6))
                                                · rcases e53 G with r7_9|b7_9
                                                  · exact Or.inl (fast9 148748447842305 0 6 7 9 4 5 10 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_7 G) r7_9 (r9_4 G r4_9) (r4_5 G) r5_10 (r10_11 G) (r11_8 G r8_11) (r8_0 G r0_8))
                                                  · exact Or.inr (fast10 443799542305 0 1 4 6 7 9 8 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 (b6_7 G) b7_9 (b9_8 G) (b8_5 G b5_8) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
                                            · exact Or.inr (fast10 57177162556705 0 1 11 10 2 4 5 6 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_2 G b2_10) b2_4 (b4_5 G) b5_6 (b6_7 G) (b7_3 G b3_7) (b3_0 G b0_3))
                                          · exact Or.inr (fast10 57176661452065 0 1 11 10 2 3 7 4 5 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_7 (b7_4 G b4_7) (b4_5 G) b5_6 (b6_0 G b0_6))
                                    · exact Or.inr (fast10 57176342682145 0 1 11 10 3 7 6 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_3 G b3_10) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) (b2_0 G b0_2))
                                · exact Or.inr (fast10 727301178145 0 1 2 3 7 6 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_8 (b8_9 G) (b9_0 G b0_9))
                            · exact Or.inr (fast10 363045755425 0 1 5 8 9 4 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_8 (b8_9 G) (b9_4 G b4_9) b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
                      · rcases e30 G with r3_6|b3_6
                        · rcases e25 G with r2_9|b2_9
                          · exact Or.inl (fast9 148678983570465 0 1 9 2 3 6 10 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) (r2_3 G) r3_6 r6_10 (r10_11 G) (r11_8 G r8_11) (r8_0 G r0_8))
                          · exact Or.inr (fast10 57828789586465 0 1 11 10 7 4 5 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_7 G b7_10) (b7_4 G b4_7) (b4_5 G) b5_8 (b8_9 G) (b9_2 G b2_9) (b2_0 G b0_2))
                        · exact Or.inr (fast10 57176087829025 0 1 11 10 7 5 4 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_7 G b7_10) (b7_5 G b5_7) (b5_4 G) b4_6 (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
                    · exact Or.inr (fast10 57546395617825 0 1 11 10 9 8 5 4 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_7 (b7_2 G b2_7) (b2_0 G b0_2))
              · rcases e2 G with r0_4|b0_4
                · rcases e55 G with r7_11|b7_11
                  · exact Or.inl (fast9 96982090186785 0 1 9 8 11 7 6 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_11 (r11_7 G r7_11) (r7_6 G) r6_10 (r10_4 G r4_10) (r4_0 G r0_4))
                  · exact Or.inr (fast10 53220106373665 0 1 11 7 6 9 8 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_7 G b7_11) (b7_6 G) b6_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) (b4_2 G b2_4) (b2_0 G b0_2))
                · exact Or.inr (fast10 516849025825 0 1 2 3 7 6 9 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 (b7_6 G) b6_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) (b4_0 G b0_4))
        · rcases e2 G with r0_4|b0_4
          · rcases e53 G with r7_9|b7_9
            · rcases e42 G with r5_6|b5_6
              · exact Or.inl (fast9 9042070536225 0 1 9 7 6 5 4 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_7 G r7_9) (r7_6 G) (r6_5 G r5_6) (r5_4 G) r4_10 (r10_8 G r8_10) (r8_0 G r0_8))
              · rcases e25 G with r2_9|b2_9
                · rcases e32 G with r3_8|b3_8
                  · exact Or.inl (fast9 7928518628385 0 1 9 2 3 8 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) (r2_3 G) r3_8 r8_10 (r10_5 G r5_10) (r5_4 G) (r4_0 G r0_4))
                  · exact Or.inr (fast10 57209056041505 0 1 11 10 6 4 5 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_6 G b6_10) (b6_4 G b4_6) (b4_5 G) b5_8 (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                · exact Or.inr (fast10 57827531295265 0 1 11 10 6 4 5 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_6 G b6_10) (b6_4 G b4_6) (b4_5 G) b5_8 (b8_9 G) (b9_2 G b2_9) (b2_0 G b0_2))
            · exact Or.inr (fast10 57691704658465 0 1 11 10 6 7 9 8 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) b7_9 (b9_8 G) (b8_5 G b5_8) (b5_2 G b2_5) (b2_0 G b0_2))
          · exact Or.inr (fast10 57176309266465 0 1 11 10 6 7 3 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_5 (b5_4 G) (b4_0 G b0_4))
    · exact Or.inr (fast10 52796008602145 0 1 11 8 5 4 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_8 G b8_11) (b8_5 G b5_8) (b5_4 G) b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
  · exact Or.inr (fast10 225608899105 0 1 9 8 5 4 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))

theorem b910_755 (b0_2 : G.blue 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (b1_5 : G.blue 1 5) (b3_7 : G.blue 3 7) (r9_11 : G.red 9 11) (r0_8 : G.red 0 8) (r4_10 : G.red 4 10) (b3_9 : G.blue 3 9) (r7_8 : G.red 7 8) (r1_10 : G.red 1 10) (r2_8 : G.red 2 8) (_b5_6 : G.blue 5 6) (r7_11 : G.red 7 11) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e30 G with r3_6|b3_6
  · exact Or.inl (fast9 73707376637985 0 1 10 11 7 6 3 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_8 (r8_0 G r0_8))
  · rcases e43 G with r5_7|b5_7
    · exact Or.inl (fast9 127033863831585 0 1 10 4 5 7 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_4 G r4_10) (r4_5 G) r5_7 r7_11 (r11_9 G r9_11) (r9_8 G) (r8_0 G r0_8))
    · rcases e38 G with r4_8|b4_8
      · rcases e4 G with r0_6|b0_6
        · exact Or.inl (fast9 126879927631905 0 1 10 4 8 9 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_4 G r4_10) r4_8 (r8_9 G) r9_11 (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
        · rcases e41 G with r4_11|b4_11
          · rcases e29 G with r3_5|b3_5
            · exact Or.inl (fast9 73705940416545 0 1 10 11 4 5 3 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_8 (r8_0 G r0_8))
            · rcases e1 G with r0_3|b0_3
              · exact Or.inl (fast9 91701847037985 0 1 10 4 11 9 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_4 G r4_10) r4_11 (r11_9 G r9_11) (r9_8 G) (r8_2 G r2_8) (r2_3 G) (r3_0 G r0_3))
              · rcases e39 G with r4_9|b4_9
                · rcases e14 G with r1_6|b1_6
                  · exact Or.inl (fast9 95147535040545 0 1 6 7 11 10 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_11 (r11_10 G) (r10_4 G r4_10) r4_9 (r9_8 G) (r8_0 G r0_8))
                  · rcases e49 G with r6_9|b6_9
                    · exact Or.inl (fast9 91849603940385 0 1 10 4 11 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_4 G r4_10) r4_11 (r11_7 G r7_11) (r7_6 G) r6_9 (r9_8 G) (r8_0 G r0_8))
                    · rcases e46 G with r5_10|b5_10
                      · rcases e11 G with r1_3|b1_3
                        · exact Or.inl (fast9 115809507025680 1 3 2 8 9 11 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_8 (r8_9 G) r9_11 (r11_4 G r4_11) (r4_5 G) r5_10 (r10_1 G r1_10))
                        · rcases e27 G with r2_11|b2_11
                          · rcases e28 G with r3_4|b3_4
                            · exact Or.inl (fast9 127032247997985 0 1 10 4 3 2 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_4 G r4_10) (r4_3 G r3_4) (r3_2 G) r2_11 (r11_9 G r9_11) (r9_8 G) (r8_0 G r0_8))
                            · rcases e9 G with r0_11|b0_11
                              · exact Or.inl (fast9 162070595438625 0 1 10 5 4 9 8 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_5 G r5_10) (r5_4 G) r4_9 (r9_8 G) (r8_2 G r2_8) r2_11 (r11_0 G r0_11))
                              · rcases e50 G with r6_10|b6_10
                                · exact Or.inl (fast9 109441471414305 0 1 10 6 7 11 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_6 G r6_10) (r6_7 G) r7_11 (r11_4 G r4_11) r4_9 (r9_8 G) (r8_0 G r0_8))
                                · rcases e57 G with r8_11|b8_11
                                  · rcases e20 G with r2_4|b2_4
                                    · exact Or.inl (fast9 127032252237345 0 1 10 5 4 2 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_5 G r5_10) (r5_4 G) (r4_2 G r2_4) r2_11 (r11_9 G r9_11) (r9_8 G) (r8_0 G r0_8))
                                    · exact Or.inr (fast10 185819484992545 0 1 3 2 4 5 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_4 (b4_5 G) b5_7 (b7_6 G) b6_10 (b10_11 G) (b11_0 G b0_11))
                                  · exact Or.inr (fast10 176512004534305 0 1 3 4 5 7 6 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_4 (b4_5 G) b5_7 (b7_6 G) b6_9 (b9_8 G) b8_11 (b11_0 G b0_11))
                          · rcases e50 G with r6_10|b6_10
                            · exact Or.inl (fast9 109441471414305 0 1 10 6 7 11 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_6 G r6_10) (r6_7 G) r7_11 (r11_4 G r4_11) r4_9 (r9_8 G) (r8_0 G r0_8))
                            · rcases e28 G with r3_4|b3_4
                              · exact Or.inl (fast9 74049531574305 0 1 10 11 9 4 3 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_9 G r9_11) (r9_4 G r4_9) (r4_3 G r3_4) (r3_2 G) r2_8 (r8_0 G r0_8))
                              · exact Or.inr (fast10 167127500995105 0 1 3 4 5 7 6 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_4 (b4_5 G) b5_7 (b7_6 G) b6_10 (b10_11 G) (b11_2 G b2_11) (b2_0 G b0_2))
                      · rcases e57 G with r8_11|b8_11
                        · rcases e35 G with r3_11|b3_11
                          · rcases e9 G with r0_11|b0_11
                            · exact Or.inl (fast9 161997576767265 0 1 10 4 9 8 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_4 G r4_10) r4_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) r3_11 (r11_0 G r0_11))
                            · rcases e20 G with r2_4|b2_4
                              · exact Or.inl (fast9 127032248001825 0 1 10 4 2 3 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_4 G r4_10) (r4_2 G r2_4) (r2_3 G) r3_11 (r11_9 G r9_11) (r9_8 G) (r8_0 G r0_8))
                              · exact Or.inr (fast10 185818598037025 0 1 6 7 3 2 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_4 (b4_5 G) b5_10 (b10_11 G) (b11_0 G b0_11))
                          · rcases e16 G with r1_8|b1_8
                            · rcases e48 G with r6_8|b6_8
                              · rcases e17 G with r1_9|b1_9
                                · exact Or.inl (fast9 111297501069345 0 1 9 4 10 11 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_4 G r4_9) r4_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) r6_8 (r8_0 G r0_8))
                                · exact Or.inr (fast10 148640301947425 0 1 9 6 4 5 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_6 G b6_9) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                              · rcases e7 G with r0_9|b0_9
                                · rcases e15 G with r1_7|b1_7
                                  · rcases e44 G with r5_8|b5_8
                                    · exact Or.inl (fast9 149070535852065 0 1 7 8 5 4 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_8 (r8_5 G r5_8) (r5_4 G) r4_10 (r10_11 G) (r11_9 G r9_11) (r9_0 G r0_9))
                                    · exact Or.inr (fast10 148730479155745 0 1 6 9 8 5 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_9 (b9_8 G) (b8_5 G b5_8) b5_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                                  · exact Or.inr (fast10 580731116065 0 1 7 5 4 6 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_5 G b5_7) (b5_4 G) b4_6 b6_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                                · exact Or.inr (fast10 93086842642465 0 1 5 10 11 3 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_10 (b10_11 G) (b11_3 G b3_11) b3_7 (b7_6 G) b6_8 (b8_9 G) (b9_0 G b0_9))
                            · exact Or.inr (fast10 113537637240865 0 1 8 9 3 11 10 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_3 G b3_9) b3_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_6 (b6_0 G b0_6))
                        · exact Or.inr (fast10 92868369743905 0 1 5 10 11 8 9 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_3 G b3_9) b3_7 (b7_6 G) (b6_0 G b0_6))
                · rcases e50 G with r6_10|b6_10
                  · rcases e19 G with r1_11|b1_11
                    · rcases e3 G with r0_5|b0_5
                      · exact Or.inl (fast9 59404860260385 0 1 11 7 6 10 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_7 G r7_11) (r7_6 G) r6_10 (r10_8 G r8_10) (r8_4 G r4_8) (r4_5 G) (r5_0 G r0_5))
                      · rcases e44 G with r5_8|b5_8
                        · exact Or.inl (fast9 108891723989025 0 1 10 6 7 11 4 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_6 G r6_10) (r6_7 G) r7_11 (r11_4 G r4_11) (r4_5 G) r5_8 (r8_0 G r0_8))
                        · exact Or.inr (fast10 363045755425 0 1 5 8 9 4 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_8 (b8_9 G) (b9_4 G b4_9) b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
                    · rcases e46 G with r5_10|b5_10
                      · rcases e34 G with r3_10|b3_10
                        · rcases e48 G with r6_8|b6_8
                          · exact Or.inl (fast9 108892323643425 0 1 10 5 4 11 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_5 G r5_10) (r5_4 G) r4_11 (r11_7 G r7_11) (r7_6 G) r6_8 (r8_0 G r0_8))
                          · exact Or.inr (fast10 371635558945 0 1 5 4 9 8 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
                        · exact Or.inr (fast10 57589514063905 0 1 11 10 3 9 4 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_3 G b3_10) b3_9 (b9_4 G b4_9) (b4_5 G) b5_7 (b7_6 G) (b6_0 G b0_6))
                      · exact Or.inr (fast10 57176875244065 0 1 11 10 5 4 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
                  · rcases e57 G with r8_11|b8_11
                    · rcases e35 G with r3_11|b3_11
                      · rcases e19 G with r1_11|b1_11
                        · rcases e21 G with r2_5|b2_5
                          · exact Or.inl (fast9 144074683479585 0 1 10 4 5 2 3 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_4 G r4_10) (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_11 (r11_8 G r8_11) (r8_0 G r0_8))
                          · rcases e16 G with r1_8|b1_8
                            · rcases e3 G with r0_5|b0_5
                              · exact Or.inl (fast9 113262592545825 0 1 8 2 3 11 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) (r2_3 G) r3_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) (r5_0 G r0_5))
                              · rcases e44 G with r5_8|b5_8
                                · rcases e9 G with r0_11|b0_11
                                  · exact Or.inl (fast9 161653984626465 0 1 10 4 5 8 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_4 G r4_10) (r4_5 G) r5_8 (r8_2 G r2_8) (r2_3 G) r3_11 (r11_0 G r0_11))
                                  · exact Or.inr (fast10 186163079176225 0 1 5 4 9 3 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_3 G b3_9) b3_7 (b7_6 G) b6_10 (b10_11 G) (b11_0 G b0_11))
                                · exact Or.inr (fast10 363045755425 0 1 5 8 9 4 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_8 (b8_9 G) (b9_4 G b4_9) b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
                            · exact Or.inr (fast10 289500846625 0 1 8 9 3 7 6 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_3 G b3_9) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) (b2_0 G b0_2))
                        · exact Or.inr (fast10 57176843786785 0 1 11 10 6 4 5 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_6 G b6_10) (b6_4 G b4_6) (b4_5 G) b5_7 (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
                      · rcases e16 G with r1_8|b1_8
                        · rcases e7 G with r0_9|b0_9
                          · rcases e48 G with r6_8|b6_8
                            · exact Or.inl (fast9 91914028449825 0 1 10 4 11 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_4 G r4_10) r4_11 (r11_7 G r7_11) (r7_6 G) r6_8 (r8_9 G) (r9_0 G r0_9))
                            · exact Or.inr (fast10 371635558945 0 1 5 4 9 8 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
                          · exact Or.inr (fast10 76555485786625 0 2 3 11 10 6 7 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_9 (b9_0 G b0_9))
                        · exact Or.inr (fast10 150921030234145 0 1 8 9 4 5 3 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_3 G b3_5) b3_11 (b11_10 G) (b10_6 G b6_10) (b6_0 G b0_6))
                    · exact Or.inr (fast10 130395294441505 0 1 5 4 6 10 11 8 9 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 b6_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_3 G b3_9) (b3_0 G b0_3))
          · rcases e50 G with r6_10|b6_10
            · rcases e34 G with r3_10|b3_10
              · rcases e14 G with r1_6|b1_6
                · exact Or.inl (fast9 94597778798625 0 1 6 7 11 10 3 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) r2_8 (r8_0 G r0_8))
                · rcases e3 G with r0_5|b0_5
                  · exact Or.inl (fast9 128133456134145 0 5 4 10 6 7 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) r4_10 (r10_6 G r6_10) (r6_7 G) r7_11 (r11_9 G r9_11) (r9_8 G) (r8_0 G r0_8))
                  · rcases e57 G with r8_11|b8_11
                    · rcases e22 G with r2_6|b2_6
                      · exact Or.inl (fast9 144076657673505 0 1 10 3 2 6 7 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_3 G r3_10) (r3_2 G) r2_6 (r6_7 G) r7_11 (r11_8 G r8_11) (r8_0 G r0_8))
                      · rcases e58 G with r9_10|b9_10
                        · rcases e11 G with r1_3|b1_3
                          · exact Or.inl (fast9 128133453852705 0 1 3 10 6 7 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_10 (r10_6 G r6_10) (r6_7 G) r7_11 (r11_9 G r9_11) (r9_8 G) (r8_0 G r0_8))
                          · rcases e26 G with r2_10|b2_10
                            · rcases e29 G with r3_5|b3_5
                              · exact Or.inl (fast9 115472212435200 2 3 5 4 8 11 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_8 r8_11 (r11_7 G r7_11) (r7_6 G) r6_10 (r10_2 G r2_10))
                              · rcases e54 G with r7_10|b7_10
                                · rcases e21 G with r2_5|b2_5
                                  · exact Or.inl (fast9 108883135176960 2 3 10 6 7 11 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_6 G r6_10) (r6_7 G) r7_11 (r11_8 G r8_11) (r8_4 G r4_8) (r4_5 G) (r5_2 G r2_5))
                                  · rcases e8 G with r0_10|b0_10
                                    · rcases e1 G with r0_3|b0_3
                                      · exact Or.inl (fast9 108883125245985 0 1 10 6 7 11 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_6 G r6_10) (r6_7 G) r7_11 (r11_8 G r8_11) (r8_2 G r2_8) (r2_3 G) (r3_0 G r0_3))
                                      · rcases e46 G with r5_10|b5_10
                                        · rcases e28 G with r3_4|b3_4
                                          · exact Or.inl (fast9 146275685310720 2 3 4 5 10 6 7 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 (r4_5 G) r5_10 (r10_6 G r6_10) (r6_7 G) r7_11 (r11_8 G r8_11) (r8_2 G r2_8))
                                          · rcases e16 G with r1_8|b1_8
                                            · rcases e12 G with r1_4|b1_4
                                              · exact Or.inl (fast9 146275685302305 0 1 4 5 10 6 7 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_10 (r10_6 G r6_10) (r6_7 G) r7_11 (r11_8 G r8_11) (r8_0 G r0_8))
                                              · rcases e48 G with r6_8|b6_8
                                                · rcases e2 G with r0_4|b0_4
                                                  · exact Or.inl (fast9 113264000827425 0 1 8 6 7 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_6 G r6_8) (r6_7 G) r7_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) (r4_0 G r0_4))
                                                  · rcases e10 G with r1_2|b1_2
                                                    · exact Or.inl (fast9 146275680928545 0 1 2 3 10 6 7 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_10 (r10_6 G r6_10) (r6_7 G) r7_11 (r11_8 G r8_11) (r8_0 G r0_8))
                                                    · rcases e44 G with r5_8|b5_8
                                                      · rcases e35 G with r3_11|b3_11
                                                        · exact Or.inl (fast9 115463619105825 0 1 8 2 3 11 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) (r2_3 G) r3_11 (r11_7 G r7_11) (r7_6 G) r6_10 (r10_0 G r0_10))
                                                        · rcases e32 G with r3_8|b3_8
                                                          · rcases e20 G with r2_4|b2_4
                                                            · exact Or.inl (fast9 113264000835840 2 3 8 6 7 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_6 G r6_8) (r6_7 G) r7_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) (r4_2 G r2_4))
                                                            · rcases e47 G with r5_11|b5_11
                                                              · exact Or.inl (fast9 115463624589345 0 1 8 4 5 11 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_4 G r4_8) (r4_5 G) r5_11 (r11_7 G r7_11) (r7_6 G) r6_10 (r10_0 G r0_10))
                                                              · rcases e27 G with r2_11|b2_11
                                                                · exact Or.inl (fast9 115463619101985 0 1 8 3 2 11 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_3 G r3_8) (r3_2 G) r2_11 (r11_7 G r7_11) (r7_6 G) r6_10 (r10_0 G r0_10))
                                                                · rcases e53 G with r7_9|b7_9
                                                                  · rcases e7 G with r0_9|b0_9
                                                                    · exact Or.inl (fast9 7230694904865 0 1 8 2 3 10 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) (r2_3 G) r3_10 (r10_6 G r6_10) (r6_7 G) r7_9 (r9_0 G r0_9))
                                                                    · exact Or.inr (fast10 123833626826785 0 1 6 7 5 4 11 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_11 (b11_2 G b2_11) (b2_3 G) b3_9 (b9_0 G b0_9))
                                                                  · exact Or.inr (fast10 88513274148385 0 1 4 5 11 2 3 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_11 (b11_2 G b2_11) (b2_3 G) b3_9 (b9_7 G b7_9) (b7_6 G) (b6_0 G b0_6))
                                                          · rcases e53 G with r7_9|b7_9
                                                            · rcases e39 G with r4_9|b4_9
                                                              · exact Or.inl (fast9 10322824200225 0 1 8 5 4 9 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_5 G r5_8) (r5_4 G) r4_9 (r9_7 G r7_9) (r7_6 G) r6_10 (r10_0 G r0_10))
                                                              · exact Or.inr (fast10 436384252705 0 1 2 3 8 9 4 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_7 (b7_6 G) (b6_0 G b0_6))
                                                            · exact Or.inr (fast10 435847512865 0 1 2 3 8 9 7 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 (b8_9 G) (b9_7 G b7_9) (b7_5 G b5_7) (b5_4 G) b4_6 (b6_0 G b0_6))
                                                      · exact Or.inr (fast10 371673678625 0 1 2 3 9 8 5 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_9 (b9_8 G) (b8_5 G b5_8) b5_7 (b7_6 G) (b6_4 G b4_6) (b4_0 G b0_4))
                                                · exact Or.inr (fast10 581267855905 0 1 4 5 7 6 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_7 (b7_6 G) b6_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                                            · exact Or.inr (fast10 290069043745 0 1 8 9 3 4 5 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_3 G b3_9) b3_4 (b4_5 G) b5_7 (b7_6 G) (b6_2 G b2_6) (b2_0 G b0_2))
                                        · exact Or.inr (fast10 92361245235745 0 1 5 10 11 4 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_10 (b10_11 G) (b11_4 G b4_11) b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
                                    · exact Or.inr (fast10 169326524511265 0 1 3 2 5 7 6 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_5 b5_7 (b7_6 G) (b6_4 G b4_6) b4_11 (b11_10 G) (b10_0 G b0_10))
                                · exact Or.inr (fast10 148435775337505 0 1 3 2 6 7 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_6 (b6_7 G) b7_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
                            · exact Or.inr (fast10 111053266957345 0 1 3 2 10 11 4 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_7 (b7_6 G) (b6_0 G b0_6))
                        · exact Or.inr (fast10 95039207541025 0 1 5 4 11 10 9 3 2 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_10 G) (b10_9 G b9_10) (b9_3 G b3_9) (b3_2 G) b2_6 (b6_0 G b0_6))
                    · exact Or.inr (fast10 88470323494945 0 1 5 4 11 8 9 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_8 G b8_11) (b8_9 G) (b9_3 G b3_9) b3_7 (b7_6 G) (b6_0 G b0_6))
              · exact Or.inr (fast10 131942556539425 0 1 5 7 6 4 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_7 (b7_6 G) (b6_4 G b4_6) b4_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
            · exact Or.inr (fast10 94560268360225 0 1 5 4 11 10 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
      · exact Or.inr (fast10 580981791265 0 1 5 7 6 4 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_7 (b7_6 G) (b6_4 G b4_6) b4_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))

theorem b910_756 (b0_2 : G.blue 0 2) (b4_6 : G.blue 4 6) (_r8_10 : G.red 8 10) (b1_5 : G.blue 1 5) (b3_7 : G.blue 3 7) (r9_11 : G.red 9 11) (r0_8 : G.red 0 8) (r4_10 : G.red 4 10) (b3_9 : G.blue 3 9) (r7_8 : G.red 7 8) (r1_10 : G.red 1 10) (r2_8 : G.red 2 8) (b5_6 : G.blue 5 6) (b7_11 : G.blue 7 11) (r3_10 : G.red 3 10) (r6_10 : G.red 6 10) (r4_8 : G.red 4 8) (b0_5 : G.blue 0 5) (b5_7 : G.blue 5 7) (b1_4 : G.blue 1 4) (r5_8 : G.red 5 8) (b1_2 : G.blue 1 2) (r8_11 : G.red 8 11) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e58 G with r9_10|b9_10
  · rcases e1 G with r0_3|b0_3
    · rcases e21 G with r2_5|b2_5
      · exact Or.inl (fast9 3325721352225 0 1 10 6 7 8 5 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_6 G r6_10) (r6_7 G) r7_8 (r8_5 G r5_8) (r5_2 G r2_5) (r2_3 G) (r3_0 G r0_3))
      · rcases e20 G with r2_4|b2_4
        · exact Or.inl (fast9 3325714470945 0 1 10 6 7 8 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_6 G r6_10) (r6_7 G) r7_8 (r8_4 G r4_8) (r4_2 G r2_4) (r2_3 G) (r3_0 G r0_3))
        · rcases e17 G with r1_9|b1_9
          · exact Or.inl (fast9 4634276370465 0 1 9 10 4 5 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 r9_10 (r10_4 G r4_10) (r4_5 G) r5_8 (r8_2 G r2_8) (r2_3 G) (r3_0 G r0_3))
          · rcases e9 G with r0_11|b0_11
            · rcases e26 G with r2_10|b2_10
              · exact Or.inl (fast9 163307548123905 0 3 2 10 4 5 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_10 (r10_4 G r4_10) (r4_5 G) r5_8 (r8_9 G) r9_11 (r11_0 G r0_11))
              · exact Or.inr (fast10 129950839489825 0 1 9 3 2 10 11 7 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_3 G b3_9) (b3_2 G) b2_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_5 G b5_6) (b5_0 G b0_5))
            · exact Or.inr (fast10 176130576762145 0 1 9 3 2 4 5 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_3 G b3_9) (b3_2 G) b2_4 (b4_5 G) b5_6 (b6_7 G) b7_11 (b11_0 G b0_11))
    · rcases e26 G with r2_10|b2_10
      · rcases e11 G with r1_3|b1_3
        · rcases e2 G with r0_4|b0_4
          · exact Or.inl (fast9 8819296515105 0 1 3 2 8 7 6 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_8 (r8_7 G r7_8) (r7_6 G) r6_10 (r10_4 G r4_10) (r4_0 G r0_4))
          · rcases e4 G with r0_6|b0_6
            · exact Or.inl (fast9 8817725617185 0 1 3 2 8 5 4 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_8 (r8_5 G r5_8) (r5_4 G) r4_10 (r10_6 G r6_10) (r6_0 G r0_6))
            · rcases e46 G with r5_10|b5_10
              · rcases e5 G with r0_7|b0_7
                · exact Or.inl (fast9 7720606774305 0 1 3 2 8 4 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_8 (r8_4 G r4_8) r4_10 (r10_6 G r6_10) (r6_7 G) (r7_0 G r0_7))
                · rcases e9 G with r0_11|b0_11
                  · exact Or.inl (fast9 167147250005025 0 1 3 2 8 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_8 (r8_4 G r4_8) (r4_5 G) r5_10 (r10_11 G) (r11_0 G r0_11))
                  · rcases e39 G with r4_9|b4_9
                    · exact Or.inl (fast9 6085975421985 0 1 3 2 10 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_10 (r10_5 G r5_10) (r5_4 G) r4_9 (r9_8 G) (r8_0 G r0_8))
                    · exact Or.inr (fast10 176268015715105 0 1 2 3 9 4 5 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_9 (b9_4 G b4_9) (b4_5 G) b5_6 (b6_7 G) b7_11 (b11_0 G b0_11))
              · exact Or.inr (fast10 113251216605985 0 1 2 3 7 11 10 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 b7_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_6 (b6_0 G b0_6))
        · rcases e30 G with r3_6|b3_6
          · rcases e37 G with r4_7|b4_7
            · exact Or.inl (fast9 3339169846305 0 1 10 2 3 6 7 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_2 G r2_10) (r2_3 G) r3_6 (r6_7 G) (r7_4 G r4_7) r4_8 (r8_0 G r0_8))
            · rcases e15 G with r1_7|b1_7
              · exact Or.inl (fast9 7736109061665 0 1 7 6 3 2 10 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_10 (r10_4 G r4_10) r4_8 (r8_0 G r0_8))
              · rcases e5 G with r0_7|b0_7
                · exact Or.inl (fast9 3322560149025 0 1 10 4 8 2 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_4 G r4_10) r4_8 (r8_2 G r2_8) (r2_3 G) r3_6 (r6_7 G) (r7_0 G r0_7))
                · rcases e48 G with r6_8|b6_8
                  · rcases e21 G with r2_5|b2_5
                    · exact Or.inl (fast9 3337329341985 0 1 10 4 5 2 3 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_4 G r4_10) (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_6 r6_8 (r8_0 G r0_8))
                    · rcases e53 G with r7_9|b7_9
                      · exact Or.inl (fast9 3888925135905 0 1 10 2 3 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_2 G r2_10) (r2_3 G) r3_6 (r6_7 G) r7_9 (r9_8 G) (r8_0 G r0_8))
                      · rcases e27 G with r2_11|b2_11
                        · exact Or.inl (fast9 127032314844705 0 1 10 6 3 2 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_6 G r6_10) (r6_3 G r3_6) (r3_2 G) r2_11 (r11_9 G r9_11) (r9_8 G) (r8_0 G r0_8))
                        · rcases e8 G with r0_10|b0_10
                          · rcases e16 G with r1_8|b1_8
                            · rcases e46 G with r5_10|b5_10
                              · rcases e20 G with r2_4|b2_4
                                · exact Or.inl (fast9 9908628321825 0 1 8 5 4 2 3 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_5 G r5_8) (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_6 r6_10 (r10_0 G r0_10))
                                · rcases e2 G with r0_4|b0_4
                                  · exact Or.inl (fast9 7709575959585 0 1 8 2 3 6 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) (r2_3 G) r3_6 r6_10 (r10_5 G r5_10) (r5_4 G) (r4_0 G r0_4))
                                  · rcases e7 G with r0_9|b0_9
                                    · exact Or.inl (fast9 149065530627105 0 1 8 2 3 6 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) (r2_3 G) r3_6 r6_10 (r10_11 G) (r11_9 G r9_11) (r9_0 G r0_9))
                                    · exact Or.inr (fast10 123834196006945 0 1 4 5 6 7 11 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 (b6_7 G) b7_11 (b11_2 G b2_11) (b2_3 G) b3_9 (b9_0 G b0_9))
                              · exact Or.inr (fast10 75868859245345 0 1 2 11 10 5 4 6 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_6 (b6_7 G) (b7_3 G b3_7) (b3_0 G b0_3))
                            · exact Or.inr (fast10 290606044705 0 1 8 9 3 2 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_5 (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
                          · exact Or.inr (fast10 169327061251105 0 1 3 2 5 4 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_5 (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
                  · exact Or.inr (fast10 372178961185 0 1 2 3 9 8 6 4 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_9 (b9_8 G) (b8_6 G b6_8) (b6_4 G b4_6) (b4_5 G) b5_7 (b7_0 G b0_7))
          · rcases e8 G with r0_10|b0_10
            · rcases e29 G with r3_5|b3_5
              · rcases e23 G with r2_7|b2_7
                · exact Or.inl (fast9 3339342604065 0 1 10 4 5 3 2 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_4 G r4_10) (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_7 r7_8 (r8_0 G r0_8))
                · rcases e37 G with r4_7|b4_7
                  · exact Or.inl (fast9 3339343844385 0 1 10 2 3 5 4 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_2 G r2_10) (r2_3 G) r3_5 (r5_4 G) r4_7 r7_8 (r8_0 G r0_8))
                  · rcases e16 G with r1_8|b1_8
                    · rcases e2 G with r0_4|b0_4
                      · exact Or.inl (fast9 6611121303585 0 1 8 7 6 10 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_7 G r7_8) (r7_6 G) r6_10 (r10_3 G r3_10) r3_5 (r5_4 G) (r4_0 G r0_4))
                      · rcases e22 G with r2_6|b2_6
                        · exact Or.inl (fast9 9908629301025 0 1 8 4 5 3 2 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_4 G r4_8) (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_6 r6_10 (r10_0 G r0_10))
                        · rcases e41 G with r4_11|b4_11
                          · exact Or.inl (fast9 150645984678945 0 1 8 2 3 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) (r2_3 G) r3_5 (r5_4 G) r4_11 (r11_10 G) (r10_0 G r0_10))
                          · rcases e46 G with r5_10|b5_10
                            · rcases e7 G with r0_9|b0_9
                              · exact Or.inl (fast9 9427459986465 0 1 8 2 3 5 4 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) (r2_3 G) r3_5 (r5_4 G) r4_10 (r10_9 G r9_10) (r9_0 G r0_9))
                              · exact Or.inr (fast10 88649856489505 0 1 5 4 11 7 6 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_7 G b7_11) (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_9 (b9_0 G b0_9))
                            · exact Or.inr (fast10 150634798465825 0 1 2 3 6 7 4 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_6 (b6_7 G) (b7_4 G b4_7) b4_11 (b11_10 G) (b10_5 G b5_10) (b5_0 G b0_5))
                    · exact Or.inr (fast10 289787172385 0 1 8 9 3 2 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
              · rcases e37 G with r4_7|b4_7
                · rcases e14 G with r1_6|b1_6
                  · exact Or.inl (fast9 9926800115745 0 1 6 7 4 5 8 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_4 G r4_7) (r4_5 G) r5_8 (r8_2 G r2_8) r2_10 (r10_0 G r0_10))
                  · rcases e4 G with r0_6|b0_6
                    · exact Or.inl (fast9 3322314949665 0 1 10 2 8 5 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_2 G r2_10) r2_8 (r8_5 G r5_8) (r5_4 G) r4_7 (r7_6 G) (r6_0 G r0_6))
                    · rcases e46 G with r5_10|b5_10
                      · rcases e22 G with r2_6|b2_6
                        · exact Or.inl (fast9 3338892936225 0 1 10 2 6 7 4 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_2 G r2_10) r2_6 (r6_7 G) (r7_4 G r4_7) (r4_5 G) r5_8 (r8_0 G r0_8))
                        · rcases e48 G with r6_8|b6_8
                          · rcases e35 G with r3_11|b3_11
                            · exact Or.inl (fast9 62691361562880 2 3 11 8 5 4 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_8 G r8_11) (r8_5 G r5_8) (r5_4 G) r4_7 (r7_6 G) r6_10 (r10_2 G r2_10))
                            · rcases e16 G with r1_8|b1_8
                              · rcases e21 G with r2_5|b2_5
                                · exact Or.inl (fast9 9910508454945 0 1 8 2 5 4 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) r2_5 (r5_4 G) r4_7 (r7_6 G) r6_10 (r10_0 G r0_10))
                                · rcases e45 G with r5_9|b5_9
                                  · exact Or.inl (fast9 10459662385185 0 1 8 6 7 4 5 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_6 G r6_8) (r6_7 G) (r7_4 G r4_7) (r4_5 G) r5_9 r9_10 (r10_0 G r0_10))
                                  · rcases e9 G with r0_11|b0_11
                                    · exact Or.inl (fast9 167140384899105 0 1 8 5 4 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_5 G r5_8) (r5_4 G) r4_7 (r7_6 G) r6_10 (r10_11 G) (r11_0 G r0_11))
                                    · exact Or.inr (fast10 176268014732065 0 1 2 3 9 5 4 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_9 (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_0 G b0_11))
                              · exact Or.inr (fast10 105842903437345 0 1 8 9 3 11 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_3 G b3_9) b3_11 (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                          · exact Or.inr (fast10 581267855905 0 1 4 5 7 6 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_7 (b7_6 G) b6_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                      · exact Or.inr (fast10 113251216605985 0 1 2 3 7 11 10 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 b7_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_6 (b6_0 G b0_6))
                · rcases e48 G with r6_8|b6_8
                  · rcases e15 G with r1_7|b1_7
                    · rcases e2 G with r0_4|b0_4
                      · exact Or.inl (fast9 8818440893985 0 1 7 6 8 2 3 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_8 (r8_2 G r2_8) (r2_3 G) r3_10 (r10_4 G r4_10) (r4_0 G r0_4))
                      · rcases e46 G with r5_10|b5_10
                        · rcases e22 G with r2_6|b2_6
                          · exact Or.inl (fast9 7736109065505 0 1 7 6 2 3 10 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_10 (r10_4 G r4_10) r4_8 (r8_0 G r0_8))
                          · rcases e28 G with r3_4|b3_4
                            · exact Or.inl (fast9 9917952456225 0 1 7 6 8 2 3 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_8 (r8_2 G r2_8) (r2_3 G) r3_4 r4_10 (r10_0 G r0_10))
                            · rcases e9 G with r0_11|b0_11
                              · exact Or.inl (fast9 167148114703905 0 1 7 6 8 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_8 (r8_2 G r2_8) (r2_3 G) r3_10 (r10_11 G) (r11_0 G r0_11))
                              · rcases e39 G with r4_9|b4_9
                                · exact Or.inl (fast9 151136476987425 0 1 7 6 8 4 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_8 (r8_4 G r4_8) r4_9 r9_11 (r11_10 G) (r10_0 G r0_10))
                                · exact Or.inr (fast10 176268015715105 0 1 2 3 9 4 5 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_9 (b9_4 G b4_9) (b4_5 G) b5_6 (b6_7 G) b7_11 (b11_0 G b0_11))
                        · exact Or.inr (fast10 129744676471585 0 1 2 3 5 10 11 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 b5_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_0 G b0_4))
                    · rcases e46 G with r5_10|b5_10
                      · rcases e23 G with r2_7|b2_7
                        · rcases e28 G with r3_4|b3_4
                          · exact Or.inl (fast9 3339203139105 0 1 10 4 3 2 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_4 G r4_10) (r4_3 G r3_4) (r3_2 G) r2_7 (r7_6 G) r6_8 (r8_0 G r0_8))
                          · rcases e14 G with r1_6|b1_6
                            · exact Or.inl (fast9 7736360723745 0 1 6 7 2 3 10 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_10 (r10_4 G r4_10) r4_8 (r8_0 G r0_8))
                            · rcases e35 G with r3_11|b3_11
                              · exact Or.inl (fast9 144076087260705 0 1 10 6 7 2 3 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_6 G r6_10) (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_11 (r11_8 G r8_11) (r8_0 G r0_8))
                              · rcases e16 G with r1_8|b1_8
                                · rcases e4 G with r0_6|b0_6
                                  · exact Or.inl (fast9 6612258653985 0 1 8 4 5 10 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_4 G r4_8) (r4_5 G) r5_10 (r10_2 G r2_10) r2_7 (r7_6 G) (r6_0 G r0_6))
                                  · rcases e2 G with r0_4|b0_4
                                    · exact Or.inl (fast9 7710918116385 0 1 8 2 7 6 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) r2_7 (r7_6 G) r6_10 (r10_5 G r5_10) (r5_4 G) (r4_0 G r0_4))
                                    · rcases e54 G with r7_10|b7_10
                                      · rcases e32 G with r3_8|b3_8
                                        · rcases e49 G with r6_9|b6_9
                                          · exact Or.inl (fast9 151128457085985 0 1 8 2 7 6 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) r2_7 (r7_6 G) r6_9 r9_11 (r11_10 G) (r10_0 G r0_10))
                                          · rcases e51 G with r6_11|b6_11
                                            · exact Or.inl (fast9 150647705978145 0 1 8 3 2 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_3 G r3_8) (r3_2 G) r2_7 (r7_6 G) r6_11 (r11_10 G) (r10_0 G r0_10))
                                            · rcases e39 G with r4_9|b4_9
                                              · exact Or.inl (fast9 113608730353920 2 3 8 4 9 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_4 G r4_8) r4_9 r9_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_2 G r2_7))
                                              · exact Or.inr (fast10 88512425181985 0 1 2 3 11 7 6 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_11 (b11_7 G b7_11) (b7_6 G) b6_9 (b9_4 G b4_9) (b4_5 G) (b5_0 G b0_5))
                                        · rcases e39 G with r4_9|b4_9
                                          · exact Or.inl (fast9 3743471182080 2 3 10 5 4 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_5 G r5_10) (r5_4 G) r4_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_2 G r2_7))
                                          · exact Or.inr (fast10 436384252705 0 1 2 3 8 9 4 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_7 (b7_6 G) (b6_0 G b0_6))
                                      · exact Or.inr (fast10 94560056787745 0 1 2 3 11 10 7 4 5 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_11 (b11_10 G) (b10_7 G b7_10) (b7_4 G b4_7) (b4_5 G) b5_6 (b6_0 G b0_6))
                                · exact Or.inr (fast10 105842903437345 0 1 8 9 3 11 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_3 G b3_9) b3_11 (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                        · rcases e16 G with r1_8|b1_8
                          · rcases e5 G with r0_7|b0_7
                            · rcases e22 G with r2_6|b2_6
                              · exact Or.inl (fast9 6612510312225 0 1 8 4 5 10 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_4 G r4_8) (r4_5 G) r5_10 (r10_2 G r2_10) r2_6 (r6_7 G) (r7_0 G r0_7))
                              · rcases e28 G with r3_4|b3_4
                                · exact Or.inl (fast9 7712016847905 0 1 8 2 3 4 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) (r2_3 G) r3_4 r4_10 (r10_6 G r6_10) (r6_7 G) (r7_0 G r0_7))
                                · rcases e51 G with r6_11|b6_11
                                  · exact Or.inl (fast9 129757807137825 0 1 8 2 3 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) (r2_3 G) r3_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_0 G r0_7))
                                  · rcases e54 G with r7_10|b7_10
                                    · rcases e21 G with r2_5|b2_5
                                      · exact Or.inl (fast9 7712022070305 0 1 8 2 5 4 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) r2_5 (r5_4 G) r4_10 (r10_6 G r6_10) (r6_7 G) (r7_0 G r0_7))
                                      · rcases e49 G with r6_9|b6_9
                                        · exact Or.inl (fast9 7093541164065 0 1 8 2 3 10 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) (r2_3 G) r3_10 (r10_9 G r9_10) (r9_6 G r6_9) (r6_7 G) (r7_0 G r0_7))
                                        · rcases e32 G with r3_8|b3_8
                                          · rcases e20 G with r2_4|b2_4
                                            · exact Or.inl (fast9 7712023053345 0 1 8 2 4 5 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) r2_4 (r4_5 G) r5_10 (r10_6 G r6_10) (r6_7 G) (r7_0 G r0_7))
                                            · rcases e19 G with r1_11|b1_11
                                              · exact Or.inl (fast9 60492869559585 0 1 11 8 2 3 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_8 G r8_11) (r8_2 G r2_8) (r2_3 G) r3_10 (r10_6 G r6_10) (r6_7 G) (r7_0 G r0_7))
                                              · exact Or.inr (fast10 53190043727905 0 1 11 7 6 9 3 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_7 G b7_11) (b7_6 G) b6_9 (b9_3 G b3_9) (b3_2 G) b2_4 (b4_5 G) (b5_0 G b0_5))
                                          · exact Or.inr (fast10 436067713825 0 1 2 3 8 9 6 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_4 G b4_7) (b4_5 G) (b5_0 G b0_5))
                                    · exact Or.inr (fast10 113251940123425 0 1 2 3 6 11 10 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_6 b6_11 (b11_10 G) (b10_7 G b7_10) (b7_4 G b4_7) (b4_5 G) (b5_0 G b0_5))
                            · rcases e28 G with r3_4|b3_4
                              · rcases e22 G with r2_6|b2_6
                                · exact Or.inl (fast9 9908628317985 0 1 8 5 4 3 2 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_5 G r5_8) (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_6 r6_10 (r10_0 G r0_10))
                                · rcases e25 G with r2_9|b2_9
                                  · exact Or.inl (fast9 151127014528545 0 1 8 4 3 2 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_4 G r4_8) (r4_3 G r3_4) (r3_2 G) r2_9 r9_11 (r11_10 G) (r10_0 G r0_10))
                                  · rcases e32 G with r3_8|b3_8
                                    · rcases e14 G with r1_6|b1_6
                                      · exact Or.inl (fast9 9918204114465 0 1 6 7 8 2 3 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_8 (r8_2 G r2_8) (r2_3 G) r3_4 r4_10 (r10_0 G r0_10))
                                      · rcases e27 G with r2_11|b2_11
                                        · exact Or.inl (fast9 150645982455585 0 1 8 5 4 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_5 G r5_8) (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_11 (r11_10 G) (r10_0 G r0_10))
                                        · rcases e54 G with r7_10|b7_10
                                          · rcases e4 G with r0_6|b0_6
                                            · exact Or.inl (fast9 8809136673825 0 1 8 2 3 4 5 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) (r2_3 G) r3_4 (r4_5 G) r5_10 (r10_6 G r6_10) (r6_0 G r0_6))
                                            · rcases e45 G with r5_9|b5_9
                                              · exact Or.inl (fast9 10458253120545 0 1 8 2 3 4 5 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) (r2_3 G) r3_4 (r4_5 G) r5_9 r9_10 (r10_0 G r0_10))
                                              · exact Or.inr (fast10 141083673847585 0 1 4 5 9 3 2 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_3 G b3_9) (b3_2 G) b2_11 (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                                          · exact Or.inr (fast10 75868040373025 0 1 2 11 10 7 6 4 5 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_0 G b0_3))
                                    · exact Or.inr (fast10 299195982625 0 1 2 9 8 3 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_9 (b9_8 G) (b8_3 G b3_8) b3_5 (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
                              · rcases e32 G with r3_8|b3_8
                                · rcases e2 G with r0_4|b0_4
                                  · rcases e21 G with r2_5|b2_5
                                    · exact Or.inl (fast9 5510519154465 0 1 8 6 10 3 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_6 G r6_8) r6_10 (r10_3 G r3_10) (r3_2 G) r2_5 (r5_4 G) (r4_0 G r0_4))
                                    · rcases e14 G with r1_6|b1_6
                                      · exact Or.inl (fast9 8818692552225 0 1 6 7 8 2 3 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_8 (r8_2 G r2_8) (r2_3 G) r3_10 (r10_4 G r4_10) (r4_0 G r0_4))
                                      · rcases e54 G with r7_10|b7_10
                                        · rcases e22 G with r2_6|b2_6
                                          · exact Or.inl (fast9 7711169774625 0 1 8 2 6 7 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) r2_6 (r6_7 G) r7_10 (r10_5 G r5_10) (r5_4 G) (r4_0 G r0_4))
                                          · rcases e19 G with r1_11|b1_11
                                            · exact Or.inl (fast9 60490328401185 0 1 11 8 2 3 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_8 G r8_11) (r8_2 G r2_8) (r2_3 G) r3_10 (r10_5 G r5_10) (r5_4 G) (r4_0 G r0_4))
                                            · rcases e45 G with r5_9|b5_9
                                              · exact Or.inl (fast9 7091000005665 0 1 8 2 3 10 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) (r2_3 G) r3_10 (r10_9 G r9_10) (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
                                              · exact Or.inr (fast10 53327479347745 0 1 11 7 6 4 5 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                                        · rcases e27 G with r2_11|b2_11
                                          · exact Or.inl (fast9 113262591558945 0 1 8 3 2 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_3 G r3_8) (r3_2 G) r2_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) (r4_0 G r0_4))
                                          · exact Or.inr (fast10 75868041478945 0 1 2 11 10 7 6 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_3 G b3_6) b3_4 (b4_5 G) (b5_0 G b0_5))
                                  · rcases e54 G with r7_10|b7_10
                                    · rcases e4 G with r0_6|b0_6
                                      · rcases e20 G with r2_4|b2_4
                                        · exact Or.inl (fast9 7711771395105 0 1 8 2 4 5 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) r2_4 (r4_5 G) r5_10 (r10_7 G r7_10) (r7_6 G) (r6_0 G r0_6))
                                        · rcases e21 G with r2_5|b2_5
                                          · exact Or.inl (fast9 7711770412065 0 1 8 2 5 4 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) r2_5 (r5_4 G) r4_10 (r10_7 G r7_10) (r7_6 G) (r6_0 G r0_6))
                                          · rcases e19 G with r1_11|b1_11
                                            · exact Or.inl (fast9 60492617901345 0 1 11 8 2 3 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_8 G r8_11) (r8_2 G r2_8) (r2_3 G) r3_10 (r10_7 G r7_10) (r7_6 G) (r6_0 G r0_6))
                                            · rcases e53 G with r7_9|b7_9
                                              · exact Or.inl (fast9 7093289505825 0 1 8 2 3 10 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) (r2_3 G) r3_10 (r10_9 G r9_10) (r9_7 G r7_9) (r7_6 G) (r6_0 G r0_6))
                                              · rcases e17 G with r1_9|b1_9
                                                · exact Or.inl (fast9 7922218198305 0 1 9 8 2 3 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) r3_10 (r10_7 G r7_10) (r7_6 G) (r6_0 G r0_6))
                                                · rcases e27 G with r2_11|b2_11
                                                  · exact Or.inl (fast9 113264881059105 0 1 8 3 2 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_3 G r3_8) (r3_2 G) r2_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_0 G r0_6))
                                                  · exact Or.inr (fast10 105761299055905 0 1 9 3 2 11 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_3 G b3_9) (b3_2 G) b2_11 (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                                      · rcases e14 G with r1_6|b1_6
                                        · rcases e20 G with r2_4|b2_4
                                          · exact Or.inl (fast9 9918212408865 0 1 6 7 8 2 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_8 (r8_2 G r2_8) r2_4 (r4_5 G) r5_10 (r10_0 G r0_10))
                                          · rcases e21 G with r2_5|b2_5
                                            · exact Or.inl (fast9 9918211425825 0 1 6 7 8 2 5 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_8 (r8_2 G r2_8) r2_5 (r5_4 G) r4_10 (r10_0 G r0_10))
                                            · rcases e9 G with r0_11|b0_11
                                              · exact Or.inl (fast9 167148366362145 0 1 6 7 8 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_8 (r8_2 G r2_8) (r2_3 G) r3_10 (r10_11 G) (r11_0 G r0_11))
                                              · rcases e53 G with r7_9|b7_9
                                                · exact Or.inl (fast9 10266095945505 0 1 6 7 9 8 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) r3_10 (r10_0 G r0_10))
                                                · rcases e7 G with r0_9|b0_9
                                                  · exact Or.inl (fast9 9437167253025 0 1 6 7 8 2 3 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_8 (r8_2 G r2_8) (r2_3 G) r3_10 (r10_9 G r9_10) (r9_0 G r0_9))
                                                  · rcases e27 G with r2_11|b2_11
                                                    · exact Or.inl (fast9 150655691941665 0 1 6 7 8 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_8 (r8_3 G r3_8) (r3_2 G) r2_11 (r11_10 G) (r10_0 G r0_10))
                                                    · exact Or.inr (fast10 176404595706145 0 1 4 5 6 7 9 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 (b6_7 G) b7_9 (b9_3 G b3_9) (b3_2 G) b2_11 (b11_0 G b0_11))
                                        · rcases e22 G with r2_6|b2_6
                                          · rcases e35 G with r3_11|b3_11
                                            · exact Or.inl (fast9 150647135565345 0 1 8 7 6 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_7 G r7_8) (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_11 (r11_10 G) (r10_0 G r0_10))
                                            · rcases e53 G with r7_9|b7_9
                                              · exact Or.inl (fast9 151128708744225 0 1 8 2 6 7 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) r2_6 (r6_7 G) r7_9 r9_11 (r11_10 G) (r10_0 G r0_10))
                                              · rcases e39 G with r4_9|b4_9
                                                · exact Or.inl (fast9 113608478695680 2 3 8 4 9 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_4 G r4_8) r4_9 r9_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_2 G r2_6))
                                                · rcases e47 G with r5_11|b5_11
                                                  · exact Or.inl (fast9 113264886554880 2 3 8 4 5 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_4 G r4_8) (r4_5 G) r5_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_2 G r2_6))
                                                  · exact Or.inr (fast10 141083677180705 0 1 2 3 9 4 5 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_9 (b9_4 G b4_9) (b4_5 G) b5_11 (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                                          · rcases e20 G with r2_4|b2_4
                                            · rcases e45 G with r5_9|b5_9
                                              · exact Or.inl (fast9 151127020864545 0 1 8 2 4 5 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) r2_4 (r4_5 G) r5_9 r9_11 (r11_10 G) (r10_0 G r0_10))
                                              · rcases e35 G with r3_11|b3_11
                                                · exact Or.inl (fast9 150645982459425 0 1 8 5 4 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_5 G r5_8) (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_11 (r11_10 G) (r10_0 G r0_10))
                                                · rcases e9 G with r0_11|b0_11
                                                  · exact Or.inl (fast9 167138660074785 0 1 8 3 2 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_3 G r3_8) (r3_2 G) r2_4 (r4_5 G) r5_10 (r10_11 G) (r11_0 G r0_11))
                                                  · exact Or.inr (fast10 176268014732065 0 1 2 3 9 5 4 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_9 (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_0 G b0_11))
                                            · rcases e21 G with r2_5|b2_5
                                              · rcases e39 G with r4_9|b4_9
                                                · exact Or.inl (fast9 151127019881505 0 1 8 2 5 4 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) r2_5 (r5_4 G) r4_9 r9_11 (r11_10 G) (r10_0 G r0_10))
                                                · rcases e35 G with r3_11|b3_11
                                                  · exact Or.inl (fast9 150645983442465 0 1 8 4 5 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_4 G r4_8) (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_11 (r11_10 G) (r10_0 G r0_10))
                                                  · rcases e9 G with r0_11|b0_11
                                                    · exact Or.inl (fast9 167138659091745 0 1 8 3 2 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_3 G r3_8) (r3_2 G) r2_5 (r5_4 G) r4_10 (r10_11 G) (r11_0 G r0_11))
                                                    · exact Or.inr (fast10 176268015715105 0 1 2 3 9 4 5 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_9 (b9_4 G b4_9) (b4_5 G) b5_6 (b6_7 G) b7_11 (b11_0 G b0_11))
                                              · rcases e7 G with r0_9|b0_9
                                                · rcases e39 G with r4_9|b4_9
                                                  · exact Or.inl (fast9 7228437845025 0 1 8 2 3 10 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) (r2_3 G) r3_10 (r10_5 G r5_10) (r5_4 G) r4_9 (r9_0 G r0_9))
                                                  · rcases e19 G with r1_11|b1_11
                                                    · rcases e27 G with r2_11|b2_11
                                                      · exact Or.inl (fast9 62697941455905 0 1 11 2 3 8 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_2 G r2_11) (r2_3 G) r3_8 (r8_4 G r4_8) (r4_5 G) r5_10 (r10_0 G r0_10))
                                                      · exact Or.inr (fast10 141083672864545 0 1 5 4 9 3 2 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_3 G b3_9) (b3_2 G) b2_11 (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                                                    · exact Or.inr (fast10 53327482680865 0 1 11 7 6 2 3 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_7 G b7_11) (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_9 (b9_4 G b4_9) (b4_5 G) (b5_0 G b0_5))
                                                · rcases e41 G with r4_11|b4_11
                                                  · rcases e19 G with r1_11|b1_11
                                                    · exact Or.inl (fast9 62697938126625 0 1 11 4 5 8 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_4 G r4_11) (r4_5 G) r5_8 (r8_2 G r2_8) (r2_3 G) r3_10 (r10_0 G r0_10))
                                                    · exact Or.inr (fast10 53464918300705 0 1 11 7 6 4 5 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_9 (b9_0 G b0_9))
                                                  · exact Or.inr (fast10 88649856489505 0 1 5 4 11 7 6 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_7 G b7_11) (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_9 (b9_0 G b0_9))
                                    · rcases e27 G with r2_11|b2_11
                                      · rcases e9 G with r0_11|b0_11
                                        · exact Or.inl (fast9 164939634604065 0 1 8 4 5 10 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_4 G r4_8) (r4_5 G) r5_10 (r10_3 G r3_10) (r3_2 G) r2_11 (r11_0 G r0_11))
                                        · exact Or.inr (fast10 185819736654625 0 1 2 3 4 5 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 (b4_5 G) b5_6 (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
                                      · exact Or.inr (fast10 75868041478945 0 1 2 11 10 7 6 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_3 G b3_6) b3_4 (b4_5 G) (b5_0 G b0_5))
                                · rcases e49 G with r6_9|b6_9
                                  · rcases e39 G with r4_9|b4_9
                                    · exact Or.inl (fast9 10321972887585 0 1 8 7 6 9 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_7 G r7_8) (r7_6 G) r6_9 (r9_4 G r4_9) (r4_5 G) r5_10 (r10_0 G r0_10))
                                    · exact Or.inr (fast10 436635910945 0 1 2 3 8 9 4 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_6 (b6_7 G) (b7_0 G b0_7))
                                  · exact Or.inr (fast10 436603470625 0 1 2 3 8 9 6 4 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 (b8_9 G) (b9_6 G b6_9) (b6_4 G b4_6) (b4_5 G) b5_7 (b7_0 G b0_7))
                          · exact Or.inr (fast10 289787172385 0 1 8 9 3 2 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                      · exact Or.inr (fast10 111052692101665 0 1 4 5 10 11 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
                  · exact Or.inr (fast10 371643204385 0 1 2 3 9 8 6 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_4 G b4_7) (b4_5 G) (b5_0 G b0_5))
            · exact Or.inr (fast10 169327029797665 0 1 2 3 6 4 5 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_6 (b6_4 G b4_6) (b4_5 G) b5_7 b7_11 (b11_10 G) (b10_0 G b0_10))
      · exact Or.inr (fast10 131943094266145 0 1 4 5 6 7 11 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 (b6_7 G) b7_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) (b3_0 G b0_3))
  · exact Or.inr (fast10 130088278442785 0 1 2 3 9 10 11 7 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_9 b9_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_5 G b5_6) (b5_0 G b0_5))

theorem b910_757 (b0_2 : G.blue 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (b1_5 : G.blue 1 5) (b3_7 : G.blue 3 7) (r9_11 : G.red 9 11) (r0_8 : G.red 0 8) (r4_10 : G.red 4 10) (b3_9 : G.blue 3 9) (r7_8 : G.red 7 8) (b1_10 : G.blue 1 10) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e47 G with r5_11|b5_11
  · rcases e51 G with r6_11|b6_11
    · rcases e24 G with r2_8|b2_8
      · rcases e9 G with r0_11|b0_11
        · rcases e11 G with r1_3|b1_3
          · exact Or.inl (fast9 164948227863585 0 1 3 2 8 10 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_8 r8_10 (r10_4 G r4_10) (r4_5 G) r5_11 (r11_0 G r0_11))
          · rcases e29 G with r3_5|b3_5
            · exact Or.inl (fast9 111091597451520 2 3 5 4 10 11 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) r7_8 (r8_2 G r2_8))
            · rcases e15 G with r1_7|b1_7
              · exact Or.inl (fast9 96796557115425 0 1 7 6 11 5 4 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_11 (r11_5 G r5_11) (r5_4 G) r4_10 (r10_8 G r8_10) (r8_0 G r0_8))
              · rcases e44 G with r5_8|b5_8
                · rcases e14 G with r1_6|b1_6
                  · exact Or.inl (fast9 167148373082145 0 1 6 7 8 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_8 (r8_5 G r5_8) (r5_4 G) r4_10 (r10_11 G) (r11_0 G r0_11))
                  · rcases e53 G with r7_9|b7_9
                    · rcases e12 G with r1_4|b1_4
                      · exact Or.inl (fast9 158765483753505 0 1 4 5 8 9 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) r6_11 (r11_0 G r0_11))
                      · rcases e28 G with r3_4|b3_4
                        · exact Or.inl (fast9 88551324852480 2 3 4 5 11 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 (r4_5 G) r5_11 (r11_6 G r6_11) (r6_7 G) r7_9 (r9_8 G) (r8_2 G r2_8))
                        · rcases e8 G with r0_10|b0_10
                          · exact Or.inl (fast9 115664634773505 0 8 9 7 6 11 5 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) r6_11 (r11_5 G r5_11) (r5_4 G) r4_10 (r10_0 G r0_10))
                          · rcases e57 G with r8_11|b8_11
                            · rcases e27 G with r2_11|b2_11
                              · rcases e30 G with r3_6|b3_6
                                · exact Or.inl (fast9 167148373090560 2 3 6 7 8 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_7 G) r7_8 (r8_5 G r5_8) (r5_4 G) r4_10 (r10_11 G) (r11_2 G r2_11))
                                · rcases e55 G with r7_11|b7_11
                                  · rcases e34 G with r3_10|b3_10
                                    · exact Or.inl (fast9 161655997866240 2 3 10 4 5 8 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_4 G r4_10) (r4_5 G) r5_8 (r8_7 G r7_8) (r7_6 G) r6_11 (r11_2 G r2_11))
                                    · rcases e19 G with r1_11|b1_11
                                      · rcases e1 G with r0_3|b0_3
                                        · exact Or.inl (fast9 59403697231905 0 1 11 5 4 10 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_5 G r5_11) (r5_4 G) r4_10 (r10_8 G r8_10) (r8_2 G r2_8) (r2_3 G) (r3_0 G r0_3))
                                        · rcases e42 G with r5_6|b5_6
                                          · exact Or.inl (fast9 61612470239265 0 1 11 7 6 5 4 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_7 G r7_11) (r7_6 G) (r6_5 G r5_6) (r5_4 G) r4_10 (r10_8 G r8_10) (r8_0 G r0_8))
                                          · rcases e41 G with r4_11|b4_11
                                            · rcases e58 G with r9_10|b9_10
                                              · rcases e4 G with r0_6|b0_6
                                                · exact Or.inl (fast9 53285668257825 0 1 11 4 5 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_4 G r4_11) (r4_5 G) r5_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_0 G r0_6))
                                                · rcases e35 G with r3_11|b3_11
                                                  · rcases e22 G with r2_6|b2_6
                                                    · exact Or.inl (fast9 53366948381985 0 1 11 3 2 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) (r3_2 G) r2_6 (r6_7 G) r7_9 (r9_8 G) (r8_0 G r0_8))
                                                    · rcases e3 G with r0_5|b0_5
                                                      · exact Or.inl (fast9 60906941187105 0 1 11 2 8 9 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_2 G r2_11) r2_8 (r8_9 G) r9_10 (r10_4 G r4_10) (r4_5 G) (r5_0 G r0_5))
                                                      · rcases e48 G with r6_8|b6_8
                                                        · rcases e21 G with r2_5|b2_5
                                                          · exact Or.inl (fast9 61061555684385 0 1 11 2 5 4 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_2 G r2_11) r2_5 (r5_4 G) r4_10 (r10_9 G r9_10) (r9_8 G) (r8_0 G r0_8))
                                                          · rcases e38 G with r4_8|b4_8
                                                            · rcases e16 G with r1_8|b1_8
                                                              · rcases e2 G with r0_4|b0_4
                                                                · exact Or.inl (fast9 148860681388065 0 1 8 6 7 9 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_6 G r6_8) (r6_7 G) r7_9 r9_10 (r10_11 G) (r11_4 G r4_11) (r4_0 G r0_4))
                                                                · rcases e5 G with r0_7|b0_7
                                                                  · exact Or.inl (fast9 113814754317345 0 1 8 2 3 11 10 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) (r2_3 G) r3_11 (r11_10 G) (r10_9 G r9_10) (r9_7 G r7_9) (r7_0 G r0_7))
                                                                  · rcases e43 G with r5_7|b5_7
                                                                    · exact Or.inl (fast9 167621304778785 0 1 8 4 5 7 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_4 G r4_8) (r4_5 G) r5_7 r7_9 r9_10 (r10_11 G) (r11_0 G r0_11))
                                                                    · rcases e32 G with r3_8|b3_8
                                                                      · rcases e10 G with r1_2|b1_2
                                                                        · exact Or.inl (fast9 167147249025825 0 1 2 3 8 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_8 (r8_5 G r5_8) (r5_4 G) r4_10 (r10_11 G) (r11_0 G r0_11))
                                                                        · rcases e45 G with r5_9|b5_9
                                                                          · exact Or.inl (fast9 158756894933025 0 1 8 4 5 9 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_4 G r4_8) (r4_5 G) r5_9 (r9_7 G r7_9) (r7_6 G) r6_11 (r11_0 G r0_11))
                                                                          · rcases e54 G with r7_10|b7_10
                                                                            · exact Or.inl (fast9 164941646856225 0 1 8 5 4 10 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_5 G r5_8) (r5_4 G) r4_10 (r10_7 G r7_10) (r7_6 G) r6_11 (r11_0 G r0_11))
                                                                            · exact Or.inr (fast10 11341270565665 0 1 2 3 9 5 4 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_9 (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_0 G b0_10))
                                                                      · rcases e17 G with r1_9|b1_9
                                                                        · exact Or.inl (fast9 158562760296225 0 1 9 7 6 8 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_7 G r7_9) (r7_6 G) r6_8 (r8_2 G r2_8) (r2_3 G) r3_11 (r11_0 G r0_11))
                                                                        · exact Or.inr (fast10 226181535265 0 1 9 8 3 2 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_5 (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
                                                              · exact Or.inr (fast10 289500846625 0 1 8 9 3 7 6 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_3 G b3_9) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) (b2_0 G b0_2))
                                                            · exact Or.inr (fast10 436093614625 0 1 5 4 8 9 3 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_9 G) (b9_3 G b3_9) b3_7 (b7_6 G) (b6_2 G b2_6) (b2_0 G b0_2))
                                                        · exact Or.inr (fast10 298343543425 0 2 3 9 8 6 7 1 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_1 G b1_7) b1_4 (b4_5 G) (b5_0 G b0_5))
                                                  · rcases e23 G with r2_7|b2_7
                                                    · exact Or.inl (fast9 78654328930560 2 7 6 11 5 4 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_7 (r7_6 G) r6_11 (r11_5 G r5_11) (r5_4 G) r4_10 (r10_9 G r9_10) (r9_8 G) (r8_2 G r2_8))
                                                    · exact Or.inr (fast10 169326489601825 0 1 4 5 6 7 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_11 (b11_10 G) (b10_0 G b0_10))
                                              · rcases e32 G with r3_8|b3_8
                                                · rcases e25 G with r2_9|b2_9
                                                  · exact Or.inl (fast9 53228939020065 0 1 11 6 7 9 2 3 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_6 G r6_11) (r6_7 G) r7_9 (r9_2 G r2_9) (r2_3 G) r3_8 (r8_0 G r0_8))
                                                  · exact Or.inr (fast10 11615290488865 0 1 4 5 6 7 3 2 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_9 b9_10 (b10_0 G b0_10))
                                                · exact Or.inr (fast10 11649650225185 0 1 4 5 6 7 3 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 (b6_7 G) (b7_3 G b3_7) b3_8 (b8_9 G) b9_10 (b10_0 G b0_10))
                                            · exact Or.inr (fast10 131942273423905 0 1 7 6 5 4 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
                                      · exact Or.inr (fast10 169326774923905 0 2 3 5 4 6 7 1 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 (b5_4 G) b4_6 (b6_7 G) (b7_1 G b1_7) b1_11 (b11_10 G) (b10_0 G b0_10))
                                  · exact Or.inr (fast10 73668730788385 0 1 10 11 7 6 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
                              · exact Or.inr (fast10 169326488614945 0 1 5 4 6 7 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_11 (b11_10 G) (b10_0 G b0_10))
                            · exact Or.inr (fast10 169841596260385 0 1 4 6 7 3 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 (b6_7 G) (b7_3 G b3_7) b3_9 (b9_8 G) b8_11 (b11_10 G) (b10_0 G b0_10))
                    · rcases e57 G with r8_11|b8_11
                      · rcases e58 G with r9_10|b9_10
                        · rcases e27 G with r2_11|b2_11
                          · rcases e30 G with r3_6|b3_6
                            · exact Or.inl (fast9 167148373090560 2 3 6 7 8 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_7 G) r7_8 (r8_5 G r5_8) (r5_4 G) r4_10 (r10_11 G) (r11_2 G r2_11))
                            · rcases e28 G with r3_4|b3_4
                              · exact Or.inl (fast9 163099101569280 2 3 4 10 9 8 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 r4_10 (r10_9 G r9_10) (r9_8 G) (r8_7 G r7_8) (r7_6 G) r6_11 (r11_2 G r2_11))
                              · rcases e16 G with r1_8|b1_8
                                · rcases e1 G with r0_3|b0_3
                                  · exact Or.inl (fast9 129755261540385 0 1 8 5 4 10 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_5 G r5_8) (r5_4 G) r4_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) (r3_0 G r0_3))
                                  · rcases e43 G with r5_7|b5_7
                                    · exact Or.inl (fast9 162742625697825 0 1 8 10 4 5 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_10 (r10_4 G r4_10) (r4_5 G) r5_7 (r7_6 G) r6_11 (r11_0 G r0_11))
                                    · rcases e32 G with r3_8|b3_8
                                      · rcases e21 G with r2_5|b2_5
                                        · exact Or.inl (fast9 167138659091745 0 1 8 3 2 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_3 G r3_8) (r3_2 G) r2_5 (r5_4 G) r4_10 (r10_11 G) (r11_0 G r0_11))
                                        · rcases e38 G with r4_8|b4_8
                                          · rcases e55 G with r7_11|b7_11
                                            · rcases e42 G with r5_6|b5_6
                                              · exact Or.inl (fast9 167139816701985 0 1 8 7 6 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_7 G r7_8) (r7_6 G) (r6_5 G r5_6) (r5_4 G) r4_10 (r10_11 G) (r11_0 G r0_11))
                                              · rcases e41 G with r4_11|b4_11
                                                · rcases e10 G with r1_2|b1_2
                                                  · exact Or.inl (fast9 167147249025825 0 1 2 3 8 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_8 (r8_5 G r5_8) (r5_4 G) r4_10 (r10_11 G) (r11_0 G r0_11))
                                                  · rcases e4 G with r0_6|b0_6
                                                    · exact Or.inl (fast9 129757559980065 0 1 8 5 4 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_5 G r5_8) (r5_4 G) r4_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
                                                    · rcases e48 G with r6_8|b6_8
                                                      · rcases e5 G with r0_7|b0_7
                                                        · exact Or.inl (fast9 129757811638305 0 1 8 5 4 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_5 G r5_8) (r5_4 G) r4_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_0 G r0_7))
                                                        · rcases e35 G with r3_11|b3_11
                                                          · rcases e22 G with r2_6|b2_6
                                                            · exact Or.inl (fast9 129757559988480 2 3 8 5 4 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_5 G r5_8) (r5_4 G) r4_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_2 G r2_6))
                                                            · rcases e23 G with r2_7|b2_7
                                                              · exact Or.inl (fast9 129757811646720 2 3 8 5 4 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_5 G r5_8) (r5_4 G) r4_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_2 G r2_7))
                                                              · rcases e3 G with r0_5|b0_5
                                                                · exact Or.inl (fast9 113262592545825 0 1 8 2 3 11 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) (r2_3 G) r3_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) (r5_0 G r0_5))
                                                                · rcases e26 G with r2_10|b2_10
                                                                  · exact Or.inl (fast9 164939637933345 0 1 8 3 2 10 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_3 G r3_8) (r3_2 G) r2_10 (r10_4 G r4_10) (r4_5 G) r5_11 (r11_0 G r0_11))
                                                                  · exact Or.inr (fast10 3712876106785 0 1 10 2 3 9 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_2 G b2_10) (b2_3 G) b3_9 (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                                                          · exact Or.inr (fast10 73670122296865 0 1 10 11 3 2 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_5 (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
                                                      · exact Or.inr (fast10 590463976225 0 1 2 3 4 5 7 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 (b4_5 G) b5_7 b7_9 (b9_8 G) (b8_6 G b6_8) (b6_0 G b0_6))
                                                · exact Or.inr (fast10 73669550643745 0 1 10 11 4 5 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
                                            · exact Or.inr (fast10 73668762245665 0 1 10 11 7 5 4 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_7 G b7_11) (b7_5 G b5_7) (b5_4 G) b4_6 (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
                                          · exact Or.inr (fast10 443800893985 0 1 3 6 7 9 8 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_6 (b6_7 G) b7_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_2 G b2_5) (b2_0 G b0_2))
                                      · exact Or.inr (fast10 517094021665 0 1 5 4 6 7 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                                · exact Or.inr (fast10 289214536225 0 1 8 9 7 6 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
                          · exact Or.inr (fast10 169738519148560 1 5 4 6 7 9 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_6 (b6_7 G) b7_9 (b9_3 G b3_9) (b3_2 G) b2_11 (b11_10 G) (b10_1 G b1_10))
                        · exact Or.inr (fast10 3574864517665 0 1 10 9 7 6 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_9 G b9_10) (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
                      · exact Or.inr (fast10 169841884667920 1 3 5 4 6 7 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 b3_5 (b5_4 G) b4_6 (b6_7 G) b7_9 (b9_8 G) b8_11 (b11_10 G) (b10_1 G b1_10))
                · exact Or.inr (fast10 580699658785 0 1 7 6 4 5 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
        · exact Or.inr (fast10 185818630468225 0 2 3 7 6 4 5 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_1 G b1_5) b1_10 (b10_11 G) (b11_0 G b0_11))
      · exact Or.inr (fast10 590108457505 0 1 5 4 6 7 3 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) (b7_3 G b3_7) b3_9 (b9_8 G) (b8_2 G b2_8) (b2_0 G b0_2))
    · rcases e43 G with r5_7|b5_7
      · rcases e24 G with r2_8|b2_8
        · rcases e2 G with r0_4|b0_4
          · rcases e14 G with r1_6|b1_6
            · exact Or.inl (fast9 123580227059745 0 1 6 7 8 9 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_8 (r8_9 G) r9_11 (r11_5 G r5_11) (r5_4 G) (r4_0 G r0_4))
            · rcases e58 G with r9_10|b9_10
              · rcases e11 G with r1_3|b1_3
                · exact Or.inl (fast9 123579102999585 0 1 3 2 8 9 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_8 (r8_9 G) r9_11 (r11_5 G r5_11) (r5_4 G) (r4_0 G r0_4))
                · rcases e30 G with r3_6|b3_6
                  · exact Or.inl (fast9 8286121632000 2 3 6 7 5 4 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_7 G) (r7_5 G r5_7) (r5_4 G) r4_10 (r10_9 G r9_10) (r9_8 G) (r8_2 G r2_8))
                  · rcases e54 G with r7_10|b7_10
                    · rcases e22 G with r2_6|b2_6
                      · exact Or.inl (fast9 75906688354305 0 4 5 11 10 7 6 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) r5_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_2 G r2_6) r2_8 (r8_0 G r0_8))
                      · rcases e57 G with r8_11|b8_11
                        · rcases e17 G with r1_9|b1_9
                          · exact Or.inl (fast9 132166082691105 0 1 9 8 7 5 11 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_7 G r7_8) (r7_5 G r5_7) r5_11 (r11_10 G) (r10_4 G r4_10) (r4_0 G r0_4))
                          · rcases e10 G with r1_2|b1_2
                            · exact Or.inl (fast9 129760903103265 0 1 2 8 7 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_8 (r8_7 G r7_8) r7_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) (r4_0 G r0_4))
                            · rcases e4 G with r0_6|b0_6
                              · exact Or.inl (fast9 78501419024385 0 4 5 11 8 9 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) r5_11 (r11_8 G r8_11) (r8_9 G) r9_10 (r10_7 G r7_10) (r7_6 G) (r6_0 G r0_6))
                              · rcases e15 G with r1_7|b1_7
                                · exact Or.inl (fast9 130331592425505 0 1 7 5 4 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) (r5_4 G) r4_10 (r10_11 G) (r11_9 G r9_11) (r9_8 G) (r8_0 G r0_8))
                                · rcases e38 G with r4_8|b4_8
                                  · rcases e49 G with r6_9|b6_9
                                    · exact Or.inl (fast9 148886202220545 0 4 5 7 6 9 10 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) r5_7 (r7_6 G) r6_9 r9_10 (r10_11 G) (r11_8 G r8_11) (r8_0 G r0_8))
                                    · rcases e44 G with r5_8|b5_8
                                      · rcases e1 G with r0_3|b0_3
                                        · exact Or.inl (fast9 129760903111425 0 3 2 8 7 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_8 (r8_7 G r7_8) r7_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) (r4_0 G r0_4))
                                        · rcases e16 G with r1_8|b1_8
                                          · exact Or.inl (fast9 94847650824225 0 1 8 9 11 10 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) r9_11 (r11_10 G) (r10_7 G r7_10) (r7_5 G r5_7) (r5_4 G) (r4_0 G r0_4))
                                          · rcases e5 G with r0_7|b0_7
                                            · rcases e21 G with r2_5|b2_5
                                              · exact Or.inl (fast9 132377606226945 0 4 5 2 8 9 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) (r5_2 G r2_5) r2_8 (r8_9 G) r9_11 (r11_10 G) (r10_7 G r7_10) (r7_0 G r0_7))
                                              · exact Or.inr (fast10 289500846625 0 1 8 9 3 7 6 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_3 G b3_9) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) (b2_0 G b0_2))
                                            · exact Or.inr (fast10 299195970145 0 2 3 9 8 1 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_9 (b9_8 G) (b8_1 G b1_8) b1_5 (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
                                      · exact Or.inr (fast10 580699658785 0 1 7 6 4 5 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                                  · exact Or.inr (fast10 436093614625 0 1 5 4 8 9 3 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_9 G) (b9_3 G b3_9) b3_7 (b7_6 G) (b6_2 G b2_6) (b2_0 G b0_2))
                        · exact Or.inr (fast10 106133024184865 0 1 5 4 6 11 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 b6_11 (b11_8 G b8_11) (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                    · exact Or.inr (fast10 113251932477985 0 1 5 4 6 11 10 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 b6_11 (b11_10 G) (b10_7 G b7_10) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
              · exact Or.inr (fast10 113799540808225 0 1 5 4 6 11 10 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 b6_11 (b11_10 G) (b10_9 G b9_10) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
          · exact Or.inr (fast10 113250865394305 0 2 3 7 6 11 10 1 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_7 (b7_6 G) b6_11 (b11_10 G) (b10_1 G b1_10) b1_5 (b5_4 G) (b4_0 G b0_4))
        · exact Or.inr (fast10 590108457505 0 1 5 4 6 7 3 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) (b7_3 G b3_7) b3_9 (b9_8 G) (b8_2 G b2_8) (b2_0 G b0_2))
      · exact Or.inr (fast10 73669518203425 0 1 10 11 6 4 5 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_6 G b6_11) (b6_4 G b4_6) (b4_5 G) b5_7 (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
  · exact Or.inr (fast10 73669549660705 0 1 10 11 5 4 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))

theorem b910_758 (b0_2 : G.blue 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (b1_5 : G.blue 1 5) (b3_7 : G.blue 3 7) (r9_11 : G.red 9 11) (r0_8 : G.red 0 8) (b4_10 : G.blue 4 10) (r6_11 : G.red 6 11) (r3_9 : G.red 3 9) (r5_11 : G.red 5 11) (r2_7 : G.red 2 7) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e11 G with r1_3|b1_3
  · exact Or.inl (fast9 123735155684385 0 1 3 2 7 6 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_7 (r7_6 G) r6_11 (r11_9 G r9_11) (r9_8 G) (r8_0 G r0_8))
  · rcases e7 G with r0_9|b0_9
    · exact Or.inl (fast9 74296038819585 0 8 10 11 6 7 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_8 r8_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_9 (r9_0 G r0_9))
    · rcases e57 G with r8_11|b8_11
      · rcases e52 G with r7_8|b7_8
        · rcases e24 G with r2_8|b2_8
          · rcases e12 G with r1_4|b1_4
            · exact Or.inl (fast9 88001569032225 0 1 4 5 11 6 7 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_11 (r11_6 G r6_11) (r6_7 G) (r7_2 G r2_7) r2_8 (r8_0 G r0_8))
            · rcases e28 G with r3_4|b3_4
              · exact Or.inl (fast9 70957747564800 2 7 6 11 5 4 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_7 (r7_6 G) r6_11 (r11_5 G r5_11) (r5_4 G) (r4_3 G r3_4) r3_9 (r9_8 G) (r8_2 G r2_8))
              · rcases e44 G with r5_8|b5_8
                · rcases e37 G with r4_7|b4_7
                  · exact Or.inl (fast9 111276436496640 2 3 9 8 10 11 5 4 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_8 G) r8_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) r4_7 (r7_2 G r2_7))
                  · rcases e48 G with r6_8|b6_8
                    · rcases e39 G with r4_9|b4_9
                      · exact Or.inl (fast9 123379786195200 2 3 9 4 5 8 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_4 G r4_9) (r4_5 G) r5_8 r8_11 (r11_6 G r6_11) (r6_7 G) (r7_2 G r2_7))
                      · rcases e19 G with r1_11|b1_11
                        · exact Or.inl (fast9 53366377969185 0 1 11 6 7 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_6 G r6_11) (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_9 (r9_8 G) (r8_0 G r0_8))
                        · rcases e50 G with r6_10|b6_10
                          · exact Or.inl (fast9 113475591348480 2 3 9 8 5 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_8 G) (r8_5 G r5_8) r5_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_2 G r2_7))
                          · rcases e58 G with r9_10|b9_10
                            · exact Or.inl (fast9 92597756371200 2 3 9 10 11 5 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 r9_10 (r10_11 G) (r11_5 G r5_11) r5_8 (r8_6 G r6_8) (r6_7 G) (r7_2 G r2_7))
                            · exact Or.inr (fast10 6942935521825 0 1 5 4 9 10 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 b9_10 (b10_6 G b6_10) (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
                    · exact Or.inr (fast10 727868387905 0 2 3 1 5 4 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) (b3_1 G b1_3) b1_5 (b5_4 G) b4_7 (b7_6 G) b6_8 (b8_9 G) (b9_0 G b0_9))
                · rcases e50 G with r6_10|b6_10
                  · rcases e14 G with r1_6|b1_6
                    · exact Or.inl (fast9 141258303497505 0 1 6 7 2 3 9 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_9 r9_11 (r11_8 G r8_11) (r8_0 G r0_8))
                    · exact Or.inr (fast10 727015961185 0 2 3 7 6 1 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_7 (b7_6 G) (b6_1 G b1_6) b1_4 (b4_5 G) b5_8 (b8_9 G) (b9_0 G b0_9))
                  · exact Or.inr (fast10 7324085727265 0 1 3 7 6 10 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_7 (b7_6 G) b6_10 (b10_4 G b4_10) (b4_5 G) b5_8 (b8_9 G) (b9_0 G b0_9))
          · exact Or.inr (fast10 727547410465 0 1 5 4 6 7 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_8 (b8_9 G) (b9_0 G b0_9))
        · exact Or.inr (fast10 728120046145 0 2 3 1 5 4 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) (b3_1 G b1_3) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_8 (b8_9 G) (b9_0 G b0_9))
      · exact Or.inr (fast10 149161077256225 0 1 3 7 6 4 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_7 (b7_6 G) (b6_4 G b4_6) b4_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))

theorem b910_759 (b0_2 : G.blue 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (b1_5 : G.blue 1 5) (b3_7 : G.blue 3 7) (r9_11 : G.red 9 11) (r0_8 : G.red 0 8) (b4_10 : G.blue 4 10) (r6_11 : G.red 6 11) (r3_9 : G.red 3 9) (r5_11 : G.red 5 11) (b2_7 : G.blue 2 7) (r1_9 : G.red 1 9) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e35 G with r3_11|b3_11
  · rcases e22 G with r2_6|b2_6
    · exact Or.inl (fast9 132186309149985 0 1 9 3 2 6 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) (r3_2 G) r2_6 r6_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
    · rcases e52 G with r7_8|b7_8
      · rcases e10 G with r1_2|b1_2
        · exact Or.inl (fast9 105937633297185 0 1 2 3 9 11 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_9 r9_11 (r11_6 G r6_11) (r6_7 G) r7_8 (r8_0 G r0_8))
        · rcases e20 G with r2_4|b2_4
          · exact Or.inl (fast9 123370092437760 2 3 9 8 7 6 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) r6_11 (r11_5 G r5_11) (r5_4 G) (r4_2 G r2_4))
          · rcases e2 G with r0_4|b0_4
            · exact Or.inl (fast9 123370092429345 0 1 9 8 7 6 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) r6_11 (r11_5 G r5_11) (r5_4 G) (r4_0 G r0_4))
            · rcases e49 G with r6_9|b6_9
              · rcases e12 G with r1_4|b1_4
                · exact Or.inl (fast9 88414171103265 0 1 4 5 11 9 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_11 (r11_9 G r9_11) (r9_6 G r6_9) (r6_7 G) r7_8 (r8_0 G r0_8))
                · rcases e45 G with r5_9|b5_9
                  · rcases e21 G with r2_5|b2_5
                    · exact Or.inl (fast9 132186214778145 0 1 9 3 2 5 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) (r3_2 G) r2_5 r5_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                    · rcases e9 G with r0_11|b0_11
                      · rcases e28 G with r3_4|b3_4
                        · exact Or.inl (fast9 132186215104545 0 1 9 3 4 5 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) r3_4 (r4_5 G) r5_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                        · rcases e37 G with r4_7|b4_7
                          · exact Or.inl (fast9 167363605757985 0 1 9 5 4 7 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_5 G r5_9) (r5_4 G) r4_7 r7_8 r8_10 (r10_11 G) (r11_0 G r0_11))
                          · rcases e50 G with r6_10|b6_10
                            · exact Or.inl (fast9 94805078065185 0 1 9 3 11 10 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) r3_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) r7_8 (r8_0 G r0_8))
                            · rcases e41 G with r4_11|b4_11
                              · exact Or.inl (fast9 105800198848545 0 1 9 5 4 11 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_5 G r5_9) (r5_4 G) r4_11 (r11_6 G r6_11) (r6_7 G) r7_8 (r8_0 G r0_8))
                              · exact Or.inr (fast10 167127499297825 0 1 5 2 3 7 6 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_2 G b2_5) (b2_3 G) b3_7 (b7_6 G) b6_10 (b10_11 G) (b11_4 G b4_11) (b4_0 G b0_4))
                      · exact Or.inr (fast10 185819196838945 0 1 5 2 3 7 6 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_2 G b2_5) (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) b4_10 (b10_11 G) (b11_0 G b0_11))
                  · rcases e24 G with r2_8|b2_8
                    · rcases e9 G with r0_11|b0_11
                      · exact Or.inl (fast9 158563615917345 0 1 9 3 2 8 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) (r3_2 G) r2_8 (r8_7 G r7_8) (r7_6 G) r6_11 (r11_0 G r0_11))
                      · rcases e50 G with r6_10|b6_10
                        · exact Or.inl (fast9 94805078065185 0 1 9 3 11 10 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) r3_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) r7_8 (r8_0 G r0_8))
                        · exact Or.inr (fast10 185819481793825 0 1 5 4 2 3 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_7 (b7_6 G) b6_10 (b10_11 G) (b11_0 G b0_11))
                    · exact Or.inr (fast10 298655053345 0 1 5 9 8 2 3 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_0 G b0_4))
              · rcases e38 G with r4_8|b4_8
                · rcases e57 G with r8_11|b8_11
                  · rcases e21 G with r2_5|b2_5
                    · exact Or.inl (fast9 132186214778145 0 1 9 3 2 5 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) (r3_2 G) r2_5 r5_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                    · rcases e34 G with r3_10|b3_10
                      · exact Or.inl (fast9 111295495421985 0 1 9 3 10 11 5 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) r3_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) r4_8 (r8_0 G r0_8))
                      · rcases e27 G with r2_11|b2_11
                        · exact Or.inl (fast9 105797937284385 0 1 9 3 2 11 5 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) (r3_2 G) r2_11 (r11_5 G r5_11) (r5_4 G) r4_8 (r8_0 G r0_8))
                        · exact Or.inr (fast10 167127465359905 0 1 5 4 6 7 3 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) (b7_3 G b3_7) b3_10 (b10_11 G) (b11_2 G b2_11) (b2_0 G b0_2))
                  · exact Or.inr (fast10 151076632920865 0 1 2 7 6 9 8 11 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_7 (b7_6 G) b6_9 (b9_8 G) b8_11 (b11_10 G) (b10_4 G b4_10) (b4_0 G b0_4))
                · exact Or.inr (fast10 436060068385 0 1 5 4 8 9 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
      · rcases e45 G with r5_9|b5_9
        · rcases e10 G with r1_2|b1_2
          · exact Or.inl (fast9 132323653731105 0 1 2 3 9 5 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_9 (r9_5 G r5_9) r5_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
          · rcases e39 G with r4_9|b4_9
            · rcases e21 G with r2_5|b2_5
              · exact Or.inl (fast9 132186214778145 0 1 9 3 2 5 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) (r3_2 G) r2_5 r5_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
              · rcases e7 G with r0_9|b0_9
                · rcases e20 G with r2_4|b2_4
                  · exact Or.inl (fast9 132186208757025 0 1 9 4 2 3 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_4 G r4_9) (r4_2 G r2_4) (r2_3 G) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                  · rcases e37 G with r4_7|b4_7
                    · exact Or.inl (fast9 132187651571745 0 1 9 4 7 6 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_4 G r4_9) r4_7 (r7_6 G) r6_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                    · rcases e15 G with r1_7|b1_7
                      · exact Or.inl (fast9 88550219907105 0 1 7 6 11 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_11 (r11_5 G r5_11) (r5_4 G) r4_9 (r9_8 G) (r8_0 G r0_8))
                      · rcases e1 G with r0_3|b0_3
                        · rcases e43 G with r5_7|b5_7
                          · exact Or.inl (fast9 140945380380705 0 1 9 4 5 7 6 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_4 G r4_9) (r4_5 G) r5_7 (r7_6 G) r6_11 (r11_3 G r3_11) (r3_0 G r0_3))
                          · rcases e32 G with r3_8|b3_8
                            · exact Or.inl (fast9 113490221371425 0 1 9 4 5 11 10 8 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_4 G r4_9) (r4_5 G) r5_11 (r11_10 G) (r10_8 G r8_10) (r8_3 G r3_8) (r3_0 G r0_3))
                            · rcases e58 G with r9_10|b9_10
                              · rcases e53 G with r7_9|b7_9
                                · rcases e12 G with r1_4|b1_4
                                  · exact Or.inl (fast9 132323651837985 0 1 4 5 9 3 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_9 (r9_3 G r3_9) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                                  · rcases e25 G with r2_9|b2_9
                                    · exact Or.inl (fast9 132254934573825 0 3 2 9 4 5 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_9 (r9_4 G r4_9) (r4_5 G) r5_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                                    · exact Or.inr (fast10 654532966945 0 1 5 4 6 7 3 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) (b7_3 G b3_7) b3_8 (b8_9 G) (b9_2 G b2_9) (b2_0 G b0_2))
                                · exact Or.inr (fast10 517094021665 0 1 5 4 6 7 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                              · exact Or.inr (fast10 5942090701345 0 1 5 4 10 9 8 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_9 G b9_10) (b9_8 G) (b8_7 G b7_8) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
                        · rcases e58 G with r9_10|b9_10
                          · rcases e57 G with r8_11|b8_11
                            · rcases e27 G with r2_11|b2_11
                              · rcases e43 G with r5_7|b5_7
                                · exact Or.inl (fast9 140984035049505 0 1 9 4 5 7 6 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_4 G r4_9) (r4_5 G) r5_7 (r7_6 G) r6_11 (r11_8 G r8_11) (r8_0 G r0_8))
                                · rcases e29 G with r3_5|b3_5
                                  · exact Or.inl (fast9 140982307022625 0 1 9 4 5 3 2 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_4 G r4_9) (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_11 (r11_8 G r8_11) (r8_0 G r0_8))
                                  · rcases e9 G with r0_11|b0_11
                                    · rcases e55 G with r7_11|b7_11
                                      · rcases e49 G with r6_9|b6_9
                                        · rcases e12 G with r1_4|b1_4
                                          · exact Or.inl (fast9 141119744861985 0 1 4 5 9 3 2 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_9 (r9_3 G r3_9) (r3_2 G) r2_11 (r11_8 G r8_11) (r8_0 G r0_8))
                                          · rcases e28 G with r3_4|b3_4
                                            · exact Or.inl (fast9 132186215104545 0 1 9 3 4 5 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) r3_4 (r4_5 G) r5_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                                            · rcases e25 G with r2_9|b2_9
                                              · rcases e11 G with r1_3|b1_3
                                                · exact Or.inl (fast9 141119748191265 0 1 3 2 9 4 5 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_9 (r9_4 G r4_9) (r4_5 G) r5_11 (r11_8 G r8_11) (r8_0 G r0_8))
                                                · rcases e19 G with r1_11|b1_11
                                                  · rcases e30 G with r3_6|b3_6
                                                    · exact Or.inl (fast9 140984281224225 0 1 9 2 3 6 7 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) (r2_3 G) r3_6 (r6_7 G) r7_11 (r11_8 G r8_11) (r8_0 G r0_8))
                                                    · rcases e14 G with r1_6|b1_6
                                                      · exact Or.inl (fast9 88550464845345 0 1 6 7 11 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_11 (r11_2 G r2_11) (r2_3 G) r3_9 (r9_8 G) (r8_0 G r0_8))
                                                      · rcases e38 G with r4_8|b4_8
                                                        · exact Or.inl (fast9 105797937288225 0 1 9 2 3 11 5 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) (r2_3 G) r3_11 (r11_5 G r5_11) (r5_4 G) r4_8 (r8_0 G r0_8))
                                                        · rcases e53 G with r7_9|b7_9
                                                          · rcases e41 G with r4_11|b4_11
                                                            · rcases e42 G with r5_6|b5_6
                                                              · exact Or.inl (fast9 140984286707745 0 1 9 4 5 6 7 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_4 G r4_9) (r4_5 G) r5_6 (r6_7 G) r7_11 (r11_8 G r8_11) (r8_0 G r0_8))
                                                              · rcases e44 G with r5_8|b5_8
                                                                · exact Or.inl (fast9 105797938271265 0 1 9 2 3 11 4 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) (r2_3 G) r3_11 (r11_4 G r4_11) (r4_5 G) r5_8 (r8_0 G r0_8))
                                                                · rcases e18 G with r1_10|b1_10
                                                                  · rcases e26 G with r2_10|b2_10
                                                                    · exact Or.inl (fast9 162040535012385 0 1 10 2 3 9 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_2 G r2_10) (r2_3 G) r3_9 (r9_4 G r4_9) (r4_5 G) r5_11 (r11_0 G r0_11))
                                                                    · exact Or.inr (fast10 8818698725665 0 1 6 7 8 5 4 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_8 (b8_5 G b5_8) (b5_4 G) b4_10 (b10_2 G b2_10) (b2_3 G) (b3_0 G b0_3))
                                                                  · exact Or.inr (fast10 3326323501345 0 1 10 4 5 8 7 6 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_4 G b4_10) (b4_5 G) b5_8 (b8_7 G b7_8) (b7_6 G) (b6_2 G b2_6) (b2_3 G) (b3_0 G b0_3))
                                                            · rcases e8 G with r0_10|b0_10
                                                              · rcases e50 G with r6_10|b6_10
                                                                · exact Or.inl (fast9 115656892634145 0 1 9 2 3 11 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) (r2_3 G) r3_11 (r11_7 G r7_11) (r7_6 G) r6_10 (r10_0 G r0_10))
                                                                · exact Or.inr (fast10 113252252361505 0 1 2 5 4 11 10 6 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_5 (b5_4 G) b4_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_3 G b3_7) (b3_0 G b0_3))
                                                              · exact Or.inr (fast10 169326524515105 0 1 2 3 5 7 6 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 b5_7 (b7_6 G) (b6_4 G b4_6) b4_11 (b11_10 G) (b10_0 G b0_10))
                                                          · exact Or.inr (fast10 509109183265 0 1 2 5 4 8 9 7 6 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_5 (b5_4 G) b4_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_3 G b3_6) (b3_0 G b0_3))
                                                  · exact Or.inr (fast10 57177161443105 0 1 11 10 4 5 2 6 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) (b5_2 G b2_5) b2_6 (b6_7 G) (b7_3 G b3_7) (b3_0 G b0_3))
                                              · exact Or.inr (fast10 298090799905 0 1 2 9 8 7 6 4 5 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_0 G b0_3))
                                        · exact Or.inr (fast10 444616452385 0 1 5 4 6 9 8 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 b6_9 (b9_8 G) (b8_7 G b7_8) (b7_2 G b2_7) (b2_3 G) (b3_0 G b0_3))
                                      · exact Or.inr (fast10 113251116950305 0 1 2 6 7 11 10 4 5 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_6 (b6_7 G) b7_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) (b5_3 G b3_5) (b3_0 G b0_3))
                                    · exact Or.inr (fast10 185819198931745 0 1 2 3 5 7 6 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 b5_7 (b7_6 G) (b6_4 G b4_6) b4_10 (b10_11 G) (b11_0 G b0_11))
                              · exact Or.inr (fast10 111053227992865 0 1 5 4 10 11 2 6 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_11 G) (b11_2 G b2_11) b2_6 (b6_7 G) (b7_3 G b3_7) (b3_0 G b0_3))
                            · exact Or.inr (fast10 111082890111265 0 1 5 4 10 11 8 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_11 G) (b11_8 G b8_11) (b8_7 G b7_8) (b7_2 G b2_7) (b2_3 G) (b3_0 G b0_3))
                          · exact Or.inr (fast10 5942090705185 0 1 5 4 10 9 8 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_9 G b9_10) (b9_8 G) (b8_7 G b7_8) (b7_2 G b2_7) (b2_3 G) (b3_0 G b0_3))
                · exact Or.inr (fast10 728084280865 0 1 5 4 6 2 3 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_2 G b2_6) (b2_3 G) b3_7 b7_8 (b8_9 G) (b9_0 G b0_9))
            · rcases e1 G with r0_3|b0_3
              · rcases e19 G with r1_11|b1_11
                · rcases e20 G with r2_4|b2_4
                  · exact Or.inl (fast9 53364976403745 0 1 11 3 2 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) (r3_2 G) r2_4 (r4_5 G) r5_9 (r9_8 G) (r8_0 G r0_8))
                  · rcases e37 G with r4_7|b4_7
                    · exact Or.inl (fast9 140945379397665 0 1 9 5 4 7 6 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_5 G r5_9) (r5_4 G) r4_7 (r7_6 G) r6_11 (r11_3 G r3_11) (r3_0 G r0_3))
                    · rcases e34 G with r3_10|b3_10
                      · rcases e12 G with r1_4|b1_4
                        · exact Or.inl (fast9 132323651837985 0 1 4 5 9 3 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_9 (r9_3 G r3_9) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                        · rcases e21 G with r2_5|b2_5
                          · exact Or.inl (fast9 132186214778145 0 1 9 3 2 5 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) (r3_2 G) r2_5 r5_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                          · rcases e30 G with r3_6|b3_6
                            · rcases e54 G with r7_10|b7_10
                              · exact Or.inl (fast9 94766175916065 0 1 9 5 11 10 7 6 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_5 G r5_9) r5_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_3 G r3_6) (r3_0 G r0_3))
                              · rcases e57 G with r8_11|b8_11
                                · rcases e43 G with r5_7|b5_7
                                  · exact Or.inl (fast9 132149000835105 0 1 9 5 7 6 11 10 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_5 G r5_9) r5_7 (r7_6 G) r6_11 (r11_10 G) (r10_3 G r3_10) (r3_0 G r0_3))
                                  · rcases e27 G with r2_11|b2_11
                                    · rcases e15 G with r1_7|b1_7
                                      · exact Or.inl (fast9 123734585267745 0 1 7 6 3 2 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_11 (r11_9 G r9_11) (r9_8 G) (r8_0 G r0_8))
                                      · rcases e5 G with r0_7|b0_7
                                        · exact Or.inl (fast9 88169643013665 0 1 9 5 11 2 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_5 G r5_9) r5_11 (r11_2 G r2_11) (r2_3 G) r3_6 (r6_7 G) (r7_0 G r0_7))
                                        · rcases e28 G with r3_4|b3_4
                                          · exact Or.inl (fast9 132186215104545 0 1 9 3 4 5 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) r3_4 (r4_5 G) r5_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                                          · rcases e9 G with r0_11|b0_11
                                            · rcases e4 G with r0_6|b0_6
                                              · exact Or.inl (fast9 146458535814945 0 1 9 8 10 3 2 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_3 G r3_10) (r3_2 G) r2_11 (r11_6 G r6_11) (r6_0 G r0_6))
                                              · exact Or.inr (fast10 517983327265 0 1 5 2 3 4 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_2 G b2_5) (b2_3 G) b3_4 b4_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
                                            · exact Or.inr (fast10 186261994554145 0 1 2 3 4 9 8 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 b4_9 (b9_8 G) (b8_7 G b7_8) b7_10 (b10_11 G) (b11_0 G b0_11))
                                    · exact Or.inr (fast10 167497017068065 0 1 5 4 9 8 7 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_8 G) (b8_7 G b7_8) b7_10 (b10_11 G) (b11_2 G b2_11) (b2_0 G b0_2))
                                · exact Or.inr (fast10 113548198124065 0 1 4 9 8 11 10 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_9 (b9_8 G) b8_11 (b11_10 G) (b10_7 G b7_10) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
                            · exact Or.inr (fast10 371383900705 0 1 5 4 9 8 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
                      · rcases e48 G with r6_8|b6_8
                        · rcases e4 G with r0_6|b0_6
                          · rcases e54 G with r7_10|b7_10
                            · exact Or.inl (fast9 94804826406945 0 1 9 3 11 10 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) r3_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) r6_8 (r8_0 G r0_8))
                            · exact Or.inr (fast10 9167342705185 0 1 5 4 9 8 7 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_8 G) (b8_7 G b7_8) b7_10 (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
                          · exact Or.inr (fast10 6015538316065 0 1 2 3 10 4 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_10 (b10_4 G b4_10) b4_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
                        · exact Or.inr (fast10 371635558945 0 1 5 4 9 8 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
                · exact Or.inr (fast10 57619134126625 0 1 11 10 4 9 8 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_4 G b4_10) b4_9 (b9_8 G) (b8_7 G b7_8) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
              · exact Or.inr (fast10 371383904545 0 1 5 4 9 8 7 6 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_2 G b2_6) (b2_3 G) (b3_0 G b0_3))
        · rcases e18 G with r1_10|b1_10
          · rcases e28 G with r3_4|b3_4
            · exact Or.inl (fast9 132186215104545 0 1 9 3 4 5 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) r3_4 (r4_5 G) r5_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
            · exact Or.inr (fast10 298084506145 0 1 5 9 8 7 6 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
          · exact Or.inr (fast10 3743069542945 0 1 10 4 5 9 8 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_4 G b4_10) (b4_5 G) b5_9 (b9_8 G) (b8_7 G b7_8) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
  · rcases e22 G with r2_6|b2_6
    · exact Or.inl (fast9 132186309149985 0 1 9 3 2 6 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) (r3_2 G) r2_6 r6_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
    · exact Or.inr (fast10 111052976323105 0 1 5 4 10 11 3 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_11 G) (b11_3 G b3_11) b3_7 (b7_6 G) (b6_2 G b2_6) (b2_0 G b0_2))

theorem b910_760 (b0_2 : G.blue 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (b1_5 : G.blue 1 5) (b3_7 : G.blue 3 7) (r9_11 : G.red 9 11) (r0_8 : G.red 0 8) (b4_10 : G.blue 4 10) (r6_11 : G.red 6 11) (r3_9 : G.red 3 9) (r5_11 : G.red 5 11) (b2_7 : G.blue 2 7) (b1_9 : G.blue 1 9) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e52 G with r7_8|b7_8
  · rcases e27 G with r2_11|b2_11
    · rcases e44 G with r5_8|b5_8
      · rcases e12 G with r1_4|b1_4
        · exact Or.inl (fast9 88549345162785 0 1 4 5 11 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_11 (r11_2 G r2_11) (r2_3 G) r3_9 (r9_8 G) (r8_0 G r0_8))
        · rcases e50 G with r6_10|b6_10
          · rcases e28 G with r3_4|b3_4
            · exact Or.inl (fast9 167148974711040 2 3 4 5 8 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 (r4_5 G) r5_8 (r8_7 G r7_8) (r7_6 G) r6_10 (r10_11 G) (r11_2 G r2_11))
            · rcases e20 G with r2_4|b2_4
              · exact Or.inl (fast9 123370092437760 2 3 9 8 7 6 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) r6_11 (r11_5 G r5_11) (r5_4 G) (r4_2 G r2_4))
              · rcases e11 G with r1_3|b1_3
                · exact Or.inl (fast9 94598919631905 0 1 3 2 11 10 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) r7_8 (r8_0 G r0_8))
                · rcases e49 G with r6_9|b6_9
                  · rcases e10 G with r1_2|b1_2
                    · exact Or.inl (fast9 132323748102945 0 1 2 3 9 6 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_9 (r9_6 G r6_9) r6_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                    · rcases e46 G with r5_10|b5_10
                      · exact Or.inl (fast9 167359112290560 2 3 9 6 7 8 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_6 G r6_9) (r6_7 G) r7_8 (r8_5 G r5_8) r5_10 (r10_11 G) (r11_2 G r2_11))
                      · rcases e57 G with r8_11|b8_11
                        · rcases e19 G with r1_11|b1_11
                          · exact Or.inl (fast9 53229794645025 0 1 11 2 3 9 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_2 G r2_11) (r2_3 G) r3_9 (r9_6 G r6_9) (r6_7 G) r7_8 (r8_0 G r0_8))
                          · exact Or.inr (fast10 57176875244065 0 1 11 10 5 4 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
                        · exact Or.inr (fast10 94783888886305 0 1 9 8 11 10 4 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_11 (b11_10 G) (b10_4 G b4_10) b4_6 (b6_7 G) (b7_2 G b2_7) (b2_0 G b0_2))
                  · rcases e57 G with r8_11|b8_11
                    · rcases e19 G with r1_11|b1_11
                      · rcases e37 G with r4_7|b4_7
                        · exact Or.inl (fast9 61613038436385 0 1 11 5 4 7 6 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_5 G r5_11) (r5_4 G) r4_7 (r7_6 G) r6_10 (r10_8 G r8_10) (r8_0 G r0_8))
                        · rcases e8 G with r0_10|b0_10
                          · rcases e32 G with r3_8|b3_8
                            · exact Or.inl (fast9 62699945874465 0 1 11 2 3 8 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_2 G r2_11) (r2_3 G) r3_8 (r8_7 G r7_8) (r7_6 G) r6_10 (r10_0 G r0_10))
                            · exact Or.inr (fast10 509359708705 0 1 5 4 3 8 9 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) b3_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_2 G b2_7) (b2_0 G b0_2))
                          · rcases e46 G with r5_10|b5_10
                            · exact Or.inl (fast9 166251045331200 2 3 9 8 7 6 10 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) r6_10 (r10_5 G r5_10) r5_11 (r11_2 G r2_11))
                            · exact Or.inr (fast10 11202693985825 0 1 9 6 7 2 3 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_6 G b6_9) (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_4 (b4_5 G) b5_10 (b10_0 G b0_10))
                      · rcases e46 G with r5_10|b5_10
                        · exact Or.inl (fast9 166251045331200 2 3 9 8 7 6 10 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) r6_10 (r10_5 G r5_10) r5_11 (r11_2 G r2_11))
                        · exact Or.inr (fast10 57176875244065 0 1 11 10 5 4 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
                    · exact Or.inr (fast10 92868333210145 0 1 4 10 11 8 9 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_2 G b2_7) (b2_0 G b0_2))
          · rcases e45 G with r5_9|b5_9
            · rcases e38 G with r4_8|b4_8
              · exact Or.inl (fast9 158563620430080 2 3 9 5 4 8 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_5 G r5_9) (r5_4 G) r4_8 (r8_7 G r7_8) (r7_6 G) r6_11 (r11_2 G r2_11))
              · exact Or.inr (fast10 6822673357345 0 1 9 8 4 10 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_4 G b4_8) b4_10 (b10_6 G b6_10) (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
            · exact Or.inr (fast10 6805497682465 0 1 9 5 4 10 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_5 G b5_9) (b5_4 G) b4_10 (b10_6 G b6_10) (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
      · exact Or.inr (fast10 225608899105 0 1 9 8 5 4 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
    · rcases e8 G with r0_10|b0_10
      · rcases e49 G with r6_9|b6_9
        · rcases e44 G with r5_8|b5_8
          · rcases e12 G with r1_4|b1_4
            · exact Or.inl (fast9 150656300285985 0 1 4 5 8 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_8 (r8_7 G r7_8) (r7_6 G) r6_11 (r11_10 G) (r10_0 G r0_10))
            · rcases e10 G with r1_2|b1_2
              · exact Or.inl (fast9 10275541500705 0 1 2 3 9 6 7 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_9 (r9_6 G r6_9) (r6_7 G) r7_8 r8_10 (r10_0 G r0_10))
              · rcases e20 G with r2_4|b2_4
                · exact Or.inl (fast9 151122722710785 0 8 5 4 2 3 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_8 (r8_5 G r5_8) (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_9 r9_11 (r11_10 G) (r10_0 G r0_10))
                · rcases e4 G with r0_6|b0_6
                  · rcases e37 G with r4_7|b4_7
                    · exact Or.inl (fast9 151140743512065 0 6 7 4 5 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_7 G) (r7_4 G r4_7) (r4_5 G) r5_8 (r8_9 G) r9_11 (r11_10 G) (r10_0 G r0_10))
                    · rcases e11 G with r1_3|b1_3
                      · exact Or.inl (fast9 150931173814305 0 1 3 9 8 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) r6_11 (r11_10 G) (r10_0 G r0_10))
                      · rcases e57 G with r8_11|b8_11
                        · rcases e46 G with r5_10|b5_10
                          · rcases e28 G with r3_4|b3_4
                            · exact Or.inl (fast9 10257229635585 0 6 7 8 9 3 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_7 G) r7_8 (r8_9 G) (r9_3 G r3_9) r3_4 (r4_5 G) r5_10 (r10_0 G r0_10))
                            · rcases e21 G with r2_5|b2_5
                              · exact Or.inl (fast9 10257229178625 0 6 7 8 9 3 2 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_7 G) r7_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_5 r5_10 (r10_0 G r0_10))
                              · rcases e48 G with r6_8|b6_8
                                · rcases e15 G with r1_7|b1_7
                                  · exact Or.inl (fast9 133475579461665 0 1 7 6 8 9 11 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_8 (r8_9 G) r9_11 (r11_5 G r5_11) r5_10 (r10_0 G r0_10))
                                  · rcases e38 G with r4_8|b4_8
                                    · rcases e22 G with r2_6|b2_6
                                      · exact Or.inl (fast9 10265014256385 0 6 2 3 9 8 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_2 G r2_6) (r2_3 G) r3_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) r5_10 (r10_0 G r0_10))
                                      · rcases e3 G with r0_5|b0_5
                                        · exact Or.inl (fast9 151132754345985 0 5 4 8 7 6 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) r4_8 (r8_7 G r7_8) (r7_6 G) r6_9 r9_11 (r11_10 G) (r10_0 G r0_10))
                                        · exact Or.inr (fast10 131942564050465 0 1 3 7 6 2 11 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_7 (b7_6 G) (b6_2 G b2_6) b2_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) (b5_0 G b0_5))
                                    · rcases e5 G with r0_7|b0_7
                                      · rcases e18 G with r1_10|b1_10
                                        · exact Or.inl (fast9 126880183222305 0 1 10 5 8 9 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_5 G r5_10) r5_8 (r8_9 G) r9_11 (r11_6 G r6_11) (r6_7 G) (r7_0 G r0_7))
                                        · exact Or.inr (fast10 169476809324560 1 9 8 4 6 7 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_9 (b9_8 G) (b8_4 G b4_8) b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_11 (b11_10 G) (b10_1 G b1_10))
                                      · exact Or.inr (fast10 129968395098145 0 1 9 8 4 10 11 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_4 G b4_8) b4_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_7 (b7_0 G b0_7))
                                · exact Or.inr (fast10 225042790945 0 1 9 8 6 7 3 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_3 G b3_7) b3_4 (b4_5 G) (b5_2 G b2_5) (b2_0 G b0_2))
                          · exact Or.inr (fast10 167126932797985 0 1 3 7 6 4 5 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_11 G) (b11_2 G b2_11) (b2_0 G b0_2))
                        · exact Or.inr (fast10 94783888886305 0 1 9 8 11 10 4 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_11 (b11_10 G) (b10_4 G b4_10) b4_6 (b6_7 G) (b7_2 G b2_7) (b2_0 G b0_2))
                  · exact Or.inr (fast10 111053261539105 0 1 5 4 10 11 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_7 (b7_6 G) (b6_0 G b0_6))
          · exact Or.inr (fast10 225608899105 0 1 9 8 5 4 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
        · exact Or.inr (fast10 93048472303120 1 5 4 10 11 2 3 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_7 (b7_6 G) b6_9 (b9_1 G b1_9))
      · exact Or.inr (fast10 169326488614945 0 1 5 4 6 7 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_11 (b11_10 G) (b10_0 G b0_10))
  · rcases e27 G with r2_11|b2_11
    · rcases e29 G with r3_5|b3_5
      · rcases e34 G with r3_10|b3_10
        · rcases e12 G with r1_4|b1_4
          · exact Or.inl (fast9 123733717243425 0 1 4 5 3 2 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_11 (r11_9 G r9_11) (r9_8 G) (r8_0 G r0_8))
          · rcases e49 G with r6_9|b6_9
            · rcases e37 G with r4_7|b4_7
              · exact Or.inl (fast9 115965276917760 3 5 4 7 6 11 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_5 (r5_4 G) r4_7 (r7_6 G) r6_11 (r11_9 G r9_11) (r9_8 G) r8_10 (r10_3 G r3_10))
              · rcases e2 G with r0_4|b0_4
                · exact Or.inl (fast9 106141647521025 0 4 5 3 2 11 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_11 (r11_6 G r6_11) r6_9 (r9_8 G) (r8_0 G r0_8))
                · rcases e30 G with r3_6|b3_6
                  · rcases e15 G with r1_7|b1_7
                    · exact Or.inl (fast9 123734585267745 0 1 7 6 3 2 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_11 (r11_9 G r9_11) (r9_8 G) (r8_0 G r0_8))
                    · rcases e10 G with r1_2|b1_2
                      · exact Or.inl (fast9 106141649486625 0 1 2 3 5 11 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 r5_11 (r11_6 G r6_11) r6_9 (r9_8 G) (r8_0 G r0_8))
                      · rcases e42 G with r5_6|b5_6
                        · rcases e5 G with r0_7|b0_7
                          · exact Or.inl (fast9 123734304249345 0 7 6 5 3 2 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_6 G) (r6_5 G r5_6) (r5_3 G r3_5) (r3_2 G) r2_11 (r11_9 G r9_11) (r9_8 G) (r8_0 G r0_8))
                          · rcases e14 G with r1_6|b1_6
                            · exact Or.inl (fast9 123733767378465 0 1 6 5 3 2 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_5 G r5_6) (r5_3 G r3_5) (r3_2 G) r2_11 (r11_9 G r9_11) (r9_8 G) (r8_0 G r0_8))
                            · rcases e35 G with r3_11|b3_11
                              · rcases e20 G with r2_4|b2_4
                                · exact Or.inl (fast9 130038784139520 2 3 6 9 8 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 r6_9 (r9_8 G) r8_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) (r4_2 G r2_4))
                                · rcases e19 G with r1_11|b1_11
                                  · exact Or.inl (fast9 53365092406305 0 1 11 2 3 5 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_2 G r2_11) (r2_3 G) r3_5 r5_6 r6_9 (r9_8 G) (r8_0 G r0_8))
                                  · rcases e3 G with r0_5|b0_5
                                    · rcases e26 G with r2_10|b2_10
                                      · exact Or.inl (fast9 111639204475905 0 5 3 2 10 11 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_3 G r3_5) (r3_2 G) r2_10 (r10_11 G) (r11_6 G r6_11) r6_9 (r9_8 G) (r8_0 G r0_8))
                                      · rcases e39 G with r4_9|b4_9
                                        · exact Or.inl (fast9 132254930261505 0 5 4 9 3 2 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) r4_9 (r9_3 G r3_9) (r3_2 G) r2_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                                        · exact Or.inr (fast10 57829319402785 0 1 11 10 2 3 7 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_7 b7_8 (b8_9 G) (b9_4 G b4_9) (b4_0 G b0_4))
                                    · exact Or.inr (fast10 131942564049505 0 2 3 7 6 1 11 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_7 (b7_6 G) (b6_1 G b1_6) b1_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) (b5_0 G b0_5))
                              · exact Or.inr (fast10 150857774167585 0 1 9 8 7 2 3 11 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_7 G b7_8) (b7_2 G b2_7) (b2_3 G) b3_11 (b11_10 G) (b10_4 G b4_10) (b4_0 G b0_4))
                        · rcases e35 G with r3_11|b3_11
                          · rcases e19 G with r1_11|b1_11
                            · rcases e26 G with r2_10|b2_10
                              · exact Or.inl (fast9 57763132630305 0 1 11 10 2 3 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_2 G r2_10) (r2_3 G) r3_6 r6_9 (r9_8 G) (r8_0 G r0_8))
                              · exact Or.inr (fast10 10120393656865 0 1 9 8 7 6 5 4 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_10 (b10_2 G b2_10) (b2_0 G b0_2))
                            · exact Or.inr (fast10 57176876227105 0 1 11 10 4 5 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
                          · exact Or.inr (fast10 150634506122785 0 1 5 6 7 2 3 11 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_11 (b11_10 G) (b10_4 G b4_10) (b4_0 G b0_4))
                  · exact Or.inr (fast10 508225532545 0 2 3 6 7 8 9 1 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_6 (b6_7 G) b7_8 (b8_9 G) (b9_1 G b1_9) b1_5 (b5_4 G) (b4_0 G b0_4))
            · exact Or.inr (fast10 444616448545 0 1 5 4 6 9 8 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 b6_9 (b9_8 G) (b8_7 G b7_8) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
        · exact Or.inr (fast10 9020874660385 0 1 9 8 7 6 4 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) b4_10 (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
      · exact Or.inr (fast10 224790026785 0 1 9 8 7 6 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
    · exact Or.inr (fast10 167350549023265 0 1 9 8 7 6 4 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) b4_10 (b10_11 G) (b11_2 G b2_11) (b2_0 G b0_2))

theorem b910_761 (b0_2 : G.blue 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (b1_5 : G.blue 1 5) (b3_7 : G.blue 3 7) (r9_11 : G.red 9 11) (r0_8 : G.red 0 8) (b4_10 : G.blue 4 10) (r6_11 : G.red 6 11) (b3_9 : G.blue 3 9) (r8_11 : G.red 8 11) (r7_8 : G.red 7 8) (r5_11 : G.red 5 11) (r2_8 : G.red 2 8) (b1_4 : G.blue 1 4) (r9_10 : G.red 9 10) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e28 G with r3_4|b3_4
  · rcases e11 G with r1_3|b1_3
    · exact Or.inl (fast9 105594041413665 0 1 3 4 5 11 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_4 (r4_5 G) r5_11 (r11_6 G r6_11) (r6_7 G) r7_8 (r8_0 G r0_8))
    · rcases e10 G with r1_2|b1_2
      · exact Or.inl (fast9 123733719466785 0 1 2 3 4 5 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_4 (r4_5 G) r5_11 (r11_9 G r9_11) (r9_8 G) (r8_0 G r0_8))
      · rcases e43 G with r5_7|b5_7
        · exact Or.inl (fast9 123735160070400 2 3 4 5 7 6 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 (r4_5 G) r5_7 (r7_6 G) r6_11 (r11_9 G r9_11) (r9_8 G) (r8_2 G r2_8))
        · rcases e49 G with r6_9|b6_9
          · exact Or.inl (fast9 88414171111680 2 3 4 5 11 9 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 (r4_5 G) r5_11 (r11_9 G r9_11) (r9_6 G r6_9) (r6_7 G) r7_8 (r8_2 G r2_8))
          · rcases e19 G with r1_11|b1_11
            · rcases e8 G with r0_10|b0_10
              · exact Or.inl (fast9 62706527069985 0 1 11 5 4 3 2 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_5 G r5_11) (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_8 r8_10 (r10_0 G r0_10))
              · exact Or.inr (fast10 11340702368545 0 1 2 3 9 6 7 5 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_9 (b9_6 G b6_9) (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_10 (b10_0 G b0_10))
            · exact Or.inr (fast10 186094045377040 1 2 3 9 6 7 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_9 (b9_6 G b6_9) (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_10 (b10_11 G) (b11_1 G b1_11))
  · rcases e11 G with r1_3|b1_3
    · rcases e2 G with r0_4|b0_4
      · exact Or.inl (fast9 123579102999585 0 1 3 2 8 9 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_8 (r8_9 G) r9_11 (r11_5 G r5_11) (r5_4 G) (r4_0 G r0_4))
      · rcases e20 G with r2_4|b2_4
        · exact Or.inl (fast9 123733719462945 0 1 3 2 4 5 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_4 (r4_5 G) r5_11 (r11_9 G r9_11) (r9_8 G) (r8_0 G r0_8))
        · rcases e5 G with r0_7|b0_7
          · exact Or.inl (fast9 123581644157985 0 1 3 2 8 9 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_8 (r8_9 G) r9_11 (r11_6 G r6_11) (r6_7 G) (r7_0 G r0_7))
          · rcases e27 G with r2_11|b2_11
            · rcases e49 G with r6_9|b6_9
              · exact Or.inl (fast9 88414166725665 0 1 3 2 11 9 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_11 (r11_9 G r9_11) (r9_6 G r6_9) (r6_7 G) r7_8 (r8_0 G r0_8))
              · rcases e54 G with r7_10|b7_10
                · exact Or.inl (fast9 96797657674785 0 1 3 2 11 6 7 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_11 (r11_6 G r6_11) (r6_7 G) r7_10 (r10_8 G r8_10) (r8_0 G r0_8))
                · exact Or.inr (fast10 6049045453345 0 1 5 4 10 7 6 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_7 G b7_10) (b7_6 G) b6_9 (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
            · rcases e49 G with r6_9|b6_9
              · rcases e8 G with r0_10|b0_10
                · exact Or.inl (fast9 10468563366945 0 1 3 2 8 7 6 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_8 (r8_7 G r7_8) (r7_6 G) r6_9 r9_10 (r10_0 G r0_10))
                · exact Or.inr (fast10 169326488614945 0 1 5 4 6 7 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_11 (b11_10 G) (b10_0 G b0_10))
              · exact Or.inr (fast10 92911568123425 0 1 4 10 11 2 3 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_9 (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
    · rcases e53 G with r7_9|b7_9
      · rcases e1 G with r0_3|b0_3
        · rcases e14 G with r1_6|b1_6
          · exact Or.inl (fast9 6971856033825 0 1 6 7 9 10 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_9 r9_10 (r10_8 G r8_10) (r8_2 G r2_8) (r2_3 G) (r3_0 G r0_3))
          · rcases e15 G with r1_7|b1_7
            · exact Or.inl (fast9 88404184307745 0 1 7 6 11 9 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_11 (r11_9 G r9_11) (r9_8 G) (r8_2 G r2_8) (r2_3 G) (r3_0 G r0_3))
            · rcases e27 G with r2_11|b2_11
              · rcases e44 G with r5_8|b5_8
                · rcases e2 G with r0_4|b0_4
                  · exact Or.inl (fast9 123163934008065 0 3 2 8 7 6 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_8 (r8_7 G r7_8) (r7_6 G) r6_11 (r11_5 G r5_11) (r5_4 G) (r4_0 G r0_4))
                  · rcases e48 G with r6_8|b6_8
                    · exact Or.inl (fast9 76319287157505 0 3 2 11 10 9 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_11 (r11_10 G) (r10_9 G r9_10) (r9_7 G r7_9) (r7_6 G) r6_8 (r8_0 G r0_8))
                    · exact Or.inr (fast10 298342560385 0 2 3 9 8 6 7 1 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_1 G b1_7) b1_5 (b5_4 G) (b4_0 G b0_4))
                · exact Or.inr (fast10 580699658785 0 1 7 6 4 5 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
              · rcases e8 G with r0_10|b0_10
                · exact Or.inl (fast9 150995598320385 0 3 2 8 9 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) r6_11 (r11_10 G) (r10_0 G r0_10))
                · exact Or.inr (fast10 169326488614945 0 1 5 4 6 7 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_11 (b11_10 G) (b10_0 G b0_10))
        · rcases e10 G with r1_2|b1_2
          · rcases e30 G with r3_6|b3_6
            · exact Or.inl (fast9 9317478581025 0 1 2 3 6 7 9 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_6 (r6_7 G) r7_9 r9_10 (r10_8 G r8_10) (r8_0 G r0_8))
            · rcases e29 G with r3_5|b3_5
              · exact Or.inl (fast9 105594041156385 0 1 2 3 5 11 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 r5_11 (r11_6 G r6_11) (r6_7 G) r7_8 (r8_0 G r0_8))
              · rcases e2 G with r0_4|b0_4
                · exact Or.inl (fast9 123163933999905 0 1 2 8 7 6 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_8 (r8_7 G r7_8) (r7_6 G) r6_11 (r11_5 G r5_11) (r5_4 G) (r4_0 G r0_4))
                · rcases e54 G with r7_10|b7_10
                  · rcases e20 G with r2_4|b2_4
                    · exact Or.inl (fast9 105594041402145 0 1 2 4 5 11 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_4 (r4_5 G) r5_11 (r11_6 G r6_11) (r6_7 G) r7_8 (r8_0 G r0_8))
                    · rcases e27 G with r2_11|b2_11
                      · exact Or.inl (fast9 78655430591265 0 1 2 11 6 7 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_11 (r11_6 G r6_11) (r6_7 G) r7_10 (r10_9 G r9_10) (r9_8 G) (r8_0 G r0_8))
                      · rcases e5 G with r0_7|b0_7
                        · exact Or.inl (fast9 130105699468065 0 1 2 8 9 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_8 (r8_9 G) r9_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_0 G r0_7))
                        · exact Or.inr (fast10 113252536698145 0 1 5 3 2 11 10 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_3 G b3_5) (b3_2 G) b2_11 (b11_10 G) (b10_4 G b4_10) b4_6 (b6_7 G) (b7_0 G b0_7))
                  · rcases e35 G with r3_11|b3_11
                    · exact Or.inl (fast9 88551320470305 0 1 2 3 11 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_11 (r11_6 G r6_11) (r6_7 G) r7_9 (r9_8 G) (r8_0 G r0_8))
                    · exact Or.inr (fast10 148435767695905 0 1 5 4 6 7 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
          · rcases e44 G with r5_8|b5_8
            · rcases e2 G with r0_4|b0_4
              · rcases e14 G with r1_6|b1_6
                · exact Or.inl (fast9 123580227059745 0 1 6 7 8 9 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_8 (r8_9 G) r9_11 (r11_5 G r5_11) (r5_4 G) (r4_0 G r0_4))
                · rcases e15 G with r1_7|b1_7
                  · exact Or.inl (fast9 88404193247265 0 1 7 6 11 9 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_11 (r11_9 G r9_11) (r9_8 G) (r8_5 G r5_8) (r5_4 G) (r4_0 G r0_4))
                  · rcases e48 G with r6_8|b6_8
                    · exact Or.inl (fast9 76319290425345 0 4 5 11 10 9 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) r5_11 (r11_10 G) (r10_9 G r9_10) (r9_7 G r7_9) (r7_6 G) r6_8 (r8_0 G r0_8))
                    · rcases e45 G with r5_9|b5_9
                      · exact Or.inl (fast9 132256374063105 0 4 5 9 7 6 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) r5_9 (r9_7 G r7_9) (r7_6 G) r6_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                      · exact Or.inr (fast10 371636541985 0 1 4 5 9 8 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
              · rcases e30 G with r3_6|b3_6
                · exact Or.inl (fast9 130125756637440 2 3 6 7 9 10 11 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_7 G) r7_9 r9_10 (r10_11 G) (r11_5 G r5_11) r5_8 (r8_2 G r2_8))
                · rcases e46 G with r5_10|b5_10
                  · rcases e14 G with r1_6|b1_6
                    · exact Or.inl (fast9 130125756629025 0 1 6 7 9 10 11 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_9 r9_10 (r10_11 G) (r11_5 G r5_11) r5_8 (r8_0 G r0_8))
                    · rcases e38 G with r4_8|b4_8
                      · rcases e15 G with r1_7|b1_7
                        · exact Or.inl (fast9 96246800842785 0 1 7 6 11 5 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_11 (r11_5 G r5_11) r5_10 (r10_9 G r9_10) (r9_8 G) (r8_0 G r0_8))
                        · rcases e35 G with r3_11|b3_11
                          · rcases e22 G with r2_6|b2_6
                            · exact Or.inl (fast9 53285667283200 2 3 11 5 4 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_5 G r5_11) (r5_4 G) r4_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_2 G r2_6))
                            · rcases e45 G with r5_9|b5_9
                              · exact Or.inl (fast9 53228946858240 2 3 11 6 7 9 5 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_6 G r6_11) (r6_7 G) r7_9 (r9_5 G r5_9) (r5_4 G) r4_8 (r8_2 G r2_8))
                              · rcases e48 G with r6_8|b6_8
                                · rcases e54 G with r7_10|b7_10
                                  · exact Or.inl (fast9 59413699764480 2 3 11 6 7 10 5 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_6 G r6_11) (r6_7 G) r7_10 (r10_5 G r5_10) (r5_4 G) r4_8 (r8_2 G r2_8))
                                  · exact Or.inr (fast10 6048445798945 0 1 6 7 10 4 5 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_10 (b10_4 G b4_10) (b4_5 G) b5_9 (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                                · exact Or.inr (fast10 581273535265 0 1 2 3 7 6 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 (b7_6 G) b6_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))
                          · rcases e42 G with r5_6|b5_6
                            · rcases e9 G with r0_11|b0_11
                              · exact Or.inl (fast9 167617092583425 0 8 4 5 6 7 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_8 (r8_4 G r4_8) (r4_5 G) r5_6 (r6_7 G) r7_9 r9_10 (r10_11 G) (r11_0 G r0_11))
                              · exact Or.inr (fast10 185818882257505 0 2 3 6 7 1 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_6 (b6_7 G) (b7_1 G b1_7) b1_5 (b5_4 G) b4_10 (b10_11 G) (b11_0 G b0_11))
                            · exact Or.inr (fast10 148434947840545 0 1 7 6 5 4 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                      · rcases e19 G with r1_11|b1_11
                        · rcases e43 G with r5_7|b5_7
                          · exact Or.inl (fast9 61062965624865 0 1 11 6 7 5 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_6 G r6_11) (r6_7 G) (r7_5 G r5_7) r5_10 (r10_9 G r9_10) (r9_8 G) (r8_0 G r0_8))
                          · exact Or.inr (fast10 580981791265 0 1 5 7 6 4 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_7 (b7_6 G) (b6_4 G b4_6) b4_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                        · rcases e54 G with r7_10|b7_10
                          · rcases e42 G with r5_6|b5_6
                            · rcases e25 G with r2_9|b2_9
                              · rcases e29 G with r3_5|b3_5
                                · exact Or.inl (fast9 149079727284480 2 3 5 6 7 8 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 r5_6 (r6_7 G) r7_8 r8_10 (r10_11 G) (r11_9 G r9_11) (r9_2 G r2_9))
                                · rcases e20 G with r2_4|b2_4
                                  · exact Or.inl (fast9 149079727407360 2 4 5 6 7 8 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_4 (r4_5 G) r5_6 (r6_7 G) r7_8 r8_10 (r10_11 G) (r11_9 G r9_11) (r9_2 G r2_9))
                                  · rcases e34 G with r3_10|b3_10
                                    · exact Or.inl (fast9 91914284048640 2 3 10 5 11 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_5 G r5_10) r5_11 (r11_6 G r6_11) (r6_7 G) r7_8 (r8_9 G) (r9_2 G r2_9))
                                    · rcases e55 G with r7_11|b7_11
                                      · rcases e35 G with r3_11|b3_11
                                        · exact Or.inl (fast9 61127673258240 2 3 11 5 6 7 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_5 G r5_11) r5_6 (r6_7 G) r7_10 (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9))
                                        · rcases e17 G with r1_9|b1_9
                                          · exact Or.inl (fast9 148680046805025 0 1 9 7 6 5 10 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_7 G r7_9) (r7_6 G) (r6_5 G r5_6) r5_10 (r10_11 G) (r11_8 G r8_11) (r8_0 G r0_8))
                                          · rcases e43 G with r5_7|b5_7
                                            · rcases e15 G with r1_7|b1_7
                                              · exact Or.inl (fast9 113839001567265 0 1 7 5 6 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) r5_6 r6_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_0 G r0_8))
                                              · rcases e48 G with r6_8|b6_8
                                                · rcases e32 G with r3_8|b3_8
                                                  · exact Or.inl (fast9 149067128643840 2 3 8 5 6 7 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_5 G r5_8) r5_6 (r6_7 G) r7_10 (r10_11 G) (r11_9 G r9_11) (r9_2 G r2_9))
                                                  · rcases e49 G with r6_9|b6_9
                                                    · rcases e3 G with r0_5|b0_5
                                                      · rcases e18 G with r1_10|b1_10
                                                        · exact Or.inl (fast9 127033946406945 0 1 10 5 6 7 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_5 G r5_10) r5_6 (r6_7 G) r7_11 (r11_9 G r9_11) (r9_8 G) (r8_0 G r0_8))
                                                        · rcases e16 G with r1_8|b1_8
                                                          · exact Or.inl (fast9 148860690235425 0 1 8 6 7 9 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_6 G r6_8) (r6_7 G) r7_9 r9_10 (r10_11 G) (r11_5 G r5_11) (r5_0 G r0_5))
                                                          · rcases e45 G with r5_9|b5_9
                                                            · rcases e37 G with r4_7|b4_7
                                                              · exact Or.inl (fast9 148886201237505 0 5 4 7 6 9 10 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) r4_7 (r7_6 G) r6_9 r9_10 (r10_11 G) (r11_8 G r8_11) (r8_0 G r0_8))
                                                              · rcases e50 G with r6_10|b6_10
                                                                · rcases e27 G with r2_11|b2_11
                                                                  · exact Or.inl (fast9 111640211097345 0 5 6 7 10 11 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 r5_6 (r6_7 G) r7_10 (r10_11 G) (r11_2 G r2_11) r2_9 (r9_8 G) (r8_0 G r0_8))
                                                                  · exact Or.inr (fast10 167127465359905 0 1 5 4 6 7 3 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) (b7_3 G b3_7) b3_10 (b10_11 G) (b11_2 G b2_11) (b2_0 G b0_2))
                                                                · exact Or.inr (fast10 148435516037665 0 1 5 4 7 6 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_7 (b7_6 G) b6_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                                                            · exact Or.inr (fast10 298621245985 0 1 5 9 8 4 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_9 (b9_8 G) (b8_4 G b4_8) b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
                                                      · exact Or.inr (fast10 516816450145 0 2 3 6 7 1 9 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_6 (b6_7 G) (b7_1 G b1_7) b1_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_0 G b0_5))
                                                    · exact Or.inr (fast10 436060068385 0 1 5 4 8 9 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
                                                · exact Or.inr (fast10 148456417434145 0 1 7 6 8 4 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_8 (b8_4 G b4_8) b4_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                                            · exact Or.inr (fast10 580981791265 0 1 5 7 6 4 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_7 (b7_6 G) (b6_4 G b4_6) b4_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                                      · exact Or.inr (fast10 131943093279265 0 1 5 4 6 7 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
                              · exact Or.inr (fast10 186260686128400 1 6 7 3 2 9 8 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_9 (b9_8 G) (b8_4 G b4_8) b4_10 (b10_11 G) (b11_1 G b1_11))
                            · exact Or.inr (fast10 57176876227105 0 1 11 10 4 5 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
                          · exact Or.inr (fast10 6078503229985 0 1 6 7 10 4 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_10 (b10_4 G b4_10) b4_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                  · rcases e55 G with r7_11|b7_11
                    · rcases e27 G with r2_11|b2_11
                      · rcases e19 G with r1_11|b1_11
                        · rcases e37 G with r4_7|b4_7
                          · exact Or.inl (fast9 57558476193825 0 1 11 10 9 7 4 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_9 G r9_10) (r9_7 G r7_9) (r7_4 G r4_7) (r4_5 G) r5_8 (r8_0 G r0_8))
                          · rcases e35 G with r3_11|b3_11
                            · rcases e20 G with r2_4|b2_4
                              · exact Or.inl (fast9 53220358037760 2 3 11 6 7 9 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_6 G r6_11) (r6_7 G) r7_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) (r4_2 G r2_4))
                              · rcases e41 G with r4_11|b4_11
                                · rcases e14 G with r1_6|b1_6
                                  · exact Or.inl (fast9 130125748242465 0 1 6 7 9 10 11 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_9 r9_10 (r10_11 G) (r11_2 G r2_11) r2_8 (r8_0 G r0_8))
                                  · rcases e9 G with r0_11|b0_11
                                    · rcases e48 G with r6_8|b6_8
                                      · rcases e29 G with r3_5|b3_5
                                        · exact Or.inl (fast9 88551323869440 2 3 5 4 11 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_11 (r11_6 G r6_11) (r6_7 G) r7_9 (r9_8 G) (r8_2 G r2_8))
                                        · rcases e39 G with r4_9|b4_9
                                          · exact Or.inl (fast9 53229547487265 0 1 11 5 4 9 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_5 G r5_11) (r5_4 G) r4_9 (r9_7 G r7_9) (r7_6 G) r6_8 (r8_0 G r0_8))
                                          · rcases e16 G with r1_8|b1_8
                                            · rcases e4 G with r0_6|b0_6
                                              · exact Or.inl (fast9 106049336005665 0 1 8 2 3 11 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) (r2_3 G) r3_11 (r11_9 G r9_11) (r9_7 G r7_9) (r7_6 G) (r6_0 G r0_6))
                                              · rcases e22 G with r2_6|b2_6
                                                · exact Or.inl (fast9 167621383160865 0 1 8 2 6 7 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) r2_6 (r6_7 G) r7_9 r9_10 (r10_11 G) (r11_0 G r0_11))
                                                · rcases e38 G with r4_8|b4_8
                                                  · rcases e42 G with r5_6|b5_6
                                                    · exact Or.inl (fast9 158894300332065 0 1 8 4 5 6 7 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_4 G r4_8) (r4_5 G) r5_6 (r6_7 G) r7_9 r9_11 (r11_0 G r0_11))
                                                    · rcases e3 G with r0_5|b0_5
                                                      · exact Or.inl (fast9 148860690235425 0 1 8 6 7 9 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_6 G r6_8) (r6_7 G) r7_9 r9_10 (r10_11 G) (r11_5 G r5_11) (r5_0 G r0_5))
                                                      · rcases e32 G with r3_8|b3_8
                                                        · rcases e21 G with r2_5|b2_5
                                                          · exact Or.inl (fast9 148860690243840 2 3 8 6 7 9 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_6 G r6_8) (r6_7 G) r7_9 r9_10 (r10_11 G) (r11_5 G r5_11) (r5_2 G r2_5))
                                                          · rcases e54 G with r7_10|b7_10
                                                            · rcases e8 G with r0_10|b0_10
                                                              · exact Or.inl (fast9 115463870764065 0 1 8 2 3 11 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) (r2_3 G) r3_11 (r11_6 G r6_11) (r6_7 G) r7_10 (r10_0 G r0_10))
                                                              · rcases e17 G with r1_9|b1_9
                                                                · exact Or.inl (fast9 158562760296225 0 1 9 7 6 8 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_7 G r7_9) (r7_6 G) r6_8 (r8_2 G r2_8) (r2_3 G) r3_11 (r11_0 G r0_11))
                                                                · exact Or.inr (fast10 11203264398625 0 1 9 3 2 6 7 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_3 G b3_9) (b3_2 G) b2_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_10 (b10_0 G b0_10))
                                                            · exact Or.inr (fast10 9142281847585 0 1 2 3 9 4 5 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_9 (b9_4 G b4_9) (b4_5 G) b5_10 (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
                                                        · exact Or.inr (fast10 436101137185 0 1 2 3 8 9 4 7 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 (b8_9 G) (b9_4 G b4_9) b4_7 (b7_6 G) (b6_5 G b5_6) (b5_0 G b0_5))
                                                  · exact Or.inr (fast10 436093614625 0 1 5 4 8 9 3 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_9 G) (b9_3 G b3_9) b3_7 (b7_6 G) (b6_2 G b2_6) (b2_0 G b0_2))
                                            · rcases e50 G with r6_10|b6_10
                                              · rcases e43 G with r5_7|b5_7
                                                · exact Or.inl (fast9 61613039419425 0 1 11 4 5 7 6 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_4 G r4_11) (r4_5 G) r5_7 (r7_6 G) r6_10 (r10_8 G r8_10) (r8_0 G r0_8))
                                                · exact Or.inr (fast10 289751521825 0 1 8 9 3 6 7 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_3 G b3_9) b3_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) (b4_2 G b2_4) (b2_0 G b0_2))
                                              · exact Or.inr (fast10 9085593997345 0 1 8 9 3 7 6 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_3 G b3_9) b3_7 (b7_6 G) b6_10 (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
                                      · exact Or.inr (fast10 581266872865 0 1 5 4 7 6 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_7 (b7_6 G) b6_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                                    · exact Or.inr (fast10 185819168457505 0 1 2 3 6 7 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_10 (b10_11 G) (b11_0 G b0_11))
                                · exact Or.inr (fast10 92361245235745 0 1 5 10 11 4 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_10 (b10_11 G) (b11_4 G b4_11) b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
                            · rcases e22 G with r2_6|b2_6
                              · exact Or.inl (fast9 57558584789025 0 1 11 10 9 7 6 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_9 G r9_10) (r9_7 G r7_9) (r7_6 G) (r6_2 G r2_6) r2_8 (r8_0 G r0_8))
                              · exact Or.inr (fast10 131942814737185 0 1 2 6 7 3 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_6 (b6_7 G) (b7_3 G b3_7) b3_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
                        · exact Or.inr (fast10 57176875244065 0 1 11 10 5 4 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
                      · exact Or.inr (fast10 75868859245345 0 1 2 11 10 5 4 6 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_6 (b6_7 G) (b7_3 G b3_7) (b3_0 G b0_3))
                    · exact Or.inr (fast10 131943099941665 0 1 2 3 6 7 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_6 (b6_7 G) b7_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
            · rcases e17 G with r1_9|b1_9
              · rcases e23 G with r2_7|b2_7
                · exact Or.inl (fast9 92605769582625 0 1 9 10 11 6 7 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 r9_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_2 G r2_7) r2_8 (r8_0 G r0_8))
                · exact Or.inr (fast10 654000431905 0 1 2 7 6 4 5 8 9 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_8 (b8_9 G) (b9_3 G b3_9) (b3_0 G b0_3))
              · exact Or.inr (fast10 225608899105 0 1 9 8 5 4 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
      · rcases e50 G with r6_10|b6_10
        · rcases e19 G with r1_11|b1_11
          · rcases e1 G with r0_3|b0_3
            · exact Or.inl (fast9 58716565051425 0 1 11 6 10 9 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_6 G r6_11) r6_10 (r10_9 G r9_10) (r9_8 G) (r8_2 G r2_8) (r2_3 G) (r3_0 G r0_3))
            · rcases e44 G with r5_8|b5_8
              · rcases e2 G with r0_4|b0_4
                · exact Or.inl (fast9 58716573990945 0 1 11 6 10 9 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_6 G r6_11) r6_10 (r10_9 G r9_10) (r9_8 G) (r8_5 G r5_8) (r5_4 G) (r4_0 G r0_4))
                · rcases e37 G with r4_7|b4_7
                  · exact Or.inl (fast9 61613038436385 0 1 11 5 4 7 6 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_5 G r5_11) (r5_4 G) r4_7 (r7_6 G) r6_10 (r10_8 G r8_10) (r8_0 G r0_8))
                  · rcases e42 G with r5_6|b5_6
                    · rcases e39 G with r4_9|b4_9
                      · exact Or.inl (fast9 53092362289185 0 1 11 9 4 5 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_9 G r9_11) (r9_4 G r4_9) (r4_5 G) r5_6 (r6_7 G) r7_8 (r8_0 G r0_8))
                      · rcases e32 G with r3_8|b3_8
                        · rcases e20 G with r2_4|b2_4
                          · exact Or.inl (fast9 52815285618465 0 1 11 6 5 4 2 3 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_6 G r6_11) (r6_5 G r5_6) (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_8 (r8_0 G r0_8))
                          · rcases e27 G with r2_11|b2_11
                            · rcases e5 G with r0_7|b0_7
                              · exact Or.inl (fast9 52804885435425 0 1 11 2 3 8 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_2 G r2_11) (r2_3 G) r3_8 (r8_5 G r5_8) r5_6 (r6_7 G) (r7_0 G r0_7))
                              · rcases e15 G with r1_7|b1_7
                                · exact Or.inl (fast9 105592648664865 0 1 7 6 5 11 2 3 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_5 G r5_6) r5_11 (r11_2 G r2_11) (r2_3 G) r3_8 (r8_0 G r0_8))
                                · rcases e48 G with r6_8|b6_8
                                  · rcases e55 G with r7_11|b7_11
                                    · rcases e29 G with r3_5|b3_5
                                      · exact Or.inl (fast9 52817484076065 0 1 11 2 3 5 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_2 G r2_11) (r2_3 G) r3_5 r5_6 (r6_7 G) r7_8 (r8_0 G r0_8))
                                      · rcases e10 G with r1_2|b1_2
                                        · exact Or.inl (fast9 78655178933025 0 1 2 11 7 6 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_11 (r11_7 G r7_11) (r7_6 G) r6_10 (r10_9 G r9_10) (r9_8 G) (r8_0 G r0_8))
                                        · rcases e38 G with r4_8|b4_8
                                          · rcases e34 G with r3_10|b3_10
                                            · exact Or.inl (fast9 59414547551265 0 1 11 2 3 10 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_2 G r2_11) (r2_3 G) r3_10 (r10_6 G r6_10) (r6_7 G) r7_8 (r8_0 G r0_8))
                                            · rcases e3 G with r0_5|b0_5
                                              · exact Or.inl (fast9 52804350661665 0 1 11 2 3 8 7 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_2 G r2_11) (r2_3 G) r3_8 (r8_7 G r7_8) (r7_6 G) (r6_5 G r5_6) (r5_0 G r0_5))
                                              · rcases e41 G with r4_11|b4_11
                                                · exact Or.inl (fast9 61061656215585 0 1 11 4 5 6 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_4 G r4_11) (r4_5 G) r5_6 r6_10 (r10_9 G r9_10) (r9_8 G) (r8_0 G r0_8))
                                                · rcases e26 G with r2_10|b2_10
                                                  · exact Or.inl (fast9 59413440268065 0 1 11 7 6 10 2 3 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_7 G r7_11) (r7_6 G) r6_10 (r10_2 G r2_10) (r2_3 G) r3_8 (r8_0 G r0_8))
                                                  · exact Or.inr (fast10 129745211114785 0 1 5 3 2 10 11 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_3 G b3_5) (b3_2 G) b2_10 (b10_11 G) (b11_4 G b4_11) b4_6 (b6_7 G) (b7_0 G b0_7))
                                          · rcases e4 G with r0_6|b0_6
                                            · exact Or.inl (fast9 62079608312865 0 1 11 2 3 8 9 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_2 G r2_11) (r2_3 G) r3_8 (r8_9 G) r9_10 (r10_6 G r6_10) (r6_0 G r0_6))
                                            · exact Or.inr (fast10 582409929505 0 1 2 3 5 4 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 (b5_4 G) b4_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_0 G b0_6))
                                    · exact Or.inr (fast10 111602312714785 0 1 5 4 10 11 7 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_11 G) (b11_7 G b7_11) b7_9 (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                                  · exact Or.inr (fast10 518234858785 0 1 5 4 2 3 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_0 G b0_7))
                            · rcases e8 G with r0_10|b0_10
                              · exact Or.inl (fast9 63253682061345 0 1 11 5 6 7 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_5 G r5_11) r5_6 (r6_7 G) r7_8 (r8_9 G) r9_10 (r10_0 G r0_10))
                              · exact Or.inr (fast10 169738517051425 0 1 4 6 7 9 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 (b6_7 G) b7_9 (b9_3 G b3_9) (b3_2 G) b2_11 (b11_10 G) (b10_0 G b0_10))
                        · exact Or.inr (fast10 517094021665 0 1 5 4 6 7 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                    · rcases e35 G with r3_11|b3_11
                      · rcases e38 G with r4_8|b4_8
                        · rcases e26 G with r2_10|b2_10
                          · exact Or.inl (fast9 59414547547425 0 1 11 3 2 10 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) (r3_2 G) r2_10 (r10_6 G r6_10) (r6_7 G) r7_8 (r8_0 G r0_8))
                          · rcases e9 G with r0_11|b0_11
                            · rcases e18 G with r1_10|b1_10
                              · exact Or.inl (fast9 161655388407585 0 1 10 6 7 8 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_6 G r6_10) (r6_7 G) r7_8 (r8_2 G r2_8) (r2_3 G) r3_11 (r11_0 G r0_11))
                              · exact Or.inr (fast10 3712875123745 0 1 10 2 3 9 7 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_2 G b2_10) (b2_3 G) b3_9 (b9_7 G b7_9) (b7_6 G) (b6_5 G b5_6) (b5_4 G) (b4_0 G b0_4))
                            · exact Or.inr (fast10 186093793718305 0 1 3 9 7 6 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_9 (b9_7 G b7_9) (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_10 (b10_11 G) (b11_0 G b0_11))
                        · exact Or.inr (fast10 581233449505 0 1 5 6 7 4 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_6 (b6_7 G) (b7_4 G b4_7) b4_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                      · exact Or.inr (fast10 148435482614305 0 1 5 6 7 4 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_6 (b6_7 G) (b7_4 G b4_7) b4_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
              · exact Or.inr (fast10 362509015585 0 1 5 8 9 7 6 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
          · exact Or.inr (fast10 57726340536865 0 1 11 10 4 6 7 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_4 G b4_10) b4_6 (b6_7 G) b7_9 (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
        · exact Or.inr (fast10 6049297111585 0 1 5 4 10 6 7 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_6 G b6_10) (b6_7 G) b7_9 (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))

theorem b910_762 (b0_2 : G.blue 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (b1_5 : G.blue 1 5) (b3_7 : G.blue 3 7) (r9_11 : G.red 9 11) (_r0_8 : G.red 0 8) (b4_10 : G.blue 4 10) (r6_11 : G.red 6 11) (b3_9 : G.blue 3 9) (_r8_11 : G.red 8 11) (r7_8 : G.red 7 8) (r5_11 : G.red 5 11) (r2_8 : G.red 2 8) (_b1_4 : G.blue 1 4) (b9_10 : G.blue 9 10) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e54 G with r7_10|b7_10
  · rcases e49 G with r6_9|b6_9
    · rcases e28 G with r3_4|b3_4
      · exact Or.inl (fast9 96797662060800 2 3 4 5 11 6 7 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 (r4_5 G) r5_11 (r11_6 G r6_11) (r6_7 G) r7_10 (r10_8 G r8_10) (r8_2 G r2_8))
      · rcases e9 G with r0_11|b0_11
        · rcases e11 G with r1_3|b1_3
          · exact Or.inl (fast9 158902633116705 0 1 3 2 8 7 6 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_8 (r8_7 G r7_8) (r7_6 G) r6_9 r9_11 (r11_0 G r0_11))
          · rcases e16 G with r1_8|b1_8
            · rcases e2 G with r0_4|b0_4
              · exact Or.inl (fast9 123571670679585 0 1 8 7 6 9 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_7 G r7_8) (r7_6 G) r6_9 r9_11 (r11_5 G r5_11) (r5_4 G) (r4_0 G r0_4))
              · rcases e1 G with r0_3|b0_3
                · exact Or.inl (fast9 167488524395265 0 3 2 8 9 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) r7_10 (r10_11 G) (r11_0 G r0_11))
                · rcases e10 G with r1_2|b1_2
                  · exact Or.inl (fast9 167488524387105 0 1 2 8 9 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) r7_10 (r10_11 G) (r11_0 G r0_11))
                  · rcases e48 G with r6_8|b6_8
                    · rcases e38 G with r4_8|b4_8
                      · rcases e3 G with r0_5|b0_5
                        · exact Or.inl (fast9 148723536494625 0 1 8 9 6 7 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) r7_10 (r10_11 G) (r11_5 G r5_11) (r5_0 G r0_5))
                        · rcases e55 G with r7_11|b7_11
                          · rcases e27 G with r2_11|b2_11
                            · rcases e29 G with r3_5|b3_5
                              · exact Or.inl (fast9 167149225386240 2 3 5 4 8 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_8 (r8_6 G r6_8) (r6_7 G) r7_10 (r10_11 G) (r11_2 G r2_11))
                              · rcases e34 G with r3_10|b3_10
                                · exact Or.inl (fast9 164941642355745 0 1 8 2 3 10 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) (r2_3 G) r3_10 (r10_7 G r7_10) (r7_6 G) r6_11 (r11_0 G r0_11))
                                · rcases e30 G with r3_6|b3_6
                                  · exact Or.inl (fast9 167140632056865 0 1 8 2 3 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) (r2_3 G) r3_6 (r6_7 G) r7_10 (r10_11 G) (r11_0 G r0_11))
                                  · rcases e53 G with r7_9|b7_9
                                    · rcases e19 G with r1_11|b1_11
                                      · rcases e46 G with r5_10|b5_10
                                        · exact Or.inl (fast9 164941647839265 0 1 8 4 5 10 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_4 G r4_8) (r4_5 G) r5_10 (r10_7 G r7_10) (r7_6 G) r6_11 (r11_0 G r0_11))
                                        · rcases e7 G with r0_9|b0_9
                                          · exact Or.inl (fast9 95191373448225 0 1 8 2 11 10 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) r2_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) r6_9 (r9_0 G r0_9))
                                          · exact Or.inr (fast10 10584251122465 0 1 2 3 7 6 4 5 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_9 G b9_10) (b9_0 G b0_9))
                                      · exact Or.inr (fast10 57520226394145 0 1 11 10 9 3 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_9 G b9_10) (b9_3 G b3_9) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                                    · exact Or.inr (fast10 9278834950945 0 1 2 3 6 7 9 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_6 (b6_7 G) b7_9 b9_10 (b10_4 G b4_10) (b4_5 G) (b5_0 G b0_5))
                            · rcases e46 G with r5_10|b5_10
                              · exact Or.inl (fast9 164941647839265 0 1 8 4 5 10 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_4 G r4_8) (r4_5 G) r5_10 (r10_7 G r7_10) (r7_6 G) r6_11 (r11_0 G r0_11))
                              · exact Or.inr (fast10 75868859245345 0 1 2 11 10 5 4 6 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_6 (b6_7 G) (b7_3 G b3_7) (b3_0 G b0_3))
                          · exact Or.inr (fast10 130088268612385 0 1 2 3 9 10 11 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_9 b9_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_0 G b0_4))
                      · rcases e55 G with r7_11|b7_11
                        · rcases e35 G with r3_11|b3_11
                          · rcases e50 G with r6_10|b6_10
                            · rcases e37 G with r4_7|b4_7
                              · exact Or.inl (fast9 158619140554785 0 1 8 9 6 7 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_4 G r4_7) (r4_5 G) r5_11 (r11_0 G r0_11))
                              · rcases e42 G with r5_6|b5_6
                                · rcases e20 G with r2_4|b2_4
                                  · exact Or.inl (fast9 158344830845985 0 1 8 2 4 5 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) r2_4 (r4_5 G) r5_6 (r6_7 G) r7_11 (r11_0 G r0_11))
                                  · rcases e39 G with r4_9|b4_9
                                    · exact Or.inl (fast9 158893479493665 0 1 8 7 6 5 4 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_7 G r7_8) (r7_6 G) (r6_5 G r5_6) (r5_4 G) r4_9 r9_11 (r11_0 G r0_11))
                                    · rcases e19 G with r1_11|b1_11
                                      · rcases e3 G with r0_5|b0_5
                                        · exact Or.inl (fast9 105568023893025 0 1 8 2 3 11 7 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) (r2_3 G) r3_11 (r11_7 G r7_11) (r7_6 G) (r6_5 G r5_6) (r5_0 G r0_5))
                                        · rcases e25 G with r2_9|b2_9
                                          · exact Or.inl (fast9 167484229420065 0 1 8 2 9 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) r2_9 (r9_6 G r6_9) (r6_7 G) r7_10 (r10_11 G) (r11_0 G r0_11))
                                          · rcases e22 G with r2_6|b2_6
                                            · exact Or.inl (fast9 162742048687905 0 1 8 10 7 6 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_10 (r10_7 G r7_10) (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_11 (r11_0 G r0_11))
                                            · exact Or.inr (fast10 516816462625 0 1 2 6 7 3 9 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_6 (b6_7 G) (b7_3 G b3_7) b3_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_0 G b0_5))
                                      · exact Or.inr (fast10 57520467384865 0 1 11 10 9 4 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_9 G b9_10) (b9_4 G b4_9) b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
                                · exact Or.inr (fast10 581233449505 0 1 5 6 7 4 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_6 (b6_7 G) (b7_4 G b4_7) b4_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                            · exact Or.inr (fast10 8286435427105 0 1 2 3 7 6 10 9 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 (b7_6 G) b6_10 (b10_9 G b9_10) (b9_8 G) (b8_4 G b4_8) (b4_0 G b0_4))
                          · exact Or.inr (fast10 148867864893985 0 1 5 4 8 9 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_9 G) b9_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                        · exact Or.inr (fast10 113839451030305 0 1 2 3 7 11 10 9 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 b7_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_4 G b4_8) (b4_0 G b0_4))
                    · exact Or.inr (fast10 10476868748065 0 1 2 3 7 6 8 9 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 (b7_6 G) b6_8 (b8_9 G) b9_10 (b10_4 G b4_10) (b4_0 G b0_4))
            · exact Or.inr (fast10 5787586304545 0 1 8 9 10 4 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_10 (b10_4 G b4_10) b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
        · exact Or.inr (fast10 186368918843425 0 1 5 4 6 7 3 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) (b7_3 G b3_7) b3_9 b9_10 (b10_11 G) (b11_0 G b0_11))
    · exact Or.inr (fast10 5912143370785 0 1 5 4 10 9 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_9 G b9_10) (b9_6 G b6_9) (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
  · exact Or.inr (fast10 8248035154465 0 1 5 4 6 7 10 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_9 G b9_10) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))

theorem b910_763 (b0_2 : G.blue 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (b1_5 : G.blue 1 5) (b3_7 : G.blue 3 7) (r9_11 : G.red 9 11) (b0_8 : G.blue 0 8) (r2_9 : G.red 2 9) (r1_9 : G.red 1 9) (r4_11 : G.red 4 11) (r3_10 : G.red 3 10) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e3 G with r0_5|b0_5
  · exact Or.inl (fast9 129948540490785 0 1 9 2 3 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) (r2_3 G) r3_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) (r5_0 G r0_5))
  · rcases e53 G with r7_9|b7_9
    · rcases e42 G with r5_6|b5_6
      · exact Or.inl (fast9 74288025903360 2 3 10 11 4 5 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) r5_6 (r6_7 G) r7_9 (r9_2 G r2_9))
      · rcases e27 G with r2_11|b2_11
        · rcases e2 G with r0_4|b0_4
          · exact Or.inl (fast9 146458385409825 0 1 9 8 10 3 2 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_3 G r3_10) (r3_2 G) r2_11 (r11_4 G r4_11) (r4_0 G r0_4))
          · rcases e43 G with r5_7|b5_7
            · exact Or.inl (fast9 161990605021440 2 3 10 8 9 7 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_8 G r8_10) (r8_9 G) (r9_7 G r7_9) (r7_5 G r5_7) (r5_4 G) r4_11 (r11_2 G r2_11))
            · rcases e19 G with r1_11|b1_11
              · rcases e4 G with r0_6|b0_6
                · exact Or.inl (fast9 57657939482145 0 1 11 10 3 2 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) r2_9 (r9_7 G r7_9) (r7_6 G) (r6_0 G r0_6))
                · rcases e51 G with r6_11|b6_11
                  · rcases e5 G with r0_7|b0_7
                    · exact Or.inl (fast9 129951080666145 0 1 9 2 3 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) (r2_3 G) r3_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_0 G r0_7))
                    · rcases e10 G with r1_2|b1_2
                      · exact Or.inl (fast9 163163525886480 1 2 3 10 8 9 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_10 (r10_8 G r8_10) (r8_9 G) (r9_7 G r7_9) (r7_6 G) r6_11 (r11_1 G r1_11))
                      · rcases e45 G with r5_9|b5_9
                        · rcases e40 G with r4_10|b4_10
                          · exact Or.inl (fast9 162042544922880 2 3 10 4 5 9 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_4 G r4_10) (r4_5 G) r5_9 (r9_7 G r7_9) (r7_6 G) r6_11 (r11_2 G r2_11))
                          · rcases e9 G with r0_11|b0_11
                            · rcases e32 G with r3_8|b3_8
                              · rcases e49 G with r6_9|b6_9
                                · rcases e15 G with r1_7|b1_7
                                  · exact Or.inl (fast9 167470237251105 0 1 7 6 9 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_9 (r9_2 G r2_9) (r2_3 G) r3_10 (r10_11 G) (r11_0 G r0_11))
                                  · rcases e23 G with r2_7|b2_7
                                    · exact Or.inl (fast9 167333335168545 0 1 9 6 7 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_10 (r10_11 G) (r11_0 G r0_11))
                                    · rcases e35 G with r3_11|b3_11
                                      · rcases e37 G with r4_7|b4_7
                                        · exact Or.inl (fast9 158619456119040 2 3 8 9 5 4 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_7 (r7_6 G) r6_11 (r11_2 G r2_11))
                                        · rcases e14 G with r1_6|b1_6
                                          · exact Or.inl (fast9 167470488909345 0 1 6 7 9 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_9 (r9_2 G r2_9) (r2_3 G) r3_10 (r10_11 G) (r11_0 G r0_11))
                                          · rcases e33 G with r3_9|b3_9
                                            · rcases e55 G with r7_11|b7_11
                                              · rcases e22 G with r2_6|b2_6
                                                · exact Or.inl (fast9 167362057757985 0 1 9 6 2 3 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) (r6_2 G r2_6) (r2_3 G) r3_8 r8_10 (r10_11 G) (r11_0 G r0_11))
                                                · rcases e21 G with r2_5|b2_5
                                                  · exact Or.inl (fast9 167361994843425 0 1 9 5 2 3 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_5 G r5_9) (r5_2 G r2_5) (r2_3 G) r3_8 r8_10 (r10_11 G) (r11_0 G r0_11))
                                                  · rcases e48 G with r6_8|b6_8
                                                    · exact Or.inl (fast9 158563867579425 0 1 9 2 3 8 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) (r2_3 G) r3_8 (r8_6 G r6_8) (r6_7 G) r7_11 (r11_0 G r0_11))
                                                    · rcases e39 G with r4_9|b4_9
                                                      · rcases e46 G with r5_10|b5_10
                                                        · exact Or.inl (fast9 165132910482465 0 1 9 2 3 10 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) (r2_3 G) r3_10 (r10_5 G r5_10) (r5_4 G) r4_11 (r11_0 G r0_11))
                                                        · rcases e57 G with r8_11|b8_11
                                                          · rcases e58 G with r9_10|b9_10
                                                            · rcases e20 G with r2_4|b2_4
                                                              · exact Or.inl (fast9 167361990911265 0 1 9 4 2 3 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_4 G r4_9) (r4_2 G r2_4) (r2_3 G) r3_8 r8_10 (r10_11 G) (r11_0 G r0_11))
                                                              · rcases e7 G with r0_9|b0_9
                                                                · rcases e12 G with r1_4|b1_4
                                                                  · exact Or.inl (fast9 158707635942945 0 1 4 5 9 2 3 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_9 (r9_2 G r2_9) (r2_3 G) r3_8 r8_11 (r11_0 G r0_11))
                                                                  · rcases e18 G with r1_10|b1_10
                                                                    · exact Or.inl (fast9 162040534025505 0 1 10 3 2 9 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_3 G r3_10) (r3_2 G) r2_9 (r9_5 G r5_9) (r5_4 G) r4_11 (r11_0 G r0_11))
                                                                    · exact Or.inr (fast10 3343788570145 0 1 10 4 5 2 3 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_4 G b4_10) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_7 (b7_6 G) b6_8 (b8_0 G b0_8))
                                                                · exact Or.inr (fast10 727333618465 0 1 2 3 7 4 5 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 (b7_4 G b4_7) (b4_5 G) b5_6 b6_8 (b8_9 G) (b9_0 G b0_9))
                                                            · exact Or.inr (fast10 9458867913505 0 1 2 3 7 4 5 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 (b7_4 G b4_7) (b4_5 G) b5_10 (b10_9 G b9_10) (b9_8 G) (b8_0 G b0_8))
                                                          · exact Or.inr (fast10 167170067022625 0 1 2 3 7 4 5 10 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 (b7_4 G b4_7) (b4_5 G) b5_10 (b10_11 G) (b11_8 G b8_11) (b8_0 G b0_8))
                                                      · exact Or.inr (fast10 589927236385 0 1 2 3 7 5 4 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 (b7_5 G b5_7) (b5_4 G) b4_9 (b9_8 G) (b8_6 G b6_8) (b6_0 G b0_6))
                                              · exact Or.inr (fast10 113251217589025 0 1 2 3 7 11 10 4 5 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 b7_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_6 (b6_0 G b0_6))
                                            · exact Or.inr (fast10 663122904865 0 1 5 4 6 7 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_9 (b9_8 G) (b8_0 G b0_8))
                                      · exact Or.inr (fast10 94560844202785 0 1 2 3 11 10 4 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_6 (b6_7 G) (b7_0 G b0_7))
                                · exact Or.inr (fast10 662908125985 0 1 2 3 7 5 4 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 (b7_5 G b5_7) (b5_4 G) b4_6 b6_9 (b9_8 G) (b8_0 G b0_8))
                              · rcases e58 G with r9_10|b9_10
                                · rcases e57 G with r8_11|b8_11
                                  · rcases e49 G with r6_9|b6_9
                                    · rcases e15 G with r1_7|b1_7
                                      · exact Or.inl (fast9 167470237251105 0 1 7 6 9 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_9 (r9_2 G r2_9) (r2_3 G) r3_10 (r10_11 G) (r11_0 G r0_11))
                                      · rcases e39 G with r4_9|b4_9
                                        · rcases e21 G with r2_5|b2_5
                                          · exact Or.inl (fast9 167331931387425 0 1 9 4 5 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_4 G r4_9) (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_10 (r10_11 G) (r11_0 G r0_11))
                                          · rcases e35 G with r3_11|b3_11
                                            · rcases e23 G with r2_7|b2_7
                                              · exact Or.inl (fast9 167333335168545 0 1 9 6 7 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_10 (r10_11 G) (r11_0 G r0_11))
                                              · rcases e37 G with r4_7|b4_7
                                                · exact Or.inl (fast9 161991000203520 2 3 10 8 9 4 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_8 G r8_10) (r8_9 G) (r9_4 G r4_9) r4_7 (r7_6 G) r6_11 (r11_2 G r2_11))
                                                · rcases e7 G with r0_9|b0_9
                                                  · rcases e55 G with r7_11|b7_11
                                                    · rcases e22 G with r2_6|b2_6
                                                      · exact Or.inl (fast9 167333083510305 0 1 9 7 6 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_7 G r7_9) (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_10 (r10_11 G) (r11_0 G r0_11))
                                                      · rcases e14 G with r1_6|b1_6
                                                        · exact Or.inl (fast9 167470488909345 0 1 6 7 9 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_9 (r9_2 G r2_9) (r2_3 G) r3_10 (r10_11 G) (r11_0 G r0_11))
                                                        · rcases e33 G with r3_9|b3_9
                                                          · rcases e18 G with r1_10|b1_10
                                                            · exact Or.inl (fast9 162040534025505 0 1 10 3 2 9 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_3 G r3_10) (r3_2 G) r2_9 (r9_5 G r5_9) (r5_4 G) r4_11 (r11_0 G r0_11))
                                                            · exact Or.inr (fast10 3343469811745 0 1 10 4 5 6 7 2 3 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_4 G b4_10) (b4_5 G) b5_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_8 (b8_0 G b0_8))
                                                          · exact Or.inr (fast10 663409230625 0 1 2 5 4 6 7 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_5 (b5_4 G) b4_6 (b6_7 G) (b7_3 G b3_7) b3_9 (b9_8 G) (b8_0 G b0_8))
                                                    · exact Or.inr (fast10 113251217589025 0 1 2 3 7 11 10 4 5 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 b7_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_6 (b6_0 G b0_6))
                                                  · exact Or.inr (fast10 727833740065 0 1 2 5 4 6 7 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_5 (b5_4 G) b4_6 (b6_7 G) (b7_3 G b3_7) b3_8 (b8_9 G) (b9_0 G b0_9))
                                            · exact Or.inr (fast10 94560844202785 0 1 2 3 11 10 4 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_6 (b6_7 G) (b7_0 G b0_7))
                                        · exact Or.inr (fast10 662875685665 0 1 2 3 7 6 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_9 (b9_8 G) (b8_0 G b0_8))
                                    · exact Or.inr (fast10 662908125985 0 1 2 3 7 5 4 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 (b7_5 G b5_7) (b5_4 G) b4_6 b6_9 (b9_8 G) (b8_0 G b0_8))
                                  · exact Or.inr (fast10 167170066039585 0 1 2 3 7 5 4 10 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 (b7_5 G b5_7) (b5_4 G) b4_10 (b10_11 G) (b11_8 G b8_11) (b8_0 G b0_8))
                                · exact Or.inr (fast10 9458866930465 0 1 2 3 7 5 4 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 (b7_5 G b5_7) (b5_4 G) b4_10 (b10_9 G b9_10) (b9_8 G) (b8_0 G b0_8))
                            · exact Or.inr (fast10 185818915816225 0 1 2 3 7 6 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_10 (b10_11 G) (b11_0 G b0_11))
                        · exact Or.inr (fast10 662876668705 0 1 2 3 7 6 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) (b8_0 G b0_8))
                  · rcases e46 G with r5_10|b5_10
                    · rcases e24 G with r2_8|b2_8
                      · exact Or.inl (fast9 165077075907600 1 9 8 2 3 10 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) r3_10 (r10_5 G r5_10) (r5_4 G) r4_11 (r11_1 G r1_11))
                      · rcases e58 G with r9_10|b9_10
                        · rcases e7 G with r0_9|b0_9
                          · exact Or.inl (fast9 59992108726305 0 1 11 4 5 10 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_4 G r4_11) (r4_5 G) r5_10 (r10_3 G r3_10) (r3_2 G) r2_9 (r9_0 G r0_9))
                          · exact Or.inr (fast10 727547410465 0 1 5 4 6 7 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_8 (b8_9 G) (b9_0 G b0_9))
                        · exact Or.inr (fast10 113838195477025 0 1 5 4 6 11 10 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 b6_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_2 G b2_8) (b2_0 G b0_2))
                    · rcases e12 G with r1_4|b1_4
                      · rcases e24 G with r2_8|b2_8
                        · rcases e45 G with r5_9|b5_9
                          · exact Or.inl (fast9 167422123472400 1 4 5 9 8 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) r5_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) r3_10 (r10_11 G) (r11_1 G r1_11))
                          · exact Or.inr (fast10 113912288653825 0 2 3 7 6 11 10 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_7 (b7_6 G) b6_11 (b11_10 G) (b10_5 G b5_10) b5_9 (b9_8 G) (b8_0 G b0_8))
                        · exact Or.inr (fast10 92403909298465 0 1 5 10 11 6 7 3 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_8 (b8_0 G b0_8))
                      · exact Or.inr (fast10 111052943759905 0 1 4 5 10 11 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
              · rcases e50 G with r6_10|b6_10
                · rcases e46 G with r5_10|b5_10
                  · rcases e33 G with r3_9|b3_9
                    · exact Or.inl (fast9 165134068097280 2 3 9 7 6 10 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_7 G r7_9) (r7_6 G) r6_10 (r10_5 G r5_10) (r5_4 G) r4_11 (r11_2 G r2_11))
                    · rcases e38 G with r4_8|b4_8
                      · exact Or.inl (fast9 162072000733440 2 3 10 6 7 9 8 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_6 G r6_10) (r6_7 G) r7_9 (r9_8 G) (r8_4 G r4_8) r4_11 (r11_2 G r2_11))
                      · exact Or.inr (fast10 580981791265 0 1 5 7 6 4 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_7 (b7_6 G) (b6_4 G b4_6) b4_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                  · exact Or.inr (fast10 57176875244065 0 1 11 10 5 4 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
                · exact Or.inr (fast10 57176843786785 0 1 11 10 6 4 5 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_6 G b6_10) (b6_4 G b4_6) (b4_5 G) b5_7 (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
        · rcases e8 G with r0_10|b0_10
          · rcases e57 G with r8_11|b8_11
            · rcases e40 G with r4_10|b4_10
              · rcases e29 G with r3_5|b3_5
                · exact Or.inl (fast9 150839258207265 0 1 9 2 3 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) (r2_3 G) r3_5 (r5_4 G) r4_11 (r11_10 G) (r10_0 G r0_10))
                · rcases e43 G with r5_7|b5_7
                  · rcases e14 G with r1_6|b1_6
                    · exact Or.inl (fast9 133076396408865 0 1 6 7 5 4 11 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_5 G r5_7) (r5_4 G) r4_11 (r11_8 G r8_11) r8_10 (r10_0 G r0_10))
                    · rcases e22 G with r2_6|b2_6
                      · exact Or.inl (fast9 10103465444385 0 1 9 2 6 7 5 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) r2_6 (r6_7 G) (r7_5 G r5_7) (r5_4 G) r4_10 (r10_0 G r0_10))
                      · rcases e54 G with r7_10|b7_10
                        · exact Or.inl (fast9 98082028388385 0 1 9 8 11 4 5 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_11 (r11_4 G r4_11) (r4_5 G) r5_7 r7_10 (r10_0 G r0_10))
                        · rcases e19 G with r1_11|b1_11
                          · exact Or.inl (fast9 63189174976545 0 1 11 4 5 7 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_4 G r4_11) (r4_5 G) r5_7 r7_9 (r9_8 G) r8_10 (r10_0 G r0_10))
                          · exact Or.inr (fast10 57176092141345 0 1 11 10 7 3 2 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_7 G b7_10) (b7_3 G b3_7) (b3_2 G) b2_6 (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                  · rcases e50 G with r6_10|b6_10
                    · rcases e21 G with r2_5|b2_5
                      · exact Or.inl (fast9 80470513911585 0 1 9 11 4 5 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 r9_11 (r11_4 G r4_11) (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_10 (r10_0 G r0_10))
                      · rcases e12 G with r1_4|b1_4
                        · exact Or.inl (fast9 80698140755745 0 1 4 11 8 9 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_11 (r11_8 G r8_11) (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_10 (r10_0 G r0_10))
                        · rcases e55 G with r7_11|b7_11
                          · rcases e45 G with r5_9|b5_9
                            · exact Or.inl (fast9 115656897134625 0 1 9 5 4 11 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_5 G r5_9) (r5_4 G) r4_11 (r11_7 G r7_11) (r7_6 G) r6_10 (r10_0 G r0_10))
                            · exact Or.inr (fast10 662842861345 0 1 4 6 7 3 2 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_5 b5_9 (b9_8 G) (b8_0 G b0_8))
                          · rcases e58 G with r9_10|b9_10
                            · rcases e32 G with r3_8|b3_8
                              · rcases e46 G with r5_10|b5_10
                                · rcases e49 G with r6_9|b6_9
                                  · rcases e23 G with r2_7|b2_7
                                    · exact Or.inl (fast9 10137532134945 0 1 9 6 7 2 3 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_8 r8_10 (r10_0 G r0_10))
                                    · rcases e37 G with r4_7|b4_7
                                      · exact Or.inl (fast9 98081886830625 0 1 9 8 11 4 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_11 (r11_4 G r4_11) r4_7 (r7_6 G) r6_10 (r10_0 G r0_10))
                                      · rcases e45 G with r5_9|b5_9
                                        · rcases e22 G with r2_6|b2_6
                                          · exact Or.inl (fast9 150869383341345 0 1 9 6 2 3 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) (r6_2 G r2_6) (r2_3 G) r3_8 r8_11 (r11_10 G) (r10_0 G r0_10))
                                          · rcases e10 G with r1_2|b1_2
                                            · exact Or.inl (fast9 10329404228385 0 1 2 3 8 9 5 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_10 (r10_0 G r0_10))
                                            · rcases e33 G with r3_9|b3_9
                                              · rcases e20 G with r2_4|b2_4
                                                · exact Or.inl (fast9 10136127370785 0 1 9 5 4 2 3 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_5 G r5_9) (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_8 r8_10 (r10_0 G r0_10))
                                                · rcases e18 G with r1_10|b1_10
                                                  · rcases e5 G with r0_7|b0_7
                                                    · exact Or.inl (fast9 7931059786785 0 1 9 2 3 8 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) (r2_3 G) r3_8 r8_10 (r10_6 G r6_10) (r6_7 G) (r7_0 G r0_7))
                                                    · rcases e2 G with r0_4|b0_4
                                                      · exact Or.inl (fast9 7928518628385 0 1 9 2 3 8 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) (r2_3 G) r3_8 r8_10 (r10_5 G r5_10) (r5_4 G) (r4_0 G r0_4))
                                                      · rcases e48 G with r6_8|b6_8
                                                        · exact Or.inl (fast9 111682110562560 2 3 8 6 10 11 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_6 G r6_8) r6_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) r5_9 (r9_2 G r2_9))
                                                        · exact Or.inr (fast10 123190554875425 0 1 4 5 3 2 11 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_11 (b11_7 G b7_11) (b7_6 G) b6_8 (b8_0 G b0_8))
                                                  · exact Or.inr (fast10 73669303428385 0 1 10 11 2 3 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                                              · exact Or.inr (fast10 663409230625 0 1 2 5 4 6 7 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_5 (b5_4 G) b4_6 (b6_7 G) (b7_3 G b3_7) b3_9 (b9_8 G) (b8_0 G b0_8))
                                        · exact Or.inr (fast10 662842865185 0 1 4 6 7 2 3 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_5 b5_9 (b9_8 G) (b8_0 G b0_8))
                                  · exact Or.inr (fast10 663442646305 0 1 4 5 2 3 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_7 (b7_6 G) b6_9 (b9_8 G) (b8_0 G b0_8))
                                · exact Or.inr (fast10 150634513000225 0 1 4 6 7 3 2 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_11 (b11_10 G) (b10_5 G b5_10) (b5_0 G b0_5))
                              · exact Or.inr (fast10 123189950912545 0 1 4 5 6 7 11 2 3 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 (b6_7 G) b7_11 (b11_2 G b2_11) (b2_3 G) b3_8 (b8_0 G b0_8))
                            · exact Or.inr (fast10 132602824709665 0 1 4 5 3 2 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_0 G b0_8))
                    · rcases e12 G with r1_4|b1_4
                      · exact Or.inl (fast9 80698140755745 0 1 4 11 8 9 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_11 (r11_8 G r8_11) (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_10 (r10_0 G r0_10))
                      · exact Or.inr (fast10 167127499889185 0 1 4 5 3 7 6 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) b3_7 (b7_6 G) b6_10 (b10_11 G) (b11_2 G b2_11) (b2_0 G b0_2))
              · rcases e52 G with r7_8|b7_8
                · rcases e14 G with r1_6|b1_6
                  · exact Or.inl (fast9 10330520454945 0 1 6 7 8 9 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_10 (r10_0 G r0_10))
                  · exact Or.inr (fast10 131942530504225 0 1 6 7 3 2 11 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) (b5_0 G b0_5))
                · exact Or.inr (fast10 111096043439905 0 1 5 4 10 11 2 3 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_7 b7_8 (b8_0 G b0_8))
            · exact Or.inr (fast10 158374322010145 0 1 5 4 6 7 3 2 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_11 (b11_8 G b8_11) (b8_0 G b0_8))
          · exact Or.inr (fast10 169326488614945 0 1 5 4 6 7 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_11 (b11_10 G) (b10_0 G b0_10))
    · rcases e22 G with r2_6|b2_6
      · rcases e32 G with r3_8|b3_8
        · rcases e43 G with r5_7|b5_7
          · exact Or.inl (fast9 88250999251200 2 3 8 9 11 4 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_9 G) r9_11 (r11_4 G r4_11) (r4_5 G) r5_7 (r7_6 G) (r6_2 G r2_6))
          · rcases e19 G with r1_11|b1_11
            · rcases e5 G with r0_7|b0_7
              · exact Or.inl (fast9 5723446601505 0 1 9 8 10 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_3 G r3_10) (r3_2 G) r2_6 (r6_7 G) (r7_0 G r0_7))
              · rcases e42 G with r5_6|b5_6
                · exact Or.inl (fast9 158480106800400 1 9 8 3 2 6 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) r2_6 (r6_5 G r5_6) (r5_4 G) r4_11 (r11_1 G r1_11))
                · rcases e37 G with r4_7|b4_7
                  · exact Or.inl (fast9 158481978508560 1 9 8 3 2 6 7 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) r2_6 (r6_7 G) (r7_4 G r4_7) r4_11 (r11_1 G r1_11))
                  · rcases e46 G with r5_10|b5_10
                    · rcases e2 G with r0_4|b0_4
                      · exact Or.inl (fast9 7928518628385 0 1 9 2 3 8 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) (r2_3 G) r3_8 r8_10 (r10_5 G r5_10) (r5_4 G) (r4_0 G r0_4))
                      · rcases e11 G with r1_3|b1_3
                        · exact Or.inl (fast9 165223104783120 1 3 2 9 8 10 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_9 (r9_8 G) r8_10 (r10_5 G r5_10) (r5_4 G) r4_11 (r11_1 G r1_11))
                        · exact Or.inr (fast10 663695536705 0 2 3 1 5 4 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) (b3_1 G b1_3) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_9 (b9_8 G) (b8_0 G b0_8))
                    · rcases e35 G with r3_11|b3_11
                      · rcases e18 G with r1_10|b1_10
                        · rcases e4 G with r0_6|b0_6
                          · exact Or.inl (fast9 111274163730465 0 1 9 8 10 11 3 2 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_6 (r6_0 G r0_6))
                          · rcases e15 G with r1_7|b1_7
                            · exact Or.inl (fast9 151140486370320 1 7 6 2 3 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_7 (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_8 (r8_9 G) r9_11 (r11_10 G) (r10_1 G r1_10))
                            · rcases e55 G with r7_11|b7_11
                              · exact Or.inl (fast9 150785396589840 1 9 8 3 2 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) r2_6 (r6_7 G) r7_11 (r11_10 G) (r10_1 G r1_10))
                              · rcases e14 G with r1_6|b1_6
                                · rcases e39 G with r4_9|b4_9
                                  · exact Or.inl (fast9 151066918732560 1 6 2 3 8 9 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 (r6_2 G r2_6) (r2_3 G) r3_8 (r8_9 G) (r9_4 G r4_9) r4_11 (r11_10 G) (r10_1 G r1_10))
                                  · exact Or.inr (fast10 93022133420065 0 1 5 10 11 7 6 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) b4_9 (b9_8 G) (b8_0 G b0_8))
                                · exact Or.inr (fast10 129744575437345 0 1 6 4 5 10 11 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) b5_10 (b10_11 G) (b11_7 G b7_11) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
                        · rcases e51 G with r6_11|b6_11
                          · rcases e9 G with r0_11|b0_11
                            · exact Or.inl (fast9 164050705082145 0 1 9 8 10 3 2 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_3 G r3_10) (r3_2 G) r2_6 r6_11 (r11_0 G r0_11))
                            · exact Or.inr (fast10 185818630468225 0 2 3 7 6 4 5 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_1 G b1_5) b1_10 (b10_11 G) (b11_0 G b0_11))
                          · exact Or.inr (fast10 73669518203425 0 1 10 11 6 4 5 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_6 G b6_11) (b6_4 G b4_6) (b4_5 G) b5_7 (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
                      · exact Or.inr (fast10 76529881526785 0 2 3 11 10 5 4 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_7 b7_9 (b9_8 G) (b8_0 G b0_8))
            · rcases e46 G with r5_10|b5_10
              · rcases e50 G with r6_10|b6_10
                · exact Or.inl (fast9 97044944789760 2 3 8 9 11 4 5 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_9 G) r9_11 (r11_4 G r4_11) (r4_5 G) r5_10 (r10_6 G r6_10) (r6_2 G r2_6))
                · exact Or.inr (fast10 57176843786785 0 1 11 10 6 4 5 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_6 G b6_10) (b6_4 G b4_6) (b4_5 G) b5_7 (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
              · exact Or.inr (fast10 57176875244065 0 1 11 10 5 4 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
        · exact Or.inr (fast10 517094021665 0 1 5 4 6 7 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
      · exact Or.inr (fast10 663659771425 0 1 5 4 6 2 3 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_2 G b2_6) (b2_3 G) b3_7 b7_9 (b9_8 G) (b8_0 G b0_8))

theorem b910_764 (b0_2 : G.blue 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (b1_5 : G.blue 1 5) (b3_7 : G.blue 3 7) (_r9_11 : G.red 9 11) (b0_8 : G.blue 0 8) (r2_9 : G.red 2 9) (r1_9 : G.red 1 9) (r4_11 : G.red 4 11) (b3_10 : G.blue 3 10) (r7_11 : G.red 7 11) (r6_9 : G.red 6 9) (r2_11 : G.red 2 11) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e3 G with r0_5|b0_5
  · rcases e1 G with r0_3|b0_3
    · exact Or.inl (fast9 123421884687105 0 3 2 9 6 7 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_9 (r9_6 G r6_9) (r6_7 G) r7_11 (r11_4 G r4_11) (r4_5 G) (r5_0 G r0_5))
    · rcases e29 G with r3_5|b3_5
      · exact Or.inl (fast9 105760693454625 0 1 9 6 7 11 2 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) (r6_7 G) r7_11 (r11_2 G r2_11) (r2_3 G) r3_5 (r5_0 G r0_5))
      · rcases e53 G with r7_9|b7_9
        · rcases e11 G with r1_3|b1_3
          · exact Or.inl (fast9 123490520282145 0 1 3 2 9 7 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_9 (r9_7 G r7_9) r7_11 (r11_4 G r4_11) (r4_5 G) (r5_0 G r0_5))
          · rcases e54 G with r7_10|b7_10
            · exact Or.inl (fast9 129949949755425 0 1 9 6 7 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) (r6_7 G) r7_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) (r5_0 G r0_5))
            · rcases e19 G with r1_11|b1_11
              · rcases e39 G with r4_9|b4_9
                · rcases e28 G with r3_4|b3_4
                  · exact Or.inl (fast9 88168172385825 0 1 9 7 11 2 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_7 G r7_9) r7_11 (r11_2 G r2_11) (r2_3 G) r3_4 (r4_5 G) (r5_0 G r0_5))
                  · rcases e48 G with r6_8|b6_8
                    · exact Or.inl (fast9 129970082414625 0 1 9 6 8 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) r6_8 r8_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) (r5_0 G r0_5))
                    · rcases e20 G with r2_4|b2_4
                      · exact Or.inl (fast9 105760693946145 0 1 9 6 7 11 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) (r6_7 G) r7_11 (r11_2 G r2_11) r2_4 (r4_5 G) (r5_0 G r0_5))
                      · exact Or.inr (fast10 7741832979745 0 1 5 4 2 3 10 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_10 (b10_7 G b7_10) (b7_6 G) b6_8 (b8_0 G b0_8))
                · rcases e48 G with r6_8|b6_8
                  · exact Or.inl (fast9 129970082414625 0 1 9 6 8 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) r6_8 r8_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) (r5_0 G r0_5))
                  · exact Or.inr (fast10 371635558945 0 1 5 4 9 8 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
              · exact Or.inr (fast10 57176056371745 0 1 11 10 7 6 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
        · rcases e10 G with r1_2|b1_2
          · exact Or.inl (fast9 123421884678945 0 1 2 9 6 7 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_9 (r9_6 G r6_9) (r6_7 G) r7_11 (r11_4 G r4_11) (r4_5 G) (r5_0 G r0_5))
          · exact Or.inr (fast10 663695541025 0 1 2 3 5 4 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 (b5_4 G) b4_6 (b6_7 G) b7_9 (b9_8 G) (b8_0 G b0_8))
  · rcases e19 G with r1_11|b1_11
    · rcases e1 G with r0_3|b0_3
      · rcases e54 G with r7_10|b7_10
        · exact Or.inl (fast9 129949939832865 0 1 9 6 7 10 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) (r6_7 G) r7_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) (r3_0 G r0_3))
        · rcases e45 G with r5_9|b5_9
          · rcases e24 G with r2_8|b2_8
            · exact Or.inl (fast9 53218945308705 0 1 11 4 5 9 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_4 G r4_11) (r4_5 G) r5_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) (r3_0 G r0_3))
            · exact Or.inr (fast10 7741229009185 0 1 5 4 6 7 10 3 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_3 G b3_10) (b3_2 G) b2_8 (b8_0 G b0_8))
          · exact Or.inr (fast10 5060923175425 0 2 3 10 7 6 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_10 (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) (b8_0 G b0_8))
      · rcases e29 G with r3_5|b3_5
        · rcases e37 G with r4_7|b4_7
          · exact Or.inl (fast9 158468244076560 1 9 6 7 4 5 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_9 (r9_6 G r6_9) (r6_7 G) (r7_4 G r4_7) (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_11 (r11_1 G r1_11))
          · rcases e51 G with r6_11|b6_11
            · rcases e2 G with r0_4|b0_4
              · exact Or.inl (fast9 88167164769825 0 1 9 6 11 2 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) r6_11 (r11_2 G r2_11) (r2_3 G) r3_5 (r5_4 G) (r4_0 G r0_4))
              · rcases e12 G with r1_4|b1_4
                · exact Or.inl (fast9 158744259478800 1 4 5 3 2 9 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_9 (r9_6 G r6_9) (r6_7 G) r7_11 (r11_1 G r1_11))
                · rcases e48 G with r6_8|b6_8
                  · exact Or.inl (fast9 88615496720640 2 3 5 4 11 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_11 (r11_7 G r7_11) (r7_6 G) r6_8 (r8_9 G) (r9_2 G r2_9))
                  · rcases e26 G with r2_10|b2_10
                    · exact Or.inl (fast9 162878052656400 1 9 8 10 2 3 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_9 (r9_8 G) r8_10 (r10_2 G r2_10) (r2_3 G) r3_5 (r5_4 G) r4_11 (r11_1 G r1_11))
                    · rcases e58 G with r9_10|b9_10
                      · rcases e57 G with r8_11|b8_11
                        · rcases e47 G with r5_11|b5_11
                          · rcases e54 G with r7_10|b7_10
                            · exact Or.inl (fast9 97377481662720 2 3 5 4 11 6 7 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_11 (r11_6 G r6_11) (r6_7 G) r7_10 (r10_9 G r9_10) (r9_2 G r2_9))
                            · rcases e39 G with r4_9|b4_9
                              · rcases e9 G with r0_11|b0_11
                                · rcases e10 G with r1_2|b1_2
                                  · exact Or.inl (fast9 158810850607905 0 1 2 3 5 4 9 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 (r5_4 G) r4_9 (r9_6 G r6_9) r6_11 (r11_0 G r0_11))
                                  · rcases e45 G with r5_9|b5_9
                                    · rcases e23 G with r2_7|b2_7
                                      · exact Or.inl (fast9 158537985845025 0 1 9 4 5 3 2 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_4 G r4_9) (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_7 r7_11 (r11_0 G r0_11))
                                      · rcases e46 G with r5_10|b5_10
                                        · exact Or.inl (fast9 164050577160225 0 1 9 8 10 5 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_5 G r5_10) (r5_3 G r3_5) (r3_2 G) r2_11 (r11_0 G r0_11))
                                        · exact Or.inr (fast10 5542813057825 0 1 2 3 10 5 4 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_10 (b10_5 G b5_10) (b5_4 G) b4_7 (b7_6 G) b6_8 (b8_0 G b0_8))
                                    · exact Or.inr (fast10 662876668705 0 1 2 3 7 6 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) (b8_0 G b0_8))
                                · exact Or.inr (fast10 185819163031585 0 1 5 4 6 7 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_10 (b10_11 G) (b11_0 G b0_11))
                              · exact Or.inr (fast10 9094425717025 0 1 4 9 8 6 7 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) b7_10 (b10_2 G b2_10) (b2_3 G) (b3_0 G b0_3))
                          · exact Or.inr (fast10 94603252559905 0 1 4 5 11 10 3 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_11 (b11_10 G) (b10_3 G b3_10) b3_7 (b7_6 G) b6_8 (b8_0 G b0_8))
                        · exact Or.inr (fast10 167170126604065 0 1 4 6 7 3 2 10 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_10 (b10_11 G) (b11_8 G b8_11) (b8_0 G b0_8))
                      · exact Or.inr (fast10 9458927494945 0 1 4 6 7 3 2 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_10 (b10_9 G b9_10) (b9_8 G) (b8_0 G b0_8))
            · exact Or.inr (fast10 131942841621025 0 1 5 4 7 6 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_7 (b7_6 G) b6_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
        · rcases e52 G with r7_8|b7_8
          · rcases e11 G with r1_3|b1_3
            · exact Or.inl (fast9 167432404607760 1 3 2 9 6 7 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_9 (r9_6 G r6_9) (r6_7 G) r7_8 r8_10 (r10_11 G) (r11_1 G r1_11))
            · rcases e45 G with r5_9|b5_9
              · rcases e30 G with r3_6|b3_6
                · exact Or.inl (fast9 167294965662480 1 9 2 3 6 7 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_9 (r9_2 G r2_9) (r2_3 G) r3_6 (r6_7 G) r7_8 r8_10 (r10_11 G) (r11_1 G r1_11))
                · rcases e2 G with r0_4|b0_4
                  · exact Or.inl (fast9 148667407859745 0 1 9 6 7 8 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) (r6_7 G) r7_8 r8_10 (r10_11 G) (r11_4 G r4_11) (r4_0 G r0_4))
                  · rcases e4 G with r0_6|b0_6
                    · exact Or.inl (fast9 94796521669665 0 1 9 2 11 10 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) r2_11 (r11_10 G) (r10_8 G r8_10) (r8_7 G r7_8) (r7_6 G) (r6_0 G r0_6))
                    · rcases e54 G with r7_10|b7_10
                      · rcases e28 G with r3_4|b3_4
                        · exact Or.inl (fast9 167471348916480 2 3 4 5 9 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 (r4_5 G) r5_9 (r9_6 G r6_9) (r6_7 G) r7_10 (r10_11 G) (r11_2 G r2_11))
                        · rcases e32 G with r3_8|b3_8
                          · exact Or.inl (fast9 158756041662720 2 3 8 7 6 9 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_7 G r7_8) (r7_6 G) r6_9 (r9_5 G r5_9) (r5_4 G) r4_11 (r11_2 G r2_11))
                          · rcases e53 G with r7_9|b7_9
                            · rcases e5 G with r0_7|b0_7
                              · exact Or.inl (fast9 113492636270625 0 1 9 5 4 11 10 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_5 G r5_9) (r5_4 G) r4_11 (r11_10 G) (r10_8 G r8_10) (r8_7 G r7_8) (r7_0 G r0_7))
                              · rcases e22 G with r2_6|b2_6
                                · exact Or.inl (fast9 111687177273600 2 6 7 8 10 11 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_6 (r6_7 G) r7_8 r8_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) r5_9 (r9_2 G r2_9))
                                · rcases e58 G with r9_10|b9_10
                                  · rcases e7 G with r0_9|b0_9
                                    · rcases e42 G with r5_6|b5_6
                                      · exact Or.inl (fast9 53431378378785 0 1 11 4 5 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_4 G r4_11) (r4_5 G) r5_6 (r6_7 G) r7_8 (r8_9 G) (r9_0 G r0_9))
                                      · rcases e39 G with r4_9|b4_9
                                        · rcases e14 G with r1_6|b1_6
                                          · exact Or.inl (fast9 130383446280225 0 1 6 7 8 10 11 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_8 r8_10 (r10_11 G) (r11_2 G r2_11) r2_9 (r9_0 G r0_9))
                                          · rcases e33 G with r3_9|b3_9
                                            · rcases e47 G with r5_11|b5_11
                                              · rcases e40 G with r4_10|b4_10
                                                · exact Or.inl (fast9 59994120978465 0 1 11 5 4 10 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_5 G r5_11) (r5_4 G) r4_10 (r10_7 G r7_10) (r7_6 G) r6_9 (r9_0 G r0_9))
                                                · rcases e57 G with r8_11|b8_11
                                                  · rcases e51 G with r6_11|b6_11
                                                    · rcases e12 G with r1_4|b1_4
                                                      · exact Or.inl (fast9 88615749353505 0 1 4 5 11 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_11 (r11_6 G r6_11) (r6_7 G) r7_8 (r8_9 G) (r9_0 G r0_9))
                                                      · rcases e35 G with r3_11|b3_11
                                                        · rcases e20 G with r2_4|b2_4
                                                          · exact Or.inl (fast9 148667407868160 2 3 9 6 7 8 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_6 G r6_9) (r6_7 G) r7_8 r8_10 (r10_11 G) (r11_4 G r4_11) (r4_2 G r2_4))
                                                          · rcases e21 G with r2_5|b2_5
                                                            · exact Or.inl (fast9 148667416715520 2 3 9 6 7 8 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_6 G r6_9) (r6_7 G) r7_8 r8_10 (r10_11 G) (r11_5 G r5_11) (r5_2 G r2_5))
                                                            · rcases e9 G with r0_11|b0_11
                                                              · rcases e10 G with r1_2|b1_2
                                                                · exact Or.inl (fast9 158709611250465 0 1 2 3 9 6 7 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_9 (r9_6 G r6_9) (r6_7 G) r7_8 r8_11 (r11_0 G r0_11))
                                                                · rcases e16 G with r1_8|b1_8
                                                                  · exact Or.inl (fast9 158756033824545 0 1 8 7 6 9 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_7 G r7_8) (r7_6 G) r6_9 (r9_2 G r2_9) (r2_3 G) r3_11 (r11_0 G r0_11))
                                                                  · rcases e26 G with r2_10|b2_10
                                                                    · exact Or.inl (fast9 165134915880225 0 1 9 3 2 10 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) (r3_2 G) r2_10 (r10_7 G r7_10) (r7_6 G) r6_11 (r11_0 G r0_11))
                                                                    · exact Or.inr (fast10 6612798883105 0 1 8 3 2 10 4 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_3 G b3_8) (b3_2 G) b2_10 (b10_4 G b4_10) (b4_5 G) b5_6 (b6_7 G) (b7_0 G b0_7))
                                                              · exact Or.inr (fast10 185818630600225 0 1 3 7 6 2 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_7 (b7_6 G) (b6_2 G b2_6) b2_5 (b5_4 G) b4_10 (b10_11 G) (b11_0 G b0_11))
                                                        · exact Or.inr (fast10 111053513193505 0 1 5 4 10 11 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_6 (b6_7 G) (b7_0 G b0_7))
                                                    · exact Or.inr (fast10 111053479647265 0 1 5 4 10 11 6 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_11 G) (b11_6 G b6_11) (b6_2 G b2_6) (b2_3 G) b3_7 (b7_0 G b0_7))
                                                  · exact Or.inr (fast10 167168807744545 0 1 3 2 6 5 4 10 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_6 (b6_5 G b5_6) (b5_4 G) b4_10 (b10_11 G) (b11_8 G b8_11) (b8_0 G b0_8))
                                              · rcases e37 G with r4_7|b4_7
                                                · exact Or.inl (fast9 57816174231585 0 1 11 10 8 7 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_8 G r8_10) (r8_7 G r7_8) (r7_4 G r4_7) (r4_5 G) r5_9 (r9_0 G r0_9))
                                                · exact Or.inr (fast10 92361281976865 0 1 3 10 11 5 4 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_7 (b7_6 G) (b6_2 G b2_6) (b2_0 G b0_2))
                                            · rcases e46 G with r5_10|b5_10
                                              · exact Or.inl (fast9 59994121961505 0 1 11 4 5 10 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_4 G r4_11) (r4_5 G) r5_10 (r10_7 G r7_10) (r7_6 G) r6_9 (r9_0 G r0_9))
                                              · rcases e57 G with r8_11|b8_11
                                                · rcases e16 G with r1_8|b1_8
                                                  · exact Or.inl (fast9 111683117187105 0 1 8 7 10 11 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_7 G r7_8) r7_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) r5_9 (r9_0 G r0_9))
                                                  · exact Or.inr (fast10 6887675809825 0 1 8 9 3 10 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_3 G b3_9) b3_10 (b10_5 G b5_10) (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
                                                · exact Or.inr (fast10 167168808727585 0 1 3 2 6 4 5 10 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_6 (b6_4 G b4_6) (b4_5 G) b5_10 (b10_11 G) (b11_8 G b8_11) (b8_0 G b0_8))
                                        · exact Or.inr (fast10 372205975585 0 1 5 4 9 8 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_6 (b6_7 G) (b7_0 G b0_7))
                                    · rcases e57 G with r8_11|b8_11
                                      · rcases e38 G with r4_8|b4_8
                                        · rcases e24 G with r2_8|b2_8
                                          · exact Or.inl (fast9 167479938842880 2 8 4 5 9 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_8 (r8_4 G r4_8) (r4_5 G) r5_9 (r9_6 G r6_9) (r6_7 G) r7_10 (r10_11 G) (r11_2 G r2_11))
                                          · exact Or.inr (fast10 727580956705 0 1 5 4 3 7 6 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) b3_7 (b7_6 G) (b6_2 G b2_6) b2_8 (b8_9 G) (b9_0 G b0_9))
                                        · exact Or.inr (fast10 726444561505 0 7 6 2 3 1 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) (b3_1 G b1_3) b1_5 (b5_4 G) b4_8 (b8_9 G) (b9_0 G b0_9))
                                      · exact Or.inr (fast10 167168804419105 0 1 5 4 6 2 3 10 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_2 G b2_6) (b2_3 G) b3_10 (b10_11 G) (b11_8 G b8_11) (b8_0 G b0_8))
                                  · exact Or.inr (fast10 9457605309985 0 1 5 4 6 2 3 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_2 G b2_6) (b2_3 G) b3_10 (b10_9 G b9_10) (b9_8 G) (b8_0 G b0_8))
                            · exact Or.inr (fast10 517094021665 0 1 5 4 6 7 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                      · rcases e20 G with r2_4|b2_4
                        · exact Or.inl (fast9 167432407875840 2 4 5 9 6 7 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_4 (r4_5 G) r5_9 (r9_6 G r6_9) (r6_7 G) r7_8 r8_10 (r10_11 G) (r11_2 G r2_11))
                        · rcases e57 G with r8_11|b8_11
                          · rcases e58 G with r9_10|b9_10
                            · rcases e9 G with r0_11|b0_11
                              · rcases e35 G with r3_11|b3_11
                                · rcases e28 G with r3_4|b3_4
                                  · exact Or.inl (fast9 158709615632640 2 3 4 5 9 6 7 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 (r4_5 G) r5_9 (r9_6 G r6_9) (r6_7 G) r7_8 r8_11 (r11_2 G r2_11))
                                  · rcases e24 G with r2_8|b2_8
                                    · exact Or.inl (fast9 158563011954465 0 1 9 6 7 8 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) (r6_7 G) r7_8 (r8_2 G r2_8) (r2_3 G) r3_11 (r11_0 G r0_11))
                                    · exact Or.inr (fast10 7741229009185 0 1 5 4 6 7 10 3 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_3 G b3_10) (b3_2 G) b2_8 (b8_0 G b0_8))
                                · exact Or.inr (fast10 131943982458145 0 1 5 4 2 3 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
                              · exact Or.inr (fast10 185819733574945 0 1 5 3 2 4 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_3 G b3_5) (b3_2 G) b2_4 b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
                            · exact Or.inr (fast10 9459498038305 0 1 3 2 4 6 7 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_4 b4_6 (b6_7 G) b7_10 (b10_9 G b9_10) (b9_8 G) (b8_0 G b0_8))
                          · exact Or.inr (fast10 167170697147425 0 1 3 2 4 6 7 10 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_4 b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_8 G b8_11) (b8_0 G b0_8))
              · rcases e23 G with r2_7|b2_7
                · rcases e4 G with r0_6|b0_6
                  · exact Or.inl (fast9 94796521669665 0 1 9 2 11 10 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) r2_11 (r11_10 G) (r10_8 G r8_10) (r8_7 G r7_8) (r7_6 G) (r6_0 G r0_6))
                  · rcases e9 G with r0_11|b0_11
                    · rcases e28 G with r3_4|b3_4
                      · exact Or.inl (fast9 158537242670625 0 1 9 6 7 2 3 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_4 r4_11 (r11_0 G r0_11))
                      · rcases e24 G with r2_8|b2_8
                        · exact Or.inl (fast9 167363399910945 0 1 9 6 7 2 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) (r6_7 G) (r7_2 G r2_7) r2_8 r8_10 (r10_11 G) (r11_0 G r0_11))
                        · exact Or.inr (fast10 589575895585 0 1 3 7 6 4 5 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) (b8_2 G b2_8) (b2_0 G b0_2))
                    · exact Or.inr (fast10 186034197725185 0 8 9 5 4 6 7 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) (b7_3 G b3_7) b3_10 (b10_11 G) (b11_0 G b0_11))
                · exact Or.inr (fast10 662876664865 0 1 3 2 7 6 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) (b8_0 G b0_8))
          · rcases e26 G with r2_10|b2_10
            · rcases e33 G with r3_9|b3_9
              · rcases e47 G with r5_11|b5_11
                · rcases e2 G with r0_4|b0_4
                  · exact Or.inl (fast9 129948539503905 0 1 9 3 2 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) (r3_2 G) r2_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) (r4_0 G r0_4))
                  · rcases e37 G with r4_7|b4_7
                    · exact Or.inl (fast9 150840668463360 2 3 9 6 7 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_6 G r6_9) (r6_7 G) (r7_4 G r4_7) (r4_5 G) r5_11 (r11_10 G) (r10_2 G r2_10))
                    · rcases e43 G with r5_7|b5_7
                      · exact Or.inl (fast9 150840667480320 2 3 9 6 7 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_6 G r6_9) (r6_7 G) (r7_5 G r5_7) (r5_4 G) r4_11 (r11_10 G) (r10_2 G r2_10))
                      · rcases e10 G with r1_2|b1_2
                        · rcases e5 G with r0_7|b0_7
                          · exact Or.inl (fast9 148805852873505 0 1 2 3 9 8 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_9 (r9_8 G) r8_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
                          · rcases e39 G with r4_9|b4_9
                            · rcases e4 G with r0_6|b0_6
                              · exact Or.inl (fast9 123491198583585 0 1 2 3 9 4 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_9 (r9_4 G r4_9) r4_11 (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
                              · rcases e42 G with r5_6|b5_6
                                · exact Or.inl (fast9 158606823862800 1 2 3 9 4 5 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_9 (r9_4 G r4_9) (r4_5 G) r5_6 (r6_7 G) r7_11 (r11_1 G r1_11))
                                · rcases e8 G with r0_10|b0_10
                                  · exact Or.inl (fast9 150976698139425 0 1 2 3 9 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_9 (r9_4 G r4_9) (r4_5 G) r5_11 (r11_10 G) (r10_0 G r0_10))
                                  · rcases e20 G with r2_4|b2_4
                                    · exact Or.inl (fast9 80781191020800 2 4 5 11 7 6 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_4 (r4_5 G) r5_11 (r11_7 G r7_11) (r7_6 G) r6_9 (r9_8 G) r8_10 (r10_2 G r2_10))
                                    · rcases e9 G with r0_11|b0_11
                                      · exact Or.inl (fast9 163161521455905 0 1 2 10 8 9 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_10 (r10_8 G r8_10) (r8_9 G) (r9_4 G r4_9) (r4_5 G) r5_11 (r11_0 G r0_11))
                                      · exact Or.inr (fast10 185818877953825 0 1 5 6 7 4 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_6 (b6_7 G) (b7_4 G b4_7) (b4_2 G b2_4) (b2_3 G) b3_10 (b10_11 G) (b11_0 G b0_11))
                            · rcases e14 G with r1_6|b1_6
                              · exact Or.inl (fast9 130041023312400 1 2 3 9 8 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_9 (r9_8 G) r8_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_1 G r1_6))
                              · exact Or.inr (fast10 434924657185 0 1 6 7 8 9 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
                        · rcases e58 G with r9_10|b9_10
                          · rcases e57 G with r8_11|b8_11
                            · rcases e7 G with r0_9|b0_9
                              · rcases e28 G with r3_4|b3_4
                                · exact Or.inl (fast9 61125974840865 0 1 11 4 3 2 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_4 G r4_11) (r4_3 G r3_4) (r3_2 G) r2_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                                · rcases e45 G with r5_9|b5_9
                                  · rcases e30 G with r3_6|b3_6
                                    · exact Or.inl (fast9 62192284100385 0 1 11 7 6 3 2 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_7 G r7_11) (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_10 (r10_9 G r9_10) (r9_0 G r0_9))
                                    · rcases e11 G with r1_3|b1_3
                                      · exact Or.inl (fast9 111669158556705 0 1 3 2 10 11 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) r5_9 (r9_0 G r0_9))
                                      · rcases e51 G with r6_11|b6_11
                                        · rcases e5 G with r0_7|b0_7
                                          · exact Or.inl (fast9 129951080662305 0 1 9 3 2 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) (r3_2 G) r2_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_0 G r0_7))
                                          · rcases e39 G with r4_9|b4_9
                                            · rcases e23 G with r2_7|b2_7
                                              · exact Or.inl (fast9 61127383844385 0 1 11 6 7 2 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_6 G r6_11) (r6_7 G) (r7_2 G r2_7) r2_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                                              · rcases e53 G with r7_9|b7_9
                                                · rcases e9 G with r0_11|b0_11
                                                  · rcases e12 G with r1_4|b1_4
                                                    · exact Or.inl (fast9 167469369222945 0 1 4 5 9 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_9 (r9_3 G r3_9) (r3_2 G) r2_10 (r10_11 G) (r11_0 G r0_11))
                                                    · rcases e15 G with r1_7|b1_7
                                                      · exact Or.inl (fast9 167470237247265 0 1 7 6 9 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_9 (r9_3 G r3_9) (r3_2 G) r2_10 (r10_11 G) (r11_0 G r0_11))
                                                      · rcases e35 G with r3_11|b3_11
                                                        · rcases e42 G with r5_6|b5_6
                                                          · exact Or.inl (fast9 150841236660480 2 3 9 4 5 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_4 G r4_9) (r4_5 G) r5_6 (r6_7 G) r7_11 (r11_10 G) (r10_2 G r2_10))
                                                          · rcases e4 G with r0_6|b0_6
                                                            · exact Or.inl (fast9 129950829004065 0 1 9 3 2 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) (r3_2 G) r2_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
                                                            · rcases e14 G with r1_6|b1_6
                                                              · exact Or.inl (fast9 167470488905505 0 1 6 7 9 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_9 (r9_3 G r3_9) (r3_2 G) r2_10 (r10_11 G) (r11_0 G r0_11))
                                                              · rcases e40 G with r4_10|b4_10
                                                                · exact Or.inl (fast9 165132911461665 0 1 9 3 2 10 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) (r3_2 G) r2_10 (r10_4 G r4_10) (r4_5 G) r5_11 (r11_0 G r0_11))
                                                                · exact Or.inr (fast10 5543065699105 0 1 2 3 10 4 5 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_10 (b10_4 G b4_10) (b4_5 G) b5_6 (b6_7 G) b7_8 (b8_0 G b0_8))
                                                        · rcases e46 G with r5_10|b5_10
                                                          · exact Or.inl (fast9 165132910478625 0 1 9 3 2 10 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) (r3_2 G) r2_10 (r10_5 G r5_10) (r5_4 G) r4_11 (r11_0 G r0_11))
                                                          · exact Or.inr (fast10 5543064716065 0 1 2 3 10 5 4 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_10 (b10_5 G b5_10) (b5_4 G) b4_6 (b6_7 G) b7_8 (b8_0 G b0_8))
                                                  · exact Or.inr (fast10 185818630488865 0 1 2 7 6 4 5 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) b3_10 (b10_11 G) (b11_0 G b0_11))
                                                · exact Or.inr (fast10 663695541025 0 1 2 3 5 4 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 (b5_4 G) b4_6 (b6_7 G) b7_9 (b9_8 G) (b8_0 G b0_8))
                                            · exact Or.inr (fast10 663158801185 0 1 2 3 5 7 6 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 b5_7 (b7_6 G) (b6_4 G b4_6) b4_9 (b9_8 G) (b8_0 G b0_8))
                                        · exact Or.inr (fast10 111052950422305 0 1 2 3 10 11 6 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_4 G b4_7) (b4_5 G) (b5_0 G b0_5))
                                  · exact Or.inr (fast10 663413408545 0 1 2 3 4 6 7 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 b4_6 (b6_7 G) (b7_5 G b5_7) b5_9 (b9_8 G) (b8_0 G b0_8))
                              · exact Or.inr (fast10 728120050465 0 1 2 3 5 4 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 (b5_4 G) b4_6 (b6_7 G) b7_8 (b8_9 G) (b9_0 G b0_9))
                            · exact Or.inr (fast10 111082897752865 0 1 2 3 10 11 8 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_10 (b10_11 G) (b11_8 G b8_11) (b8_7 G b7_8) (b7_4 G b4_7) (b4_5 G) (b5_0 G b0_5))
                          · exact Or.inr (fast10 5942098346785 0 1 2 3 10 9 8 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_10 (b10_9 G b9_10) (b9_8 G) (b8_7 G b7_8) (b7_4 G b4_7) (b4_5 G) (b5_0 G b0_5))
                · exact Or.inr (fast10 92404483305985 0 2 3 10 11 5 4 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_6 (b6_7 G) b7_8 (b8_0 G b0_8))
              · exact Or.inr (fast10 581518531105 0 1 5 4 6 7 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
            · rcases e58 G with r9_10|b9_10
              · rcases e57 G with r8_11|b8_11
                · rcases e18 G with r1_10|b1_10
                  · rcases e9 G with r0_11|b0_11
                    · rcases e47 G with r5_11|b5_11
                      · rcases e28 G with r3_4|b3_4
                        · exact Or.inl (fast9 161988987090465 0 1 10 8 9 2 3 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_4 r4_11 (r11_0 G r0_11))
                        · rcases e30 G with r3_6|b3_6
                          · exact Or.inl (fast9 161989087229985 0 1 10 8 9 6 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_9 G) (r9_6 G r6_9) (r6_3 G r3_6) (r3_2 G) r2_11 (r11_0 G r0_11))
                          · rcases e45 G with r5_9|b5_9
                            · rcases e2 G with r0_4|b0_4
                              · exact Or.inl (fast9 126804623427105 0 1 10 8 9 2 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9) r2_11 (r11_5 G r5_11) (r5_4 G) (r4_0 G r0_4))
                              · rcases e51 G with r6_11|b6_11
                                · rcases e5 G with r0_7|b0_7
                                  · exact Or.inl (fast9 126807164585505 0 1 10 8 9 2 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9) r2_11 (r11_6 G r6_11) (r6_7 G) (r7_0 G r0_7))
                                  · rcases e37 G with r4_7|b4_7
                                    · exact Or.inl (fast9 161991140769825 0 1 10 8 9 5 4 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_7 r7_11 (r11_0 G r0_11))
                                    · rcases e11 G with r1_3|b1_3
                                      · exact Or.inl (fast9 80779751531280 1 3 2 11 4 5 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_11 (r11_4 G r4_11) (r4_5 G) r5_9 (r9_8 G) r8_10 (r10_1 G r1_10))
                                      · rcases e50 G with r6_10|b6_10
                                        · rcases e43 G with r5_7|b5_7
                                          · exact Or.inl (fast9 164052558938145 0 1 9 8 10 6 7 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_6 G r6_10) (r6_7 G) (r7_5 G r5_7) r5_11 (r11_0 G r0_11))
                                          · rcases e53 G with r7_9|b7_9
                                            · exact Or.inl (fast9 162041943293985 0 1 10 6 7 9 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_6 G r6_10) (r6_7 G) r7_9 (r9_5 G r5_9) (r5_4 G) r4_11 (r11_0 G r0_11))
                                            · exact Or.inr (fast10 663695536705 0 2 3 1 5 4 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) (b3_1 G b1_3) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_9 (b9_8 G) (b8_0 G b0_8))
                                        · exact Or.inr (fast10 7742084634145 0 1 5 4 3 2 10 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_10 (b10_6 G b6_10) (b6_7 G) b7_8 (b8_0 G b0_8))
                                · exact Or.inr (fast10 129787875050785 0 1 5 3 2 10 11 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_3 G b3_5) (b3_2 G) b2_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) b7_8 (b8_0 G b0_8))
                            · exact Or.inr (fast10 298084506145 0 1 5 9 8 7 6 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
                      · exact Or.inr (fast10 92404483305985 0 2 3 10 11 5 4 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_6 (b6_7 G) b7_8 (b8_0 G b0_8))
                    · exact Or.inr (fast10 185819163031585 0 1 5 4 6 7 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_10 (b10_11 G) (b11_0 G b0_11))
                  · exact Or.inr (fast10 3344041464865 0 1 10 2 3 5 4 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_2 G b2_10) (b2_3 G) b3_5 (b5_4 G) b4_6 (b6_7 G) b7_8 (b8_0 G b0_8))
                · exact Or.inr (fast10 167170415030305 0 1 5 4 6 7 3 10 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) (b7_3 G b3_7) b3_10 (b10_11 G) (b11_8 G b8_11) (b8_0 G b0_8))
              · exact Or.inr (fast10 9459215921185 0 1 5 4 6 7 3 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) (b7_3 G b3_7) b3_10 (b10_9 G b9_10) (b9_8 G) (b8_0 G b0_8))
    · rcases e21 G with r2_5|b2_5
      · rcases e39 G with r4_9|b4_9
        · rcases e23 G with r2_7|b2_7
          · exact Or.inl (fast9 76375660888320 2 5 4 11 10 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_5 (r5_4 G) r4_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_2 G r2_7))
          · exact Or.inr (fast10 57176629007905 0 1 11 10 3 2 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
        · exact Or.inr (fast10 57837758205985 0 1 11 10 3 7 6 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_3 G b3_10) b3_7 (b7_6 G) (b6_4 G b4_6) b4_9 (b9_8 G) (b8_0 G b0_8))
      · exact Or.inr (fast10 57176342682145 0 1 11 10 3 7 6 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_3 G b3_10) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) (b2_0 G b0_2))

theorem b910_765 (b0_2 : G.blue 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (b1_5 : G.blue 1 5) (b3_7 : G.blue 3 7) (r9_11 : G.red 9 11) (b0_8 : G.blue 0 8) (r2_9 : G.red 2 9) (r1_9 : G.red 1 9) (r4_11 : G.red 4 11) (b3_10 : G.blue 3 10) (r7_11 : G.red 7 11) (b6_9 : G.blue 6 9) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e46 G with r5_10|b5_10
  · rcases e38 G with r4_8|b4_8
    · rcases e47 G with r5_11|b5_11
      · rcases e30 G with r3_6|b3_6
        · exact Or.inl (fast9 88614896083200 2 3 6 7 11 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_7 G) r7_11 (r11_5 G r5_11) (r5_4 G) r4_8 (r8_9 G) (r9_2 G r2_9))
        · rcases e19 G with r1_11|b1_11
          · rcases e1 G with r0_3|b0_3
            · exact Or.inl (fast9 53283368835105 0 1 11 5 4 8 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_5 G r5_11) (r5_4 G) r4_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) (r3_0 G r0_3))
            · rcases e22 G with r2_6|b2_6
              · exact Or.inl (fast9 78719006081280 2 6 7 11 4 5 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_6 (r6_7 G) r7_11 (r11_4 G r4_11) (r4_5 G) r5_10 (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9))
              · rcases e37 G with r4_7|b4_7
                · rcases e4 G with r0_6|b0_6
                  · exact Or.inl (fast9 123370945708065 0 1 9 8 4 5 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) r5_11 (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
                  · rcases e5 G with r0_7|b0_7
                    · exact Or.inl (fast9 148659830587425 0 1 9 8 4 5 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) r5_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
                    · rcases e20 G with r2_4|b2_4
                      · rcases e11 G with r1_3|b1_3
                        · exact Or.inl (fast9 165506570265360 1 3 2 4 5 10 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_4 (r4_5 G) r5_10 (r10_8 G r8_10) (r8_9 G) r9_11 (r11_1 G r1_11))
                        · rcases e53 G with r7_9|b7_9
                          · rcases e14 G with r1_6|b1_6
                            · exact Or.inl (fast9 167568988177680 1 6 7 4 2 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 (r6_7 G) (r7_4 G r4_7) (r4_2 G r2_4) r2_9 (r9_8 G) r8_10 (r10_11 G) (r11_1 G r1_11))
                            · rcases e29 G with r3_5|b3_5
                              · exact Or.inl (fast9 167293276799760 1 9 2 3 5 4 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_9 (r9_2 G r2_9) (r2_3 G) r3_5 (r5_4 G) r4_8 r8_10 (r10_11 G) (r11_1 G r1_11))
                              · rcases e57 G with r8_11|b8_11
                                · rcases e8 G with r0_10|b0_10
                                  · exact Or.inl (fast9 98081492631585 0 1 9 8 11 7 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_11 (r11_7 G r7_11) (r7_4 G r4_7) (r4_5 G) r5_10 (r10_0 G r0_10))
                                  · rcases e35 G with r3_11|b3_11
                                    · exact Or.inl (fast9 162878050436880 1 9 8 10 5 4 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_9 (r9_8 G) r8_10 (r10_5 G r5_10) (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_11 (r11_1 G r1_11))
                                    · rcases e32 G with r3_8|b3_8
                                      · exact Or.inl (fast9 167284688962320 1 9 2 3 8 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_9 (r9_2 G r2_9) (r2_3 G) r3_8 (r8_4 G r4_8) (r4_5 G) r5_10 (r10_11 G) (r11_1 G r1_11))
                                      · exact Or.inr (fast10 169767259635745 0 1 5 4 6 9 8 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 b6_9 (b9_8 G) (b8_3 G b3_8) b3_11 (b11_10 G) (b10_0 G b0_10))
                                · exact Or.inr (fast10 111633333501985 0 1 5 3 10 11 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_3 G b3_5) b3_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
                          · exact Or.inr (fast10 663659771425 0 1 5 4 6 2 3 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_2 G b2_6) (b2_3 G) b3_7 b7_9 (b9_8 G) (b8_0 G b0_8))
                      · exact Or.inr (fast10 663441663265 0 1 5 4 2 3 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_7 (b7_6 G) b6_9 (b9_8 G) (b8_0 G b0_8))
                · exact Or.inr (fast10 662904792865 0 1 5 4 7 3 2 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_7 (b7_3 G b3_7) (b3_2 G) b2_6 b6_9 (b9_8 G) (b8_0 G b0_8))
          · rcases e20 G with r2_4|b2_4
            · rcases e24 G with r2_8|b2_8
              · rcases e5 G with r0_7|b0_7
                · exact Or.inl (fast9 148642650719265 0 1 9 2 4 5 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) r2_4 (r4_5 G) r5_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
                · exact Or.inr (fast10 92361819959905 0 2 3 10 11 1 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_10 (b10_11 G) (b11_1 G b1_11) b1_5 (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
              · exact Or.inr (fast10 57764743240225 0 1 11 10 3 7 6 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_3 G b3_10) b3_7 (b7_6 G) b6_9 (b9_8 G) (b8_2 G b2_8) (b2_0 G b0_2))
            · exact Or.inr (fast10 663441663265 0 1 5 4 2 3 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_7 (b7_6 G) b6_9 (b9_8 G) (b8_0 G b0_8))
      · exact Or.inr (fast10 76529743716385 0 1 5 11 10 3 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_11 (b11_10 G) (b10_3 G b3_10) b3_7 (b7_6 G) b6_9 (b9_8 G) (b8_0 G b0_8))
    · exact Or.inr (fast10 436060068385 0 1 5 4 8 9 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
  · rcases e10 G with r1_2|b1_2
    · rcases e37 G with r4_7|b4_7
      · rcases e35 G with r3_11|b3_11
        · rcases e47 G with r5_11|b5_11
          · rcases e4 G with r0_6|b0_6
            · exact Or.inl (fast9 87963235468065 0 1 2 3 11 5 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_11 (r11_5 G r5_11) (r5_4 G) r4_7 (r7_6 G) (r6_0 G r0_6))
            · rcases e38 G with r4_8|b4_8
              · rcases e3 G with r0_5|b0_5
                · exact Or.inl (fast9 88403321832225 0 1 2 3 11 9 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_11 (r11_9 G r9_11) (r9_8 G) (r8_4 G r4_8) (r4_5 G) (r5_0 G r0_5))
                · rcases e5 G with r0_7|b0_7
                  · exact Or.inl (fast9 88405728314145 0 1 2 3 11 9 8 4 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_11 (r11_9 G r9_11) (r9_8 G) (r8_4 G r4_8) r4_7 (r7_0 G r0_7))
                  · rcases e14 G with r1_6|b1_6
                    · exact Or.inl (fast9 70740410315280 1 2 3 11 9 8 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_11 (r11_9 G r9_11) (r9_8 G) (r8_4 G r4_8) r4_7 (r7_6 G) (r6_1 G r1_6))
                    · rcases e30 G with r3_6|b3_6
                      · exact Or.inl (fast9 141357380678160 1 2 3 6 7 4 5 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_6 (r6_7 G) (r7_4 G r4_7) (r4_5 G) r5_11 (r11_9 G r9_11) (r9_1 G r1_9))
                      · rcases e26 G with r2_10|b2_10
                        · rcases e53 G with r7_9|b7_9
                          · exact Or.inl (fast9 63189174001920 2 3 11 5 4 7 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_5 G r5_11) (r5_4 G) r4_7 r7_9 (r9_8 G) r8_10 (r10_2 G r2_10))
                          · exact Or.inr (fast10 5061742047745 0 2 3 10 5 4 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_10 (b10_5 G b5_10) (b5_4 G) b4_6 (b6_7 G) b7_9 (b9_8 G) (b8_0 G b0_8))
                        · exact Or.inr (fast10 5061487912225 0 1 5 10 2 3 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_10 (b10_2 G b2_10) (b2_3 G) b3_7 (b7_6 G) b6_9 (b9_8 G) (b8_0 G b0_8))
              · exact Or.inr (fast10 436060068385 0 1 5 4 8 9 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
          · exact Or.inr (fast10 76529743716385 0 1 5 11 10 3 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_11 (b11_10 G) (b10_3 G b3_10) b3_7 (b7_6 G) b6_9 (b9_8 G) (b8_0 G b0_8))
        · exact Or.inr (fast10 93022418133025 0 1 5 10 11 3 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_10 (b10_11 G) (b11_3 G b3_11) b3_7 (b7_6 G) b6_9 (b9_8 G) (b8_0 G b0_8))
      · exact Or.inr (fast10 5061490389505 0 2 3 10 5 4 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_10 (b10_5 G b5_10) (b5_4 G) b4_7 (b7_6 G) b6_9 (b9_8 G) (b8_0 G b0_8))
    · exact Or.inr (fast10 6159124087585 0 1 2 3 10 5 4 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_10 (b10_5 G b5_10) (b5_4 G) b4_6 b6_9 (b9_8 G) (b8_0 G b0_8))

theorem b910_766 (b0_2 : G.blue 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (b1_5 : G.blue 1 5) (b3_7 : G.blue 3 7) (r9_11 : G.red 9 11) (b0_8 : G.blue 0 8) (r2_9 : G.red 2 9) (r1_9 : G.red 1 9) (b4_11 : G.blue 4 11) (r6_10 : G.red 6 10) (r5_10 : G.red 5 10) (r3_10 : G.red 3 10) (r7_9 : G.red 7 9) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e2 G with r0_4|b0_4
  · rcases e14 G with r1_6|b1_6
    · exact Or.inl (fast9 8067081633825 0 1 6 7 9 8 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_9 (r9_8 G) r8_10 (r10_5 G r5_10) (r5_4 G) (r4_0 G r0_4))
    · rcases e21 G with r2_5|b2_5
      · exact Or.inl (fast9 5720905443105 0 1 9 8 10 3 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_3 G r3_10) (r3_2 G) r2_5 (r5_4 G) (r4_0 G r0_4))
      · rcases e57 G with r8_11|b8_11
        · rcases e8 G with r0_10|b0_10
          · rcases e42 G with r5_6|b5_6
            · exact Or.inl (fast9 6803354637345 0 1 9 2 3 10 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) (r2_3 G) r3_10 (r10_6 G r6_10) (r6_5 G r5_6) (r5_4 G) (r4_0 G r0_4))
            · rcases e39 G with r4_9|b4_9
              · rcases e29 G with r3_5|b3_5
                · exact Or.inl (fast9 6804394831905 0 1 9 7 6 10 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_7 G r7_9) (r7_6 G) r6_10 (r10_3 G r3_10) r3_5 (r5_4 G) (r4_0 G r0_4))
                · rcases e15 G with r1_7|b1_7
                  · exact Or.inl (fast9 6048186984225 0 1 7 6 10 3 2 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_10 (r10_3 G r3_10) (r3_2 G) r2_9 (r9_4 G r4_9) (r4_0 G r0_4))
                  · rcases e24 G with r2_8|b2_8
                    · exact Or.inl (fast9 113477339907105 0 1 9 2 8 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) r2_8 r8_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) (r4_0 G r0_4))
                    · rcases e51 G with r6_11|b6_11
                      · exact Or.inl (fast9 113457022697505 0 1 9 7 6 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_7 G r7_9) (r7_6 G) r6_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) (r4_0 G r0_4))
                      · exact Or.inr (fast10 88005863049505 0 1 5 4 11 6 7 3 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_6 G b6_11) (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_8 (b8_0 G b0_8))
              · exact Or.inr (fast10 663156708385 0 1 5 2 3 7 6 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_2 G b2_5) (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) b4_9 (b9_8 G) (b8_0 G b0_8))
          · exact Or.inr (fast10 169326522422305 0 1 5 2 3 7 6 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_2 G b2_5) (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) b4_11 (b11_10 G) (b10_0 G b0_10))
        · exact Or.inr (fast10 158373756032545 0 1 6 7 3 2 5 4 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_5 (b5_4 G) b4_11 (b11_8 G b8_11) (b8_0 G b0_8))
  · rcases e24 G with r2_8|b2_8
    · rcases e5 G with r0_7|b0_7
      · exact Or.inl (fast9 7922469856545 0 1 9 8 2 3 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) r3_10 (r10_6 G r6_10) (r6_7 G) (r7_0 G r0_7))
      · rcases e28 G with r3_4|b3_4
        · exact Or.inl (fast9 6087952769280 2 3 4 5 10 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 (r4_5 G) r5_10 (r10_6 G r6_10) (r6_7 G) r7_9 (r9_8 G) (r8_2 G r2_8))
        · rcases e51 G with r6_11|b6_11
          · rcases e1 G with r0_3|b0_3
            · exact Or.inl (fast9 6834450634785 0 1 9 7 6 10 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_7 G r7_9) (r7_6 G) r6_10 (r10_8 G r8_10) (r8_2 G r2_8) (r2_3 G) (r3_0 G r0_3))
            · rcases e37 G with r4_7|b4_7
              · exact Or.inl (fast9 144656231112960 2 3 10 5 4 7 6 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_5 G r5_10) (r5_4 G) r4_7 (r7_6 G) r6_11 (r11_9 G r9_11) (r9_2 G r2_9))
              · rcases e16 G with r1_8|b1_8
                · exact Or.inl (fast9 111680004571920 1 8 2 3 10 11 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_8 (r8_2 G r2_8) (r2_3 G) r3_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) r7_9 (r9_1 G r1_9))
                · rcases e58 G with r9_10|b9_10
                  · rcases e45 G with r5_9|b5_9
                    · rcases e20 G with r2_4|b2_4
                      · exact Or.inl (fast9 74150018883840 2 3 10 11 6 7 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) r7_9 (r9_5 G r5_9) (r5_4 G) (r4_2 G r2_4))
                      · rcases e49 G with r6_9|b6_9
                        · rcases e38 G with r4_8|b4_8
                          · exact Or.inl (fast9 3750923608320 2 3 10 6 7 9 5 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_6 G r6_10) (r6_7 G) r7_9 (r9_5 G r5_9) (r5_4 G) r4_8 (r8_2 G r2_8))
                          · rcases e7 G with r0_9|b0_9
                            · rcases e12 G with r1_4|b1_4
                              · exact Or.inl (fast9 6150397585185 0 1 4 5 10 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_10 (r10_3 G r3_10) (r3_2 G) r2_8 (r8_9 G) (r9_0 G r0_9))
                              · rcases e15 G with r1_7|b1_7
                                · exact Or.inl (fast9 6151265609505 0 1 7 6 10 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_10 (r10_3 G r3_10) (r3_2 G) r2_8 (r8_9 G) (r9_0 G r0_9))
                                · rcases e42 G with r5_6|b5_6
                                  · rcases e11 G with r1_3|b1_3
                                    · exact Or.inl (fast9 7239284831265 0 1 3 2 8 10 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_8 r8_10 (r10_6 G r6_10) (r6_7 G) r7_9 (r9_0 G r0_9))
                                    · rcases e47 G with r5_11|b5_11
                                      · exact Or.inl (fast9 91849859539200 2 3 10 5 11 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_5 G r5_10) r5_11 (r11_6 G r6_11) (r6_7 G) r7_9 (r9_8 G) (r8_2 G r2_8))
                                      · rcases e26 G with r2_10|b2_10
                                        · rcases e54 G with r7_10|b7_10
                                          · rcases e8 G with r0_10|b0_10
                                            · rcases e10 G with r1_2|b1_2
                                              · exact Or.inl (fast9 6118304662305 0 1 2 3 10 5 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_10 (r10_5 G r5_10) r5_6 (r6_7 G) r7_9 (r9_0 G r0_9))
                                              · rcases e29 G with r3_5|b3_5
                                                · exact Or.inl (fast9 10104034317345 0 1 9 2 3 5 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) (r2_3 G) r3_5 r5_6 (r6_7 G) r7_10 (r10_0 G r0_10))
                                                · rcases e40 G with r4_10|b4_10
                                                  · exact Or.inl (fast9 3888930627840 2 3 10 4 5 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_4 G r4_10) (r4_5 G) r5_6 (r6_7 G) r7_9 (r9_8 G) (r8_2 G r2_8))
                                                  · exact Or.inr (fast10 113252538794785 0 1 2 3 5 11 10 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 b5_11 (b11_10 G) (b10_4 G b4_10) b4_6 (b6_7 G) (b7_0 G b0_7))
                                            · exact Or.inr (fast10 169326242378305 0 2 3 1 7 6 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) (b3_1 G b1_3) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_11 (b11_10 G) (b10_0 G b0_10))
                                          · exact Or.inr (fast10 75868034083105 0 1 5 11 10 7 6 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) (b4_2 G b2_4) (b2_3 G) (b3_0 G b0_3))
                                        · exact Or.inr (fast10 111053517632545 0 1 3 2 10 11 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
                                  · rcases e33 G with r3_9|b3_9
                                    · rcases e39 G with r4_9|b4_9
                                      · rcases e57 G with r8_11|b8_11
                                        · rcases e43 G with r5_7|b5_7
                                          · exact Or.inl (fast9 9042639724800 2 3 9 4 5 7 6 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_4 G r4_9) (r4_5 G) r5_7 (r7_6 G) r6_10 (r10_8 G r8_10) (r8_2 G r2_8))
                                          · rcases e18 G with r1_10|b1_10
                                            · rcases e23 G with r2_7|b2_7
                                              · exact Or.inl (fast9 144656226600225 0 1 10 3 2 7 6 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_3 G r3_10) (r3_2 G) r2_7 (r7_6 G) r6_11 (r11_9 G r9_11) (r9_0 G r0_9))
                                              · rcases e54 G with r7_10|b7_10
                                                · rcases e11 G with r1_3|b1_3
                                                  · exact Or.inl (fast9 7237027771425 0 1 3 2 8 10 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_8 r8_10 (r10_5 G r5_10) (r5_4 G) r4_9 (r9_0 G r0_9))
                                                  · rcases e4 G with r0_6|b0_6
                                                    · exact Or.inl (fast9 113479629407265 0 1 9 2 8 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) r2_8 r8_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_0 G r0_6))
                                                    · rcases e26 G with r2_10|b2_10
                                                      · rcases e29 G with r3_5|b3_5
                                                        · exact Or.inl (fast9 3934197933345 0 1 10 8 2 3 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_2 G r2_8) (r2_3 G) r3_5 (r5_4 G) r4_9 (r9_0 G r0_9))
                                                        · rcases e8 G with r0_10|b0_10
                                                          · rcases e30 G with r3_6|b3_6
                                                            · exact Or.inl (fast9 150869383337505 0 1 9 6 3 2 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) (r6_3 G r3_6) (r3_2 G) r2_8 r8_11 (r11_10 G) (r10_0 G r0_10))
                                                            · rcases e14 G with r1_6|b1_6
                                                              · exact Or.inl (fast9 151007879235105 0 1 6 7 9 2 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_9 (r9_2 G r2_9) r2_8 r8_11 (r11_10 G) (r10_0 G r0_10))
                                                              · rcases e27 G with r2_11|b2_11
                                                                · exact Or.inl (fast9 115657144288545 0 1 9 3 2 11 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) (r3_2 G) r2_11 (r11_6 G r6_11) (r6_7 G) r7_10 (r10_0 G r0_10))
                                                                · rcases e40 G with r4_10|b4_10
                                                                  · rcases e52 G with r7_8|b7_8
                                                                    · exact Or.inl (fast9 150862454326305 0 1 9 2 8 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) r2_8 (r8_7 G r7_8) (r7_6 G) r6_11 (r11_10 G) (r10_0 G r0_10))
                                                                    · exact Or.inr (fast10 88006437778465 0 1 3 2 11 4 5 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_11 (b11_4 G b4_11) (b4_5 G) b5_6 (b6_7 G) b7_8 (b8_0 G b0_8))
                                                                  · exact Or.inr (fast10 94560844198945 0 1 3 2 11 10 4 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_6 (b6_7 G) (b7_0 G b0_7))
                                                          · exact Or.inr (fast10 169326241395745 0 1 3 2 7 6 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_11 (b11_10 G) (b10_0 G b0_10))
                                                      · exact Or.inr (fast10 111053518615585 0 1 3 2 10 11 4 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_6 (b6_7 G) (b7_0 G b0_7))
                                                · exact Or.inr (fast10 129743785077025 0 1 5 6 7 10 11 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_6 (b6_7 G) b7_10 (b10_11 G) (b11_4 G b4_11) (b4_2 G b2_4) (b2_3 G) (b3_0 G b0_3))
                                            · exact Or.inr (fast10 73669550643745 0 1 10 11 4 5 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
                                        · exact Or.inr (fast10 70383900662305 0 1 8 11 4 5 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 b8_11 (b11_4 G b4_11) (b4_5 G) b5_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
                                      · exact Or.inr (fast10 662837946145 0 1 5 6 7 3 2 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_4 b4_9 (b9_8 G) (b8_0 G b0_8))
                                    · exact Or.inr (fast10 662837823265 0 1 5 6 7 4 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_6 (b6_7 G) (b7_4 G b4_7) (b4_2 G b2_4) (b2_3 G) b3_9 (b9_8 G) (b8_0 G b0_8))
                            · exact Or.inr (fast10 727014847105 0 2 3 7 6 4 5 1 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_1 G b1_5) b1_8 (b8_9 G) (b9_0 G b0_9))
                        · exact Or.inr (fast10 663441663265 0 1 5 4 2 3 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_7 (b7_6 G) b6_9 (b9_8 G) (b8_0 G b0_8))
                    · exact Or.inr (fast10 290033408545 0 1 8 9 5 4 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
                  · exact Or.inr (fast10 111340987850785 0 1 8 9 10 11 4 6 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_10 (b10_11 G) (b11_4 G b4_11) b4_6 (b6_7 G) (b7_3 G b3_7) (b3_0 G b0_3))
          · rcases e16 G with r1_8|b1_8
            · rcases e33 G with r3_9|b3_9
              · rcases e4 G with r0_6|b0_6
                · exact Or.inl (fast9 132366748111905 0 1 8 2 3 9 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) (r2_3 G) r3_9 r9_11 (r11_10 G) (r10_6 G r6_10) (r6_0 G r0_6))
                · rcases e3 G with r0_5|b0_5
                  · exact Or.inl (fast9 132366606554145 0 1 8 2 3 9 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) (r2_3 G) r3_9 r9_11 (r11_10 G) (r10_5 G r5_10) (r5_0 G r0_5))
                  · rcases e26 G with r2_10|b2_10
                    · rcases e12 G with r1_4|b1_4
                      · exact Or.inl (fast9 92809951606800 1 4 5 10 11 9 3 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) r5_10 (r10_11 G) (r11_9 G r9_11) (r9_3 G r3_9) (r3_2 G) r2_8 (r8_1 G r1_8))
                      · rcases e58 G with r9_10|b9_10
                        · rcases e1 G with r0_3|b0_3
                          · exact Or.inl (fast9 7985787082785 0 1 8 9 7 6 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) r6_10 (r10_2 G r2_10) (r2_3 G) (r3_0 G r0_3))
                          · rcases e27 G with r2_11|b2_11
                            · rcases e9 G with r0_11|b0_11
                              · exact Or.inl (fast9 167483977761825 0 1 8 2 9 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) r2_9 (r9_7 G r7_9) (r7_6 G) r6_10 (r10_11 G) (r11_0 G r0_11))
                              · rcases e40 G with r4_10|b4_10
                                · rcases e42 G with r5_6|b5_6
                                  · exact Or.inl (fast9 9042070544640 2 3 9 7 6 5 4 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_7 G r7_9) (r7_6 G) (r6_5 G r5_6) (r5_4 G) r4_10 (r10_8 G r8_10) (r8_2 G r2_8))
                                  · rcases e45 G with r5_9|b5_9
                                    · rcases e37 G with r4_7|b4_7
                                      · exact Or.inl (fast9 9042638741760 2 3 9 5 4 7 6 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_5 G r5_9) (r5_4 G) r4_7 (r7_6 G) r6_10 (r10_8 G r8_10) (r8_2 G r2_8))
                                      · rcases e8 G with r0_10|b0_10
                                        · exact Or.inl (fast9 10320814298145 0 1 8 2 3 9 5 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) (r2_3 G) r3_9 (r9_5 G r5_9) (r5_4 G) r4_10 (r10_0 G r0_10))
                                        · rcases e10 G with r1_2|b1_2
                                          · rcases e21 G with r2_5|b2_5
                                            · exact Or.inl (fast9 6087951778320 1 2 5 4 10 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 r2_5 (r5_4 G) r4_10 (r10_6 G r6_10) (r6_7 G) r7_9 (r9_8 G) (r8_1 G r1_8))
                                            · exact Or.inr (fast10 169326808360225 0 1 4 5 2 3 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_7 (b7_6 G) b6_11 (b11_10 G) (b10_0 G b0_10))
                                          · exact Or.inr (fast10 169326274822945 0 1 2 3 7 4 5 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 (b7_4 G b4_7) (b4_5 G) b5_6 b6_11 (b11_10 G) (b10_0 G b0_10))
                                    · exact Or.inr (fast10 106215707718145 0 2 3 7 6 11 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_7 (b7_6 G) b6_11 (b11_4 G b4_11) (b4_5 G) b5_9 (b9_8 G) (b8_0 G b0_8))
                                · exact Or.inr (fast10 111052942776865 0 1 5 4 10 11 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
                            · rcases e8 G with r0_10|b0_10
                              · exact Or.inl (fast9 10322819699745 0 1 8 2 3 9 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) (r2_3 G) r3_9 (r9_7 G r7_9) (r7_6 G) r6_10 (r10_0 G r0_10))
                              · exact Or.inr (fast10 169326488614945 0 1 5 4 6 7 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_11 (b11_10 G) (b10_0 G b0_10))
                        · exact Or.inr (fast10 132604263350305 0 1 4 3 7 6 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_3 G b3_4) b3_7 (b7_6 G) b6_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_0 G b0_8))
                    · exact Or.inr (fast10 148436908529185 0 1 5 4 3 2 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
              · exact Or.inr (fast10 88624338337825 0 1 5 4 11 6 7 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_6 G b6_11) (b6_7 G) (b7_3 G b3_7) b3_9 (b9_8 G) (b8_0 G b0_8))
            · rcases e58 G with r9_10|b9_10
              · rcases e44 G with r5_8|b5_8
                · rcases e39 G with r4_9|b4_9
                  · exact Or.inl (fast9 3750924591360 2 3 10 6 7 9 4 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_6 G r6_10) (r6_7 G) r7_9 (r9_4 G r4_9) (r4_5 G) r5_8 (r8_2 G r2_8))
                  · exact Or.inr (fast10 105843144366625 0 1 8 9 4 11 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_4 G b4_9) b4_11 (b11_6 G b6_11) (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
                · exact Or.inr (fast10 105568270653985 0 1 8 5 4 11 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_5 G b5_8) (b5_4 G) b4_11 (b11_6 G b6_11) (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
              · exact Or.inr (fast10 111338555218465 0 1 8 9 10 11 6 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_10 (b10_11 G) (b11_6 G b6_11) (b6_4 G b4_6) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
    · rcases e51 G with r6_11|b6_11
      · rcases e18 G with r1_10|b1_10
        · rcases e5 G with r0_7|b0_7
          · exact Or.inl (fast9 129951080666145 0 1 9 2 3 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) (r2_3 G) r3_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_0 G r0_7))
          · rcases e28 G with r3_4|b3_4
            · exact Or.inl (fast9 111671419019520 2 3 4 5 10 11 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 (r4_5 G) r5_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) r7_9 (r9_2 G r2_9))
            · rcases e7 G with r0_9|b0_9
              · rcases e37 G with r4_7|b4_7
                · exact Or.inl (fast9 144656231104545 0 1 10 5 4 7 6 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_5 G r5_10) (r5_4 G) r4_7 (r7_6 G) r6_11 (r11_9 G r9_11) (r9_0 G r0_9))
                · rcases e12 G with r1_4|b1_4
                  · exact Or.inl (fast9 111671419011105 0 1 4 5 10 11 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) r7_9 (r9_0 G r0_9))
                  · rcases e58 G with r9_10|b9_10
                    · rcases e57 G with r8_11|b8_11
                      · rcases e1 G with r0_3|b0_3
                        · exact Or.inl (fast9 91766338394145 0 1 10 6 11 8 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_6 G r6_10) r6_11 (r11_8 G r8_11) (r8_9 G) (r9_2 G r2_9) (r2_3 G) (r3_0 G r0_3))
                        · rcases e49 G with r6_9|b6_9
                          · rcases e20 G with r2_4|b2_4
                            · rcases e43 G with r5_7|b5_7
                              · exact Or.inl (fast9 3919165408545 0 1 10 3 2 4 5 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_3 G r3_10) (r3_2 G) r2_4 (r4_5 G) r5_7 r7_9 (r9_0 G r0_9))
                              · rcases e45 G with r5_9|b5_9
                                · exact Or.inl (fast9 91766347342080 2 3 10 6 11 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_6 G r6_10) r6_11 (r11_8 G r8_11) (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_2 G r2_4))
                                · exact Or.inr (fast10 516811893025 0 1 4 6 7 5 9 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 (b6_7 G) (b7_5 G b5_7) b5_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) (b3_0 G b0_3))
                            · rcases e23 G with r2_7|b2_7
                              · exact Or.inl (fast9 144656226600225 0 1 10 3 2 7 6 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_3 G r3_10) (r3_2 G) r2_7 (r7_6 G) r6_11 (r11_9 G r9_11) (r9_0 G r0_9))
                              · rcases e48 G with r6_8|b6_8
                                · rcases e10 G with r1_2|b1_2
                                  · exact Or.inl (fast9 129295796159265 0 1 2 3 10 6 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_10 (r10_6 G r6_10) r6_11 (r11_8 G r8_11) (r8_9 G) (r9_0 G r0_9))
                                  · rcases e45 G with r5_9|b5_9
                                    · rcases e38 G with r4_8|b4_8
                                      · exact Or.inl (fast9 3945049423905 0 1 10 5 4 8 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_5 G r5_10) (r5_4 G) r4_8 (r8_6 G r6_8) (r6_7 G) r7_9 (r9_0 G r0_9))
                                      · rcases e43 G with r5_7|b5_7
                                        · exact Or.inl (fast9 127098119258145 0 1 10 5 7 6 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_5 G r5_10) r5_7 (r7_6 G) r6_11 (r11_8 G r8_11) (r8_9 G) (r9_0 G r0_9))
                                        · rcases e39 G with r4_9|b4_9
                                          · rcases e3 G with r0_5|b0_5
                                            · exact Or.inl (fast9 132174490632225 0 1 9 7 6 8 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_7 G r7_9) (r7_6 G) r6_8 r8_11 (r11_10 G) (r10_5 G r5_10) (r5_0 G r0_5))
                                            · rcases e15 G with r1_7|b1_7
                                              · exact Or.inl (fast9 7237892339745 0 1 7 6 8 10 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_8 r8_10 (r10_3 G r3_10) (r3_2 G) r2_9 (r9_0 G r0_9))
                                              · rcases e33 G with r3_9|b3_9
                                                · rcases e26 G with r2_10|b2_10
                                                  · rcases e54 G with r7_10|b7_10
                                                    · rcases e11 G with r1_3|b1_3
                                                      · exact Or.inl (fast9 129295796155425 0 1 3 2 10 6 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_10 (r10_6 G r6_10) r6_11 (r11_8 G r8_11) (r8_9 G) (r9_0 G r0_9))
                                                      · rcases e21 G with r2_5|b2_5
                                                        · exact Or.inl (fast9 132174490640640 2 3 9 7 6 8 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_7 G r7_9) (r7_6 G) r6_8 r8_11 (r11_10 G) (r10_5 G r5_10) (r5_2 G r2_5))
                                                        · rcases e29 G with r3_5|b3_5
                                                          · exact Or.inl (fast9 151006859239680 2 3 5 4 9 6 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_9 (r9_6 G r6_9) r6_8 r8_11 (r11_10 G) (r10_2 G r2_10))
                                                          · rcases e8 G with r0_10|b0_10
                                                            · rcases e19 G with r1_11|b1_11
                                                              · exact Or.inl (fast9 63085888964385 0 1 11 6 7 9 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_6 G r6_11) (r6_7 G) r7_9 (r9_2 G r2_9) (r2_3 G) r3_10 (r10_0 G r0_10))
                                                              · rcases e40 G with r4_10|b4_10
                                                                · rcases e47 G with r5_11|b5_11
                                                                  · exact Or.inl (fast9 115657149775905 0 1 9 4 5 11 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_4 G r4_9) (r4_5 G) r5_11 (r11_6 G r6_11) (r6_7 G) r7_10 (r10_0 G r0_10))
                                                                  · exact Or.inr (fast10 52821492074785 0 1 11 5 4 6 7 3 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_5 G b5_11) (b5_4 G) b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_8 (b8_0 G b0_8))
                                                                · exact Or.inr (fast10 57219440019745 0 1 11 10 4 5 7 3 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_7 (b7_3 G b3_7) (b3_2 G) b2_8 (b8_0 G b0_8))
                                                            · exact Or.inr (fast10 169326524515105 0 1 2 3 5 7 6 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 b5_7 (b7_6 G) (b6_4 G b4_6) b4_11 (b11_10 G) (b10_0 G b0_10))
                                                    · exact Or.inr (fast10 94602832152865 0 1 5 4 11 10 7 3 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_10 G) (b10_7 G b7_10) (b7_3 G b3_7) (b3_2 G) b2_8 (b8_0 G b0_8))
                                                  · exact Or.inr (fast10 131942556543265 0 1 5 7 6 4 11 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_7 (b7_6 G) (b6_4 G b4_6) b4_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) (b3_0 G b0_3))
                                                · exact Or.inr (fast10 371928285985 0 1 2 3 9 8 4 6 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_9 (b9_8 G) (b8_4 G b4_8) b4_6 (b6_7 G) (b7_5 G b5_7) (b5_0 G b0_5))
                                          · exact Or.inr (fast10 516557285665 0 1 5 7 6 4 9 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_7 (b7_6 G) (b6_4 G b4_6) b4_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) (b3_0 G b0_3))
                                    · exact Or.inr (fast10 662876668705 0 1 2 3 7 6 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) (b8_0 G b0_8))
                                · rcases e45 G with r5_9|b5_9
                                  · rcases e35 G with r3_11|b3_11
                                    · rcases e54 G with r7_10|b7_10
                                      · exact Or.inl (fast9 109471284099105 0 1 10 7 6 11 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_7 G r7_10) (r7_6 G) r6_11 (r11_3 G r3_11) (r3_2 G) r2_9 (r9_0 G r0_9))
                                      · exact Or.inr (fast10 75902390348065 0 1 4 11 10 7 6 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) b6_8 (b8_2 G b2_8) (b2_3 G) (b3_0 G b0_3))
                                    · exact Or.inr (fast10 88006181807905 0 1 5 4 11 3 2 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_3 G b3_11) (b3_2 G) b2_7 (b7_6 G) b6_8 (b8_0 G b0_8))
                                  · exact Or.inr (fast10 371636545825 0 1 4 5 9 8 6 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_2 G b2_7) (b2_3 G) (b3_0 G b0_3))
                          · exact Or.inr (fast10 582659364385 0 1 5 4 3 2 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
                      · rcases e30 G with r3_6|b3_6
                        · rcases e54 G with r7_10|b7_10
                          · rcases e10 G with r1_2|b1_2
                            · exact Or.inl (fast9 8351110939425 0 1 2 3 6 7 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_6 (r6_7 G) r7_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                            · rcases e40 G with r4_10|b4_10
                              · rcases e3 G with r0_5|b0_5
                                · exact Or.inl (fast9 9004240622625 0 1 9 2 3 6 7 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) (r2_3 G) r3_6 (r6_7 G) r7_10 (r10_5 G r5_10) (r5_0 G r0_5))
                                · rcases e45 G with r5_9|b5_9
                                  · rcases e20 G with r2_4|b2_4
                                    · exact Or.inl (fast9 3919275386145 0 1 10 4 2 3 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_4 G r4_10) (r4_2 G r2_4) (r2_3 G) r3_6 (r6_7 G) r7_9 (r9_0 G r0_9))
                                    · rcases e49 G with r6_9|b6_9
                                      · rcases e21 G with r2_5|b2_5
                                        · exact Or.inl (fast9 3917149926945 0 1 10 4 5 2 3 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_4 G r4_10) (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_6 r6_9 (r9_0 G r0_9))
                                        · rcases e48 G with r6_8|b6_8
                                          · rcases e8 G with r0_10|b0_10
                                            · rcases e27 G with r2_11|b2_11
                                              · exact Or.inl (fast9 150840409089825 0 1 9 7 6 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_7 G r7_9) (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_11 (r11_10 G) (r10_0 G r0_10))
                                              · exact Or.inr (fast10 158374322010145 0 1 5 4 6 7 3 2 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_11 (b11_8 G b8_11) (b8_0 G b0_8))
                                            · exact Or.inr (fast10 169360559925025 0 1 4 6 7 3 2 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_8 b8_11 (b11_10 G) (b10_0 G b0_10))
                                          · exact Or.inr (fast10 140769007059745 0 1 2 3 7 6 8 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 (b7_6 G) b6_8 b8_11 (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
                                      · exact Or.inr (fast10 106135772545825 0 1 2 3 4 11 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 b4_11 (b11_8 G b8_11) (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
                                  · exact Or.inr (fast10 662876668705 0 1 2 3 7 6 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) (b8_0 G b0_8))
                              · exact Or.inr (fast10 167170160411425 0 1 2 3 7 6 4 10 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) b4_10 (b10_11 G) (b11_8 G b8_11) (b8_0 G b0_8))
                          · exact Or.inr (fast10 150665845560865 0 1 5 4 3 2 8 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_8 b8_11 (b11_10 G) (b10_7 G b7_10) (b7_0 G b0_7))
                        · exact Or.inr (fast10 87989538817825 0 1 5 4 11 8 2 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_8 G b8_11) (b8_2 G b2_8) (b2_3 G) b3_6 (b6_7 G) (b7_0 G b0_7))
                    · exact Or.inr (fast10 76311368538145 0 1 4 11 10 9 8 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_7 (b7_0 G b0_7))
              · exact Or.inr (fast10 727547410465 0 1 5 4 6 7 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_8 (b8_9 G) (b9_0 G b0_9))
        · exact Or.inr (fast10 73712208808225 0 1 10 11 4 6 7 3 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_4 G b4_11) b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_8 (b8_0 G b0_8))
      · exact Or.inr (fast10 88005863049505 0 1 5 4 11 6 7 3 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_6 G b6_11) (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_8 (b8_0 G b0_8))

theorem b910_767 (b0_2 : G.blue 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (b1_5 : G.blue 1 5) (b3_7 : G.blue 3 7) (r9_11 : G.red 9 11) (b0_8 : G.blue 0 8) (r2_9 : G.red 2 9) (r1_9 : G.red 1 9) (b4_11 : G.blue 4 11) (r6_10 : G.red 6 10) (r5_10 : G.red 5 10) (r3_10 : G.red 3 10) (b7_9 : G.blue 7 9) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e27 G with r2_11|b2_11
  · rcases e32 G with r3_8|b3_8
    · rcases e2 G with r0_4|b0_4
      · exact Or.inl (fast9 7928518628385 0 1 9 2 3 8 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) (r2_3 G) r3_8 r8_10 (r10_5 G r5_10) (r5_4 G) (r4_0 G r0_4))
      · rcases e5 G with r0_7|b0_7
        · exact Or.inl (fast9 7931059786785 0 1 9 2 3 8 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) (r2_3 G) r3_8 r8_10 (r10_6 G r6_10) (r6_7 G) (r7_0 G r0_7))
        · rcases e22 G with r2_6|b2_6
          · rcases e37 G with r4_7|b4_7
            · exact Or.inl (fast9 7250749190400 2 6 7 4 5 10 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_6 (r6_7 G) (r7_4 G r4_7) (r4_5 G) r5_10 (r10_3 G r3_10) r3_8 (r8_9 G) (r9_2 G r2_9))
            · rcases e15 G with r1_7|b1_7
              · exact Or.inl (fast9 149078902068240 1 7 6 2 3 8 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_7 (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_8 r8_10 (r10_11 G) (r11_9 G r9_11) (r9_1 G r1_9))
              · rcases e4 G with r0_6|b0_6
                · exact Or.inl (fast9 132164884649505 0 1 9 8 3 2 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) r2_11 (r11_10 G) (r10_6 G r6_10) (r6_0 G r0_6))
                · rcases e29 G with r3_5|b3_5
                  · rcases e43 G with r5_7|b5_7
                    · exact Or.inl (fast9 165507725533440 2 3 5 7 6 10 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 r5_7 (r7_6 G) r6_10 (r10_8 G r8_10) (r8_9 G) r9_11 (r11_2 G r2_11))
                    · rcases e48 G with r6_8|b6_8
                      · rcases e12 G with r1_4|b1_4
                        · exact Or.inl (fast9 8349520381200 1 4 5 3 2 6 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_6 r6_10 (r10_8 G r8_10) (r8_9 G) (r9_1 G r1_9))
                        · rcases e3 G with r0_5|b0_5
                          · exact Or.inl (fast9 9019558221345 0 1 9 8 3 2 6 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) r2_6 r6_10 (r10_5 G r5_10) (r5_0 G r0_5))
                          · rcases e58 G with r9_10|b9_10
                            · rcases e55 G with r7_11|b7_11
                              · exact Or.inl (fast9 127979442151680 2 3 5 10 8 9 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 r5_10 (r10_8 G r8_10) (r8_9 G) r9_11 (r11_7 G r7_11) (r7_6 G) (r6_2 G r2_6))
                              · rcases e40 G with r4_10|b4_10
                                · exact Or.inl (fast9 164407157203200 2 3 5 4 10 6 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_10 (r10_6 G r6_10) r6_8 (r8_9 G) r9_11 (r11_2 G r2_11))
                                · rcases e51 G with r6_11|b6_11
                                  · rcases e39 G with r4_9|b4_9
                                    · exact Or.inl (fast9 167495255466240 2 3 5 4 9 8 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_9 (r9_8 G) (r8_6 G r6_8) r6_10 (r10_11 G) (r11_2 G r2_11))
                                    · rcases e10 G with r1_2|b1_2
                                      · exact Or.inl (fast9 111703631082000 1 2 3 5 10 11 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_5 r5_10 (r10_11 G) (r11_6 G r6_11) r6_8 (r8_9 G) (r9_1 G r1_9))
                                      · exact Or.inr (fast10 113912465343265 0 1 2 3 7 11 10 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 b7_11 (b11_10 G) (b10_4 G b4_10) b4_9 (b9_8 G) (b8_0 G b0_8))
                                  · exact Or.inr (fast10 111052942776865 0 1 5 4 10 11 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
                            · exact Or.inr (fast10 95041187256865 0 1 5 4 11 10 9 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_10 G) (b10_9 G b9_10) (b9_7 G b7_9) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
                      · exact Or.inr (fast10 509040957985 0 1 5 4 6 8 9 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 b6_8 (b8_9 G) (b9_7 G b7_9) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
                  · rcases e58 G with r9_10|b9_10
                    · rcases e8 G with r0_10|b0_10
                      · rcases e51 G with r6_11|b6_11
                        · exact Or.inl (fast9 150856548767265 0 1 9 8 3 2 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) r2_6 r6_11 (r11_10 G) (r10_0 G r0_10))
                        · exact Or.inr (fast10 106216810689025 0 2 3 5 4 11 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 (b5_4 G) b4_11 (b11_6 G b6_11) (b6_7 G) b7_9 (b9_8 G) (b8_0 G b0_8))
                      · rcases e14 G with r1_6|b1_6
                        · rcases e57 G with r8_11|b8_11
                          · rcases e44 G with r5_8|b5_8
                            · rcases e3 G with r0_5|b0_5
                              · exact Or.inl (fast9 9302958953505 0 1 6 2 3 8 9 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) (r2_3 G) r3_8 (r8_9 G) r9_10 (r10_5 G r5_10) (r5_0 G r0_5))
                              · rcases e12 G with r1_4|b1_4
                                · exact Or.inl (fast9 131958729496080 1 4 5 8 3 2 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) r5_8 (r8_3 G r3_8) (r3_2 G) r2_11 (r11_10 G) (r10_6 G r6_10) (r6_1 G r1_6))
                                · rcases e10 G with r1_2|b1_2
                                  · rcases e43 G with r5_7|b5_7
                                    · exact Or.inl (fast9 6960152850960 1 2 3 8 9 10 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_8 (r8_9 G) r9_10 (r10_5 G r5_10) r5_7 (r7_6 G) (r6_1 G r1_6))
                                    · rcases e55 G with r7_11|b7_11
                                      · exact Or.inl (fast9 129761855681040 1 2 3 8 5 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_8 (r8_5 G r5_8) r5_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_1 G r1_6))
                                      · rcases e20 G with r2_4|b2_4
                                        · exact Or.inl (fast9 132375342416400 1 2 4 5 8 9 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 r2_4 (r4_5 G) r5_8 (r8_9 G) r9_11 (r11_10 G) (r10_6 G r6_10) (r6_1 G r1_6))
                                        · exact Or.inr (fast10 663693444385 0 1 5 3 2 4 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_3 G b3_5) (b3_2 G) b2_4 b4_6 (b6_7 G) b7_9 (b9_8 G) (b8_0 G b0_8))
                                  · exact Or.inr (fast10 663695541025 0 1 2 3 5 4 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 (b5_4 G) b4_6 (b6_7 G) b7_9 (b9_8 G) (b8_0 G b0_8))
                            · exact Or.inr (fast10 169687299653665 0 1 5 8 9 7 6 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) b4_11 (b11_10 G) (b10_0 G b0_10))
                          · exact Or.inr (fast10 169841884659745 0 1 5 4 6 7 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_9 (b9_8 G) b8_11 (b11_10 G) (b10_0 G b0_10))
                        · exact Or.inr (fast10 169325956182625 0 2 3 7 6 1 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_7 (b7_6 G) (b6_1 G b1_6) b1_5 (b5_4 G) b4_11 (b11_10 G) (b10_0 G b0_10))
                    · exact Or.inr (fast10 95041187256865 0 1 5 4 11 10 9 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_10 G) (b10_9 G b9_10) (b9_7 G b7_9) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
          · exact Or.inr (fast10 663659771425 0 1 5 4 6 2 3 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_2 G b2_6) (b2_3 G) b3_7 b7_9 (b9_8 G) (b8_0 G b0_8))
    · exact Or.inr (fast10 517094021665 0 1 5 4 6 7 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
  · exact Or.inr (fast10 88624506107425 0 1 5 4 11 2 3 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_2 G b2_11) (b2_3 G) b3_7 b7_9 (b9_8 G) (b8_0 G b0_8))
end WildCycles.Offset
