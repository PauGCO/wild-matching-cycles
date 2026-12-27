import OffsetRules
set_option autoImplicit false
set_option maxHeartbeats 80000000
set_option maxRecDepth 8192
namespace WildCycles.Offset
variable (G : Game 12)

theorem b910_415 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (r8_10 : G.red 8 10) (r5_9 : G.red 5 9) (b7_11 : G.blue 7 11) (_b1_7 : G.blue 1 7) (r3_10 : G.red 3 10) (b2_7 : G.blue 2 7) (r4_8 : G.red 4 8) (_b1_2 : G.blue 1 2) (b2_6 : G.blue 2 6) (r3_8 : G.red 3 8) (r0_11 : G.red 0 11) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e14 G with r1_6|b1_6
  · exact Or.inl (fast9 167568204890145 0 1 6 4 5 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) r5_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
  · rcases e5 G with r0_7|b0_7
    · exact Or.inl (fast9 167568741761025 0 7 6 4 5 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
    · rcases e28 G with r3_4|b3_4
      · rcases e17 G with r1_9|b1_9
        · exact Or.inl (fast9 167361995169825 0 1 9 5 4 3 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_5 G r5_9) (r5_4 G) (r4_3 G r3_4) r3_8 r8_10 (r10_11 G) (r11_0 G r0_11))
        · rcases e13 G with r1_5|b1_5
          · exact Or.inl (fast9 167422123733025 0 1 5 9 8 4 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_8 G) (r8_4 G r4_8) (r4_3 G r3_4) r3_10 (r10_11 G) (r11_0 G r0_11))
          · rcases e35 G with r3_11|b3_11
            · rcases e12 G with r1_4|b1_4
              · exact Or.inl (fast9 167495139029025 0 1 4 5 9 8 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_9 (r9_8 G) (r8_3 G r3_8) r3_10 (r10_11 G) (r11_0 G r0_11))
              · rcases e46 G with r5_10|b5_10
                · rcases e33 G with r3_9|b3_9
                  · rcases e16 G with r1_8|b1_8
                    · exact Or.inl (fast9 167550974717985 0 1 8 4 5 9 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_4 G r4_8) (r4_5 G) r5_9 (r9_3 G r3_9) r3_10 (r10_11 G) (r11_0 G r0_11))
                    · rcases e11 G with r1_3|b1_3
                      · exact Or.inl (fast9 167568154570785 0 1 3 4 5 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_4 (r4_5 G) r5_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                      · rcases e4 G with r0_6|b0_6
                        · exact Or.inl (fast9 167495172583425 0 6 4 5 9 8 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_4 G r4_6) (r4_5 G) r5_9 (r9_8 G) (r8_3 G r3_8) r3_10 (r10_11 G) (r11_0 G r0_11))
                        · rcases e52 G with r7_8|b7_8
                          · exact Or.inl (fast9 167560690667520 3 4 6 7 8 9 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_4 r4_6 (r6_7 G) r7_8 (r8_9 G) (r9_5 G r5_9) r5_10 (r10_11 G) (r11_3 G r3_11))
                          · rcases e26 G with r2_10|b2_10
                            · rcases e47 G with r5_11|b5_11
                              · rcases e53 G with r7_9|b7_9
                                · exact Or.inl (fast9 151046826696960 2 3 4 6 7 9 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 r4_6 (r6_7 G) r7_9 (r9_5 G r5_9) r5_11 (r11_10 G) (r10_2 G r2_10))
                                · rcases e31 G with r3_7|b3_7
                                  · exact Or.inl (fast9 10411879768320 2 3 7 6 4 5 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_9 (r9_8 G) r8_10 (r10_2 G r2_10))
                                  · rcases e2 G with r0_4|b0_4
                                    · exact Or.inl (fast9 167422123468545 0 4 5 9 8 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) r5_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) r2_10 (r10_11 G) (r11_0 G r0_11))
                                    · rcases e48 G with r6_8|b6_8
                                      · exact Or.inl (fast9 151066959356160 2 3 4 6 8 9 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 r4_6 r6_8 (r8_9 G) (r9_5 G r5_9) r5_11 (r11_10 G) (r10_2 G r2_10))
                                      · exact Or.inr (fast10 507973874305 0 2 3 7 6 8 9 1 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_7 (b7_6 G) b6_8 (b8_9 G) (b9_1 G b1_9) b1_5 (b5_4 G) (b4_0 G b0_4))
                              · rcases e54 G with r7_10|b7_10
                                · exact Or.inl (fast9 10185638027520 2 3 8 9 5 4 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_6 (r6_7 G) r7_10 (r10_2 G r2_10))
                                · exact Or.inr (fast10 131943985656385 0 2 3 1 4 5 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) (b3_1 G b1_3) b1_4 (b4_5 G) b5_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
                            · rcases e39 G with r4_9|b4_9
                              · rcases e7 G with r0_9|b0_9
                                · rcases e30 G with r3_6|b3_6
                                  · exact Or.inl (fast9 167276182913025 0 9 8 3 6 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_9 (r9_8 G) (r8_3 G r3_8) r3_6 (r6_4 G r4_6) (r4_5 G) r5_10 (r10_11 G) (r11_0 G r0_11))
                                  · exact Or.inr (fast10 113474545948705 0 1 9 8 7 11 10 2 3 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_7 G b7_8) b7_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_6 (b6_0 G b0_6))
                                · exact Or.inr (fast10 76592990680705 0 6 7 11 10 2 3 1 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_6 (b6_7 G) b7_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) (b3_1 G b1_3) b1_8 (b8_9 G) (b9_0 G b0_9))
                              · exact Or.inr (fast10 151004342651425 0 1 5 4 9 8 7 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_8 G) (b8_7 G b7_8) b7_11 (b11_10 G) (b10_2 G b2_10) (b2_0 G b0_2))
                  · rcases e6 G with r0_8|b0_8
                    · rcases e48 G with r6_8|b6_8
                      · rcases e40 G with r4_10|b4_10
                        · rcases e11 G with r1_3|b1_3
                          · exact Or.inl (fast9 167568154570785 0 1 3 4 5 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_4 (r4_5 G) r5_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                          · rcases e31 G with r3_7|b3_7
                            · exact Or.inl (fast9 167135522729985 0 8 3 7 6 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_8 (r8_3 G r3_8) r3_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_10 (r10_11 G) (r11_0 G r0_11))
                            · rcases e53 G with r7_9|b7_9
                              · exact Or.inl (fast9 167479085563905 0 8 6 7 9 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_8 (r8_6 G r6_8) (r6_7 G) r7_9 (r9_5 G r5_9) (r5_4 G) r4_10 (r10_11 G) (r11_0 G r0_11))
                              · rcases e26 G with r2_10|b2_10
                                · exact Or.inl (fast9 167340520335105 0 8 9 5 4 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_10 (r10_11 G) (r11_0 G r0_11))
                                · rcases e44 G with r5_8|b5_8
                                  · rcases e43 G with r5_7|b5_7
                                    · exact Or.inl (fast9 167135487094785 0 8 6 7 5 4 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_8 (r8_6 G r6_8) (r6_7 G) (r7_5 G r5_7) (r5_4 G) (r4_3 G r3_4) r3_10 (r10_11 G) (r11_0 G r0_11))
                                    · rcases e16 G with r1_8|b1_8
                                      · exact Or.inl (fast9 167413535895585 0 1 8 9 5 4 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_3 G r3_4) r3_10 (r10_11 G) (r11_0 G r0_11))
                                      · exact Or.inr (fast10 95220502005520 1 4 5 7 11 10 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_5 G) b5_7 b7_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_9 (b9_8 G) (b8_1 G b1_8))
                                  · exact Or.inr (fast10 436631468065 0 1 4 5 8 9 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_6 (b6_7 G) (b7_0 G b0_7))
                        · exact Or.inr (fast10 93047901886480 1 5 4 10 11 7 6 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_9 (b9_1 G b1_9))
                      · rcases e26 G with r2_10|b2_10
                        · exact Or.inl (fast9 167340520335105 0 8 9 5 4 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_10 (r10_11 G) (r11_0 G r0_11))
                        · exact Or.inr (fast10 167489279387425 0 1 6 8 9 3 2 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_10 (b10_11 G) (b11_7 G b7_11) (b7_0 G b0_7))
                    · rcases e21 G with r2_5|b2_5
                      · rcases e50 G with r6_10|b6_10
                        · exact Or.inl (fast9 57754518954240 2 3 11 10 6 4 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_10 G) (r10_6 G r6_10) (r6_4 G r4_6) r4_8 (r8_9 G) (r9_5 G r5_9) (r5_2 G r2_5))
                        · exact Or.inr (fast10 93022062675745 0 1 6 10 11 7 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_10 (b10_11 G) (b11_7 G b7_11) (b7_2 G b2_7) (b2_3 G) b3_9 (b9_8 G) (b8_0 G b0_8))
                      · exact Or.inr (fast10 662018819905 0 7 6 1 4 5 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 (b7_6 G) (b6_1 G b1_6) b1_4 (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_9 (b9_8 G) (b8_0 G b0_8))
                · rcases e25 G with r2_9|b2_9
                  · rcases e48 G with r6_8|b6_8
                    · exact Or.inl (fast9 57814664290560 2 3 11 10 8 6 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_6 G r6_8) (r6_4 G r4_6) (r4_5 G) r5_9 (r9_2 G r2_9))
                    · rcases e2 G with r0_4|b0_4
                      · exact Or.inl (fast9 167430713402625 0 4 5 9 2 3 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) r5_9 (r9_2 G r2_9) (r2_3 G) r3_8 r8_10 (r10_11 G) (r11_0 G r0_11))
                      · exact Or.inr (fast10 132166438223905 0 1 9 8 6 7 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) b7_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
                  · rcases e57 G with r8_11|b8_11
                    · rcases e16 G with r1_8|b1_8
                      · exact Or.inl (fast9 167413535895585 0 1 8 9 5 4 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_3 G r3_4) r3_10 (r10_11 G) (r11_0 G r0_11))
                      · exact Or.inr (fast10 93022133028880 1 4 5 10 11 7 6 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_5 G) b5_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_2 G b2_6) b2_9 (b9_8 G) (b8_1 G b1_8))
                    · exact Or.inr (fast10 111633183738145 0 1 4 5 10 11 8 9 2 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_2 G b2_9) b2_7 (b7_0 G b0_7))
            · rcases e40 G with r4_10|b4_10
              · rcases e6 G with r0_8|b0_8
                · rcases e46 G with r5_10|b5_10
                  · rcases e11 G with r1_3|b1_3
                    · exact Or.inl (fast9 167568154570785 0 1 3 4 5 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_4 (r4_5 G) r5_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                    · rcases e48 G with r6_8|b6_8
                      · rcases e25 G with r2_9|b2_9
                        · exact Or.inl (fast9 167477961503745 0 8 3 2 9 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_8 (r8_3 G r3_8) (r3_2 G) r2_9 (r9_5 G r5_9) (r5_4 G) r4_10 (r10_11 G) (r11_0 G r0_11))
                        · rcases e12 G with r1_4|b1_4
                          · exact Or.inl (fast9 167559566671905 0 1 4 3 8 9 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) r3_8 (r8_9 G) (r9_5 G r5_9) r5_10 (r10_11 G) (r11_0 G r0_11))
                          · rcases e54 G with r7_10|b7_10
                            · exact Or.inl (fast9 167342500020225 0 8 9 5 4 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_6 (r6_7 G) r7_10 (r10_11 G) (r11_0 G r0_11))
                            · rcases e44 G with r5_8|b5_8
                              · rcases e52 G with r7_8|b7_8
                                · rcases e42 G with r5_6|b5_6
                                  · exact Or.inl (fast9 167135235436545 0 8 7 6 5 4 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_8 (r8_7 G r7_8) (r7_6 G) (r6_5 G r5_6) (r5_4 G) (r4_3 G r3_4) r3_10 (r10_11 G) (r11_0 G r0_11))
                                  · exact Or.inr (fast10 150635865667105 0 1 4 5 6 2 3 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 (b6_2 G b2_6) (b2_3 G) b3_11 (b11_10 G) (b10_7 G b7_10) (b7_0 G b0_7))
                                · rcases e4 G with r0_6|b0_6
                                  · exact Or.inl (fast9 167495172583425 0 6 4 5 9 8 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_4 G r4_6) (r4_5 G) r5_9 (r9_8 G) (r8_3 G r3_8) r3_10 (r10_11 G) (r11_0 G r0_11))
                                  · exact Or.inr (fast10 129967220361505 0 1 9 8 7 10 11 3 2 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_7 G b7_8) b7_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_6 (b6_0 G b0_6))
                              · exact Or.inr (fast10 158766154876705 0 1 4 5 8 9 2 3 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_11 (b11_7 G b7_11) (b7_0 G b0_7))
                      · rcases e54 G with r7_10|b7_10
                        · exact Or.inl (fast9 167342500020225 0 8 9 5 4 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_6 (r6_7 G) r7_10 (r10_11 G) (r11_0 G r0_11))
                        · exact Or.inr (fast10 150859199575585 0 1 9 8 6 2 3 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_6 G b6_8) (b6_2 G b2_6) (b2_3 G) b3_11 (b11_10 G) (b10_7 G b7_10) (b7_0 G b0_7))
                  · rcases e12 G with r1_4|b1_4
                    · exact Or.inl (fast9 167495139029025 0 1 4 5 9 8 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_9 (r9_8 G) (r8_3 G r3_8) r3_10 (r10_11 G) (r11_0 G r0_11))
                    · exact Or.inr (fast10 111053514176545 0 1 4 5 10 11 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_6 (b6_7 G) (b7_0 G b0_7))
                · rcases e58 G with r9_10|b9_10
                  · rcases e54 G with r7_10|b7_10
                    · rcases e11 G with r1_3|b1_3
                      · exact Or.inl (fast9 167568154570785 0 1 3 4 5 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_4 (r4_5 G) r5_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                      · rcases e2 G with r0_4|b0_4
                        · rcases e21 G with r2_5|b2_5
                          · exact Or.inl (fast9 167568154440705 0 4 3 2 5 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_3 G r3_4) (r3_2 G) r2_5 r5_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                          · rcases e49 G with r6_9|b6_9
                            · exact Or.inl (fast9 167488524529665 0 4 3 8 9 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_3 G r3_4) r3_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) r7_10 (r10_11 G) (r11_0 G r0_11))
                            · exact Or.inr (fast10 106216557663265 0 1 5 2 3 11 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_2 G b2_5) (b2_3 G) b3_11 (b11_7 G b7_11) (b7_6 G) b6_9 (b9_8 G) (b8_0 G b0_8))
                        · rcases e46 G with r5_10|b5_10
                          · rcases e49 G with r6_9|b6_9
                            · rcases e21 G with r2_5|b2_5
                              · exact Or.inl (fast9 7178309280000 2 3 4 6 7 10 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 r4_6 (r6_7 G) r7_10 (r10_8 G r8_10) (r8_9 G) (r9_5 G r5_9) (r5_2 G r2_5))
                              · rcases e57 G with r8_11|b8_11
                                · exact Or.inl (fast9 148749300142080 3 4 5 9 6 7 10 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_4 (r4_5 G) r5_9 (r9_6 G r6_9) (r6_7 G) r7_10 (r10_11 G) (r11_8 G r8_11) (r8_3 G r3_8))
                                · exact Or.inr (fast10 88186006669345 0 1 9 8 11 7 6 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_11 (b11_7 G b7_11) (b7_6 G) (b6_2 G b2_6) b2_5 (b5_4 G) (b4_0 G b0_4))
                            · exact Or.inr (fast10 663441528385 0 4 5 1 3 2 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) (b5_1 G b1_5) b1_3 (b3_2 G) b2_7 (b7_6 G) b6_9 (b9_8 G) (b8_0 G b0_8))
                          · exact Or.inr (fast10 131943099937825 0 1 3 2 6 7 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_6 (b6_7 G) b7_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
                    · exact Or.inr (fast10 76529455346305 0 2 3 11 10 7 6 1 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_1 G b1_6) b1_9 (b9_8 G) (b8_0 G b0_8))
                  · exact Or.inr (fast10 132603944396065 0 1 6 7 2 3 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_0 G b0_8))
              · exact Or.inr (fast10 111053513193505 0 1 5 4 10 11 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_6 (b6_7 G) (b7_0 G b0_7))
      · rcases e46 G with r5_10|b5_10
        · rcases e17 G with r1_9|b1_9
          · exact Or.inl (fast9 167357700206625 0 1 9 5 4 8 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_5 G r5_9) (r5_4 G) r4_8 (r8_3 G r3_8) r3_10 (r10_11 G) (r11_0 G r0_11))
          · rcases e44 G with r5_8|b5_8
            · rcases e3 G with r0_5|b0_5
              · rcases e58 G with r9_10|b9_10
                · rcases e31 G with r3_7|b3_7
                  · exact Or.inl (fast9 167157243797505 0 5 4 6 7 3 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) r4_6 (r6_7 G) (r7_3 G r3_7) r3_8 r8_10 (r10_11 G) (r11_0 G r0_11))
                  · rcases e52 G with r7_8|b7_8
                    · exact Or.inl (fast9 167152948834305 0 5 4 6 7 8 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) r4_6 (r6_7 G) r7_8 (r8_3 G r3_8) r3_10 (r10_11 G) (r11_0 G r0_11))
                    · rcases e13 G with r1_5|b1_5
                      · rcases e42 G with r5_6|b5_6
                        · exact Or.inl (fast9 167632644145185 0 1 5 6 4 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_6 (r6_4 G r4_6) r4_8 (r8_9 G) r9_10 (r10_11 G) (r11_0 G r0_11))
                        · exact Or.inr (fast10 224789043745 0 1 9 8 7 6 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_5 G b5_6) (b5_4 G) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
                      · rcases e7 G with r0_9|b0_9
                        · rcases e26 G with r2_10|b2_10
                          · exact Or.inl (fast9 167284684646145 0 9 5 4 8 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_9 (r9_5 G r5_9) (r5_4 G) r4_8 (r8_3 G r3_8) (r3_2 G) r2_10 (r10_11 G) (r11_0 G r0_11))
                          · exact Or.inr (fast10 130470371345680 1 5 4 3 2 10 11 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_10 (b10_11 G) (b11_7 G b7_11) b7_8 (b8_9 G) (b9_1 G b1_9))
                        · exact Or.inr (fast10 728117827105 0 1 5 4 3 2 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_6 (b6_7 G) b7_8 (b8_9 G) (b9_0 G b0_9))
                · rcases e13 G with r1_5|b1_5
                  · rcases e41 G with r4_11|b4_11
                    · rcases e43 G with r5_7|b5_7
                      · exact Or.inl (fast9 167156993359905 0 1 5 7 6 4 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_7 (r7_6 G) (r6_4 G r4_6) r4_8 r8_10 (r10_11 G) (r11_0 G r0_11))
                      · exact Or.inr (fast10 92566753679905 0 1 9 10 11 7 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 b9_10 (b10_11 G) (b11_7 G b7_11) (b7_5 G b5_7) (b5_4 G) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
                    · exact Or.inr (fast10 92567970936865 0 1 9 10 11 4 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 b9_10 (b10_11 G) (b11_4 G b4_11) (b4_3 G b3_4) (b3_2 G) b2_6 (b6_7 G) (b7_0 G b0_7))
                  · exact Or.inr (fast10 151322269795600 1 5 4 3 2 6 7 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_6 (b6_7 G) b7_11 (b11_10 G) (b10_9 G b9_10) (b9_1 G b1_9))
              · rcases e52 G with r7_8|b7_8
                · rcases e59 G with r9_11|b9_11
                  · exact Or.inl (fast9 151123598315520 3 8 7 6 4 5 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_8 (r8_7 G r7_8) (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_9 r9_11 (r11_10 G) (r10_3 G r3_10))
                  · exact Or.inr (fast10 70576356558625 0 1 9 11 7 6 2 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 b9_11 (b11_7 G b7_11) (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_4 (b4_5 G) (b5_0 G b0_5))
                · exact Or.inr (fast10 224792250145 0 1 9 8 7 6 2 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_4 (b4_5 G) (b5_0 G b0_5))
            · exact Or.inr (fast10 226179315745 0 1 9 8 5 4 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_6 (b6_7 G) (b7_0 G b0_7))
        · exact Or.inr (fast10 167128509862945 0 1 6 2 3 4 5 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_2 G b2_6) (b2_3 G) b3_4 (b4_5 G) b5_10 (b10_11 G) (b11_7 G b7_11) (b7_0 G b0_7))

theorem b910_416 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (r8_10 : G.red 8 10) (r5_9 : G.red 5 9) (b7_11 : G.blue 7 11) (b1_7 : G.blue 1 7) (r3_10 : G.red 3 10) (b2_7 : G.blue 2 7) (r4_8 : G.red 4 8) (b1_2 : G.blue 1 2) (b2_6 : G.blue 2 6) (r3_8 : G.red 3 8) (b0_11 : G.blue 0 11) (r3_5 : G.red 3 5) (r1_11 : G.red 1 11) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e5 G with r0_7|b0_7
  · exact Or.inl (fast9 57177161551905 0 1 11 10 3 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_3 G r3_10) r3_5 (r5_4 G) r4_6 (r6_7 G) (r7_0 G r0_7))
  · rcases e4 G with r0_6|b0_6
    · exact Or.inl (fast9 57196238364705 0 1 11 10 8 3 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_8 G r8_10) (r8_3 G r3_8) r3_5 (r5_4 G) r4_6 (r6_0 G r0_6))
    · rcases e7 G with r0_9|b0_9
      · exact Or.inl (fast9 57827446444065 0 1 11 10 3 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_3 G r3_10) r3_5 (r5_4 G) r4_8 (r8_9 G) (r9_0 G r0_9))
      · rcases e2 G with r0_4|b0_4
        · exact Or.inl (fast9 57690007621665 0 1 11 10 3 5 9 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_3 G r3_10) r3_5 r5_9 (r9_8 G) (r8_4 G r4_8) (r4_0 G r0_4))
        · rcases e33 G with r3_9|b3_9
          · rcases e14 G with r1_6|b1_6
            · exact Or.inl (fast9 167568187019280 1 6 4 5 3 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 (r6_4 G r4_6) (r4_5 G) (r5_3 G r3_5) r3_9 (r9_8 G) r8_10 (r10_11 G) (r11_1 G r1_11))
            · rcases e46 G with r5_10|b5_10
              · rcases e1 G with r0_3|b0_3
                · exact Or.inl (fast9 57754430902305 0 1 11 10 5 4 8 9 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) r4_8 (r8_9 G) (r9_3 G r3_9) (r3_0 G r0_3))
                · rcases e54 G with r7_10|b7_10
                  · rcases e27 G with r2_11|b2_11
                    · exact Or.inl (fast9 167333910094080 2 3 9 5 4 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_5 G r5_9) (r5_4 G) r4_6 (r6_7 G) r7_10 (r10_11 G) (r11_2 G r2_11))
                    · rcases e44 G with r5_8|b5_8
                      · rcases e16 G with r1_8|b1_8
                        · exact Or.inl (fast9 167136341602320 1 8 3 5 4 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_8 (r8_3 G r3_8) r3_5 (r5_4 G) r4_6 (r6_7 G) r7_10 (r10_11 G) (r11_1 G r1_11))
                        · rcases e58 G with r9_10|b9_10
                          · rcases e21 G with r2_5|b2_5
                            · exact Or.inl (fast9 5787058970880 2 3 8 9 10 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_9 G) r9_10 (r10_7 G r7_10) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5))
                            · rcases e59 G with r9_11|b9_11
                              · exact Or.inl (fast9 130332194181120 3 5 4 6 7 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_5 (r5_4 G) r4_6 (r6_7 G) r7_10 (r10_11 G) (r11_9 G r9_11) (r9_8 G) (r8_3 G r3_8))
                              · exact Or.inr (fast10 88250431178785 0 1 8 9 11 7 6 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_11 (b11_7 G b7_11) (b7_6 G) (b6_2 G b2_6) b2_5 (b5_4 G) (b4_0 G b0_4))
                          · exact Or.inr (fast10 111340450523425 0 1 8 9 10 11 7 6 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_2 G b2_6) (b2_3 G) (b3_0 G b0_3))
                      · rcases e20 G with r2_4|b2_4
                        · exact Or.inl (fast9 6895439520000 2 3 5 9 8 10 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 r5_9 (r9_8 G) r8_10 (r10_7 G r7_10) (r7_6 G) (r6_4 G r4_6) (r4_2 G r2_4))
                        · exact Or.inr (fast10 88687912617505 0 1 6 7 11 2 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_2 G b2_11) b2_4 (b4_5 G) b5_8 (b8_9 G) (b9_0 G b0_9))
                  · rcases e21 G with r2_5|b2_5
                    · rcases e59 G with r9_11|b9_11
                      · rcases e52 G with r7_8|b7_8
                        · exact Or.inl (fast9 151141310730240 3 5 4 6 7 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_5 (r5_4 G) r4_6 (r6_7 G) r7_8 (r8_9 G) r9_11 (r11_10 G) (r10_3 G r3_10))
                        · rcases e51 G with r6_11|b6_11
                          · exact Or.inl (fast9 132164844069120 2 3 9 8 4 6 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_8 G) (r8_4 G r4_8) r4_6 r6_11 (r11_10 G) (r10_5 G r5_10) (r5_2 G r2_5))
                          · rcases e17 G with r1_9|b1_9
                            · exact Or.inl (fast9 167293276795920 1 9 3 2 5 4 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_9 (r9_3 G r3_9) (r3_2 G) r2_5 (r5_4 G) r4_8 r8_10 (r10_11 G) (r11_1 G r1_11))
                            · exact Or.inr (fast10 129967186815265 0 1 9 8 7 10 11 6 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_7 G b7_8) b7_10 (b10_11 G) (b11_6 G b6_11) (b6_2 G b2_6) (b2_3 G) (b3_0 G b0_3))
                      · rcases e44 G with r5_8|b5_8
                        · rcases e6 G with r0_8|b0_8
                          · exact Or.inl (fast9 57213267236385 0 1 11 10 3 2 5 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) r2_5 (r5_4 G) r4_8 (r8_0 G r0_8))
                          · exact Or.inr (fast10 149097189221185 0 3 2 1 6 7 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 (b3_2 G) (b2_1 G b1_2) b1_6 (b6_7 G) b7_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_0 G b0_8))
                        · exact Or.inr (fast10 106069931721505 0 1 2 6 7 11 9 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_6 (b6_7 G) b7_11 (b11_9 G b9_11) (b9_8 G) (b8_5 G b5_8) (b5_4 G) (b4_0 G b0_4))
                    · rcases e52 G with r7_8|b7_8
                      · rcases e59 G with r9_11|b9_11
                        · exact Or.inl (fast9 151141310730240 3 5 4 6 7 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_5 (r5_4 G) r4_6 (r6_7 G) r7_8 (r8_9 G) r9_11 (r11_10 G) (r10_3 G r3_10))
                        · rcases e44 G with r5_8|b5_8
                          · rcases e6 G with r0_8|b0_8
                            · exact Or.inl (fast9 57625584095265 0 1 11 10 3 9 5 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_3 G r3_10) r3_9 (r9_5 G r5_9) (r5_4 G) r4_8 (r8_0 G r0_8))
                            · exact Or.inr (fast10 149097189221185 0 3 2 1 6 7 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 (b3_2 G) (b2_1 G b1_2) b1_6 (b6_7 G) b7_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_0 G b0_8))
                          · exact Or.inr (fast10 132377774916385 0 1 2 5 8 9 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_5 b5_8 (b8_9 G) b9_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
                      · rcases e40 G with r4_10|b4_10
                        · rcases e41 G with r4_11|b4_11
                          · rcases e26 G with r2_10|b2_10
                            · rcases e12 G with r1_4|b1_4
                              · exact Or.inl (fast9 167422123468560 1 4 5 9 8 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) r5_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) r2_10 (r10_11 G) (r11_1 G r1_11))
                              · exact Or.inr (fast10 728118928225 0 3 2 5 4 1 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 (b3_2 G) b2_5 (b5_4 G) (b4_1 G b1_4) b1_6 (b6_7 G) b7_8 (b8_9 G) (b9_0 G b0_9))
                            · rcases e39 G with r4_9|b4_9
                              · rcases e11 G with r1_3|b1_3
                                · rcases e30 G with r3_6|b3_6
                                  · exact Or.inl (fast9 167568204898320 1 3 6 4 5 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 r3_6 (r6_4 G r4_6) (r4_5 G) r5_9 (r9_8 G) r8_10 (r10_11 G) (r11_1 G r1_11))
                                  · exact Or.inr (fast10 130470419383585 0 1 6 3 2 10 11 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_3 G b3_6) (b3_2 G) b2_10 (b10_11 G) (b11_7 G b7_11) b7_8 (b8_9 G) (b9_0 G b0_9))
                                · exact Or.inr (fast10 728117695585 0 4 5 2 3 1 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) (b5_2 G b2_5) (b2_3 G) (b3_1 G b1_3) b1_6 (b6_7 G) b7_8 (b8_9 G) (b9_0 G b0_9))
                              · exact Or.inr (fast10 186261998732065 0 1 2 5 4 9 8 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_5 (b5_4 G) b4_9 (b9_8 G) (b8_7 G b7_8) b7_10 (b10_11 G) (b11_0 G b0_11))
                          · exact Or.inr (fast10 113977699140385 0 1 2 5 4 11 10 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_5 (b5_4 G) b4_11 (b11_10 G) (b10_7 G b7_10) b7_8 (b8_9 G) (b9_0 G b0_9))
                        · exact Or.inr (fast10 130470373557025 0 1 2 5 4 10 11 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_5 (b5_4 G) b4_10 (b10_11 G) (b11_7 G b7_11) b7_8 (b8_9 G) (b9_0 G b0_9))
              · rcases e28 G with r3_4|b3_4
                · rcases e31 G with r3_7|b3_7
                  · rcases e35 G with r3_11|b3_11
                    · exact Or.inl (fast9 167568741765120 3 7 6 4 5 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_9 (r9_8 G) r8_10 (r10_11 G) (r11_3 G r3_11))
                    · exact Or.inr (fast10 131942529525025 0 1 6 7 2 3 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
                  · exact Or.inr (fast10 131943066391585 0 1 6 2 3 7 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_2 G b2_6) (b2_3 G) b3_7 b7_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
                · exact Or.inr (fast10 148436660077345 0 1 2 3 4 5 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 (b4_5 G) b5_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
          · rcases e44 G with r5_8|b5_8
            · rcases e52 G with r7_8|b7_8
              · rcases e16 G with r1_8|b1_8
                · exact Or.inl (fast9 167135236419600 1 8 7 6 4 5 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_8 (r8_7 G r7_8) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_3 G r3_5) r3_10 (r10_11 G) (r11_1 G r1_11))
                · rcases e50 G with r6_10|b6_10
                  · rcases e21 G with r2_5|b2_5
                    · rcases e40 G with r4_10|b4_10
                      · exact Or.inl (fast9 3880059674880 2 3 10 4 6 7 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_4 G r4_10) r4_6 (r6_7 G) r7_8 (r8_9 G) (r9_5 G r5_9) (r5_2 G r2_5))
                      · exact Or.inr (fast10 150922735539745 0 1 8 9 3 2 7 11 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_7 b7_11 (b11_10 G) (b10_4 G b4_10) (b4_0 G b0_4))
                    · exact Or.inr (fast10 444968621185 0 4 5 2 3 9 8 1 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_9 (b9_8 G) (b8_1 G b1_8) b1_7 (b7_6 G) (b6_0 G b0_6))
                  · exact Or.inr (fast10 167416332047905 0 1 8 9 3 2 6 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_6 b6_10 (b10_11 G) (b11_7 G b7_11) (b7_0 G b0_7))
              · rcases e46 G with r5_10|b5_10
                · rcases e50 G with r6_10|b6_10
                  · rcases e21 G with r2_5|b2_5
                    · rcases e57 G with r8_11|b8_11
                      · rcases e53 G with r7_9|b7_9
                        · exact Or.inl (fast9 76430932189440 2 3 8 11 10 6 7 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 r8_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) r7_9 (r9_5 G r5_9) (r5_2 G r2_5))
                        · rcases e31 G with r3_7|b3_7
                          · exact Or.inl (fast9 131968047325440 2 3 7 6 4 8 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) r4_8 r8_11 (r11_10 G) (r10_5 G r5_10) (r5_2 G r2_5))
                          · rcases e16 G with r1_8|b1_8
                            · exact Or.inl (fast9 167134480446480 1 8 3 2 5 4 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_8 (r8_3 G r3_8) (r3_2 G) r2_5 (r5_4 G) r4_6 r6_10 (r10_11 G) (r11_1 G r1_11))
                            · rcases e43 G with r5_7|b5_7
                              · exact Or.inl (fast9 73691028660480 2 3 10 11 8 4 6 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_11 G) (r11_8 G r8_11) (r8_4 G r4_8) r4_6 (r6_7 G) (r7_5 G r5_7) (r5_2 G r2_5))
                              · exact Or.inr (fast10 290037847585 0 1 8 9 3 2 6 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) (b4_0 G b0_4))
                      · rcases e43 G with r5_7|b5_7
                        · rcases e40 G with r4_10|b4_10
                          · rcases e1 G with r0_3|b0_3
                            · exact Or.inl (fast9 57690007375905 0 1 11 10 4 5 9 8 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) r5_9 (r9_8 G) (r8_3 G r3_8) (r3_0 G r0_3))
                            · rcases e54 G with r7_10|b7_10
                              · exact Or.inl (fast9 3879522935040 2 3 10 7 6 4 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_7 G r7_10) (r7_6 G) (r6_4 G r4_6) r4_8 (r8_9 G) (r9_5 G r5_9) (r5_2 G r2_5))
                              · exact Or.inr (fast10 132313346229025 0 1 2 3 9 8 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_9 (b9_8 G) b8_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
                          · exact Or.inr (fast10 151004339913505 0 1 2 3 9 8 7 11 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_9 (b9_8 G) (b8_7 G b7_8) b7_11 (b11_10 G) (b10_4 G b4_10) (b4_0 G b0_4))
                        · exact Or.inr (fast10 123516827091745 0 1 2 3 9 8 11 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_9 (b9_8 G) b8_11 (b11_7 G b7_11) (b7_5 G b5_7) (b5_4 G) (b4_0 G b0_4))
                    · rcases e40 G with r4_10|b4_10
                      · rcases e54 G with r7_10|b7_10
                        · rcases e16 G with r1_8|b1_8
                          · exact Or.inl (fast9 167136341602320 1 8 3 5 4 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_8 (r8_3 G r3_8) r3_5 (r5_4 G) r4_6 (r6_7 G) r7_10 (r10_11 G) (r11_1 G r1_11))
                          · exact Or.inr (fast10 444968621185 0 4 5 2 3 9 8 1 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_9 (b9_8 G) (b8_1 G b1_8) b1_7 (b7_6 G) (b6_0 G b0_6))
                        · exact Or.inr (fast10 186261997507585 0 4 5 2 3 9 8 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_9 (b9_8 G) (b8_7 G b7_8) b7_10 (b10_11 G) (b11_0 G b0_11))
                      · exact Or.inr (fast10 151004339913505 0 1 2 3 9 8 7 11 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_9 (b9_8 G) (b8_7 G b7_8) b7_11 (b11_10 G) (b10_4 G b4_10) (b4_0 G b0_4))
                  · exact Or.inr (fast10 186188845564705 0 1 2 3 9 8 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) b6_10 (b10_11 G) (b11_0 G b0_11))
                · exact Or.inr (fast10 132239368794625 0 2 3 9 8 7 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_9 (b9_8 G) (b8_7 G b7_8) b7_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
            · exact Or.inr (fast10 516278609185 0 1 7 6 2 3 9 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) (b4_0 G b0_4))

theorem b910_417 (_b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (r8_10 : G.red 8 10) (r5_9 : G.red 5 9) (b7_11 : G.blue 7 11) (b1_7 : G.blue 1 7) (r3_10 : G.red 3 10) (b2_7 : G.blue 2 7) (r4_8 : G.red 4 8) (b1_2 : G.blue 1 2) (b2_6 : G.blue 2 6) (r3_8 : G.red 3 8) (b0_11 : G.blue 0 11) (r3_5 : G.red 3 5) (_b1_11 : G.blue 1 11) (r7_10 : G.red 7 10) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e25 G with r2_9|b2_9
  · exact Or.inl (fast9 8351114338560 2 3 5 4 6 7 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_6 (r6_7 G) r7_10 (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9))
  · rcases e59 G with r9_11|b9_11
    · exact Or.inl (fast9 130332194181120 3 5 4 6 7 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_5 (r5_4 G) r4_6 (r6_7 G) r7_10 (r10_11 G) (r11_9 G r9_11) (r9_8 G) (r8_3 G r3_8))
    · rcases e2 G with r0_4|b0_4
      · rcases e14 G with r1_6|b1_6
        · exact Or.inl (fast9 5524461023265 0 1 6 7 10 8 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_10 (r10_8 G r8_10) (r8_3 G r3_8) r3_5 (r5_4 G) (r4_0 G r0_4))
        · rcases e42 G with r5_6|b5_6
          · rcases e20 G with r2_4|b2_4
            · exact Or.inl (fast9 6895439520000 2 3 5 9 8 10 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 r5_9 (r9_8 G) r8_10 (r10_7 G r7_10) (r7_6 G) (r6_4 G r4_6) (r4_2 G r2_4))
            · rcases e44 G with r5_8|b5_8
              · rcases e27 G with r2_11|b2_11
                · exact Or.inl (fast9 167144930484480 2 3 5 8 4 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 r5_8 (r8_4 G r4_8) r4_6 (r6_7 G) r7_10 (r10_11 G) (r11_2 G r2_11))
                · rcases e6 G with r0_8|b0_8
                  · rcases e11 G with r1_3|b1_3
                    · exact Or.inl (fast9 8836731973665 0 1 3 5 4 6 7 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_5 (r5_4 G) r4_6 (r6_7 G) r7_10 (r10_8 G r8_10) (r8_0 G r0_8))
                    · rcases e18 G with r1_10|b1_10
                      · exact Or.inl (fast9 3338354982945 0 1 10 7 6 4 5 3 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_7 G r7_10) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_3 G r3_5) r3_8 (r8_0 G r0_8))
                      · rcases e13 G with r1_5|b1_5
                        · exact Or.inl (fast9 7736934039585 0 1 5 4 6 7 10 3 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_7 G) r7_10 (r10_3 G r3_10) r3_8 (r8_0 G r0_8))
                        · rcases e48 G with r6_8|b6_8
                          · rcases e49 G with r6_9|b6_9
                            · exact Or.inl (fast9 6087700004865 0 4 5 3 10 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) (r5_3 G r3_5) r3_10 (r10_7 G r7_10) (r7_6 G) r6_9 (r9_8 G) (r8_0 G r0_8))
                            · rcases e24 G with r2_8|b2_8
                              · exact Or.inl (fast9 6637137065985 0 4 5 6 7 10 3 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) r5_6 (r6_7 G) r7_10 (r10_3 G r3_10) (r3_2 G) r2_8 (r8_0 G r0_8))
                              · exact Or.inr (fast10 176431220131105 0 1 5 4 2 8 9 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) b2_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) b7_11 (b11_0 G b0_11))
                          · exact Or.inr (fast10 176576426935585 0 1 5 4 2 7 6 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) b2_7 (b7_6 G) b6_8 (b8_9 G) b9_11 (b11_0 G b0_11))
                  · rcases e13 G with r1_5|b1_5
                    · exact Or.inl (fast9 6895439511585 0 1 5 9 8 10 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_8 G) r8_10 (r10_7 G r7_10) (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
                    · exact Or.inr (fast10 141400896439585 0 1 5 4 2 6 7 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) b2_6 (b6_7 G) b7_11 (b11_9 G b9_11) (b9_8 G) (b8_0 G b0_8))
              · exact Or.inr (fast10 176575827281185 0 1 6 7 2 4 5 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_2 G b2_7) b2_4 (b4_5 G) b5_8 (b8_9 G) b9_11 (b11_0 G b0_11))
          · rcases e20 G with r2_4|b2_4
            · exact Or.inl (fast9 6895439520000 2 3 5 9 8 10 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 r5_9 (r9_8 G) r8_10 (r10_7 G r7_10) (r7_6 G) (r6_4 G r4_6) (r4_2 G r2_4))
            · rcases e16 G with r1_8|b1_8
              · rcases e8 G with r0_10|b0_10
                · exact Or.inl (fast9 9910760128545 0 1 8 3 5 4 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_3 G r3_8) r3_5 (r5_4 G) r4_6 (r6_7 G) r7_10 (r10_0 G r0_10))
                · exact Or.inr (fast10 169875424544545 0 1 7 6 5 4 2 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) (b4_2 G b2_4) b2_9 b9_11 (b11_10 G) (b10_0 G b0_10))
              · exact Or.inr (fast10 176212181124385 0 1 8 9 2 4 5 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_2 G b2_9) b2_4 (b4_5 G) b5_6 (b6_7 G) b7_11 (b11_0 G b0_11))
      · rcases e44 G with r5_8|b5_8
        · rcases e47 G with r5_11|b5_11
          · rcases e28 G with r3_4|b3_4
            · exact Or.inl (fast9 111640216473600 3 4 6 7 10 11 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_4 r4_6 (r6_7 G) r7_10 (r10_11 G) (r11_5 G r5_11) r5_9 (r9_8 G) (r8_3 G r3_8))
            · rcases e16 G with r1_8|b1_8
              · rcases e4 G with r0_6|b0_6
                · exact Or.inl (fast9 113264886300705 0 1 8 3 5 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_3 G r3_8) r3_5 r5_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_0 G r0_6))
                · rcases e46 G with r5_10|b5_10
                  · rcases e3 G with r0_5|b0_5
                    · exact Or.inl (fast9 5512181071905 0 1 8 3 10 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_3 G r3_8) r3_10 (r10_7 G r7_10) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                    · rcases e24 G with r2_8|b2_8
                      · exact Or.inl (fast9 75906688753920 2 3 5 11 10 7 6 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 r5_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_4 G r4_6) r4_8 (r8_2 G r2_8))
                      · exact Or.inr (fast10 70738927781665 0 1 7 11 9 8 2 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_11 (b11_9 G b9_11) (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_4 (b4_5 G) (b5_0 G b0_5))
                  · exact Or.inr (fast10 148436660077345 0 1 2 3 4 5 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 (b4_5 G) b5_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
              · exact Or.inr (fast10 88250421778465 0 1 8 9 11 7 6 2 3 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_11 (b11_7 G b7_11) (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_4 (b4_0 G b0_4))
          · rcases e24 G with r2_8|b2_8
            · exact Or.inl (fast9 3888110772480 2 3 10 7 6 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_7 G r7_10) (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_9 (r9_8 G) (r8_2 G r2_8))
            · exact Or.inr (fast10 141245177005345 0 1 7 6 2 8 9 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_2 G b2_6) b2_8 (b8_9 G) b9_11 (b11_5 G b5_11) (b5_4 G) (b4_0 G b0_4))
        · exact Or.inr (fast10 106069931721505 0 1 2 6 7 11 9 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_6 (b6_7 G) b7_11 (b11_9 G b9_11) (b9_8 G) (b8_5 G b5_8) (b5_4 G) (b4_0 G b0_4))

theorem b910_418 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (r8_10 : G.red 8 10) (r5_9 : G.red 5 9) (b7_11 : G.blue 7 11) (b1_7 : G.blue 1 7) (r3_10 : G.red 3 10) (b2_7 : G.blue 2 7) (r4_8 : G.red 4 8) (b1_2 : G.blue 1 2) (b2_6 : G.blue 2 6) (r3_8 : G.red 3 8) (b0_11 : G.blue 0 11) (r3_5 : G.red 3 5) (b1_11 : G.blue 1 11) (b7_10 : G.blue 7 10) (r3_6 : G.red 3 6) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e53 G with r7_9|b7_9
  · rcases e41 G with r4_11|b4_11
    · exact Or.inl (fast9 76375409233920 3 5 4 11 10 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_5 (r5_4 G) r4_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_3 G r3_6))
    · rcases e44 G with r5_8|b5_8
      · rcases e27 G with r2_11|b2_11
        · exact Or.inl (fast9 167568204898560 2 3 6 4 5 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_4 G r4_6) (r4_5 G) r5_9 (r9_8 G) r8_10 (r10_11 G) (r11_2 G r2_11))
        · rcases e59 G with r9_11|b9_11
          · exact Or.inl (fast9 132393778483200 3 5 4 6 7 9 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_5 (r5_4 G) r4_6 (r6_7 G) r7_9 r9_11 (r11_10 G) (r10_8 G r8_10) (r8_3 G r3_8))
          · rcases e3 G with r0_5|b0_5
            · rcases e18 G with r1_10|b1_10
              · exact Or.inl (fast9 3815634911265 0 1 10 3 6 7 9 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_3 G r3_10) r3_6 (r6_7 G) r7_9 (r9_8 G) (r8_5 G r5_8) (r5_0 G r0_5))
              · rcases e1 G with r0_3|b0_3
                · exact Or.inl (fast9 3661050159105 0 3 10 8 9 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 r3_10 (r10_8 G r8_10) (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                · rcases e16 G with r1_8|b1_8
                  · rcases e46 G with r5_10|b5_10
                    · exact Or.inl (fast9 9085308137505 0 1 8 9 7 6 3 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_3 G r3_6) r3_10 (r10_5 G r5_10) (r5_0 G r0_5))
                    · exact Or.inr (fast10 108853668981025 0 1 10 5 4 11 7 6 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_5 G b5_10) (b5_4 G) b4_11 (b11_7 G b7_11) (b7_6 G) (b6_2 G b2_6) (b2_3 G) (b3_0 G b0_3))
                  · exact Or.inr (fast10 94847776106785 0 1 8 9 11 10 7 6 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_2 G b2_6) (b2_3 G) (b3_0 G b0_3))
            · rcases e11 G with r1_3|b1_3
              · rcases e24 G with r2_8|b2_8
                · rcases e5 G with r0_7|b0_7
                  · exact Or.inl (fast9 573654316065 0 1 3 2 8 4 5 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_8 (r8_4 G r4_8) (r4_5 G) r5_9 (r9_7 G r7_9) (r7_0 G r0_7))
                  · rcases e51 G with r6_11|b6_11
                    · exact Or.inl (fast9 132256373940480 2 3 5 9 7 6 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 r5_9 (r9_7 G r7_9) (r7_6 G) r6_11 (r11_10 G) (r10_8 G r8_10) (r8_2 G r2_8))
                    · rcases e6 G with r0_8|b0_8
                      · exact Or.inl (fast9 590394765345 0 1 3 5 4 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_5 (r5_4 G) r4_6 (r6_7 G) r7_9 (r9_8 G) (r8_0 G r0_8))
                      · rcases e40 G with r4_10|b4_10
                        · exact Or.inl (fast9 9179475943680 2 3 6 7 9 5 4 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_7 G) r7_9 (r9_5 G r5_9) (r5_4 G) r4_10 (r10_8 G r8_10) (r8_2 G r2_8))
                        · rcases e33 G with r3_9|b3_9
                          · rcases e35 G with r3_11|b3_11
                            · exact Or.inl (fast9 167569560637440 3 5 4 6 7 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_5 (r5_4 G) r4_6 (r6_7 G) r7_9 (r9_8 G) r8_10 (r10_11 G) (r11_3 G r3_11))
                            · exact Or.inr (fast10 96759014048545 0 1 2 3 11 6 7 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_11 (b11_6 G b6_11) (b6_7 G) b7_10 (b10_4 G b4_10) (b4_5 G) (b5_0 G b0_5))
                          · exact Or.inr (fast10 132354528597025 0 1 7 2 3 9 11 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_2 G b2_7) (b2_3 G) b3_9 b9_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) (b5_0 G b0_5))
                · exact Or.inr (fast10 141245177988385 0 1 7 6 2 8 9 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_2 G b2_6) b2_8 (b8_9 G) b9_11 (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
              · exact Or.inr (fast10 148435775337505 0 1 3 2 6 7 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_6 (b6_7 G) b7_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
      · rcases e25 G with r2_9|b2_9
        · rcases e17 G with r1_9|b1_9
          · rcases e6 G with r0_8|b0_8
            · exact Or.inl (fast9 245978652705 0 1 9 7 6 3 5 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_7 G r7_9) (r7_6 G) (r6_3 G r3_6) r3_5 (r5_4 G) r4_8 (r8_0 G r0_8))
            · exact Or.inr (fast10 129786740998945 0 1 2 6 7 10 11 4 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_6 (b6_7 G) b7_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_8 (b8_0 G b0_8))
          · exact Or.inr (fast10 123370944727585 0 1 9 8 5 4 11 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_11 (b11_7 G b7_11) (b7_6 G) (b6_2 G b2_6) (b2_0 G b0_2))
        · exact Or.inr (fast10 176365123470625 0 1 7 6 2 9 8 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_2 G b2_6) b2_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_11 (b11_0 G b0_11))
  · rcases e41 G with r4_11|b4_11
    · rcases e43 G with r5_7|b5_7
      · exact Or.inl (fast9 151003303710720 3 6 7 5 9 8 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_6 (r6_7 G) (r7_5 G r5_7) r5_9 (r9_8 G) (r8_4 G r4_8) r4_11 (r11_10 G) (r10_3 G r3_10))
      · rcases e6 G with r0_8|b0_8
        · rcases e5 G with r0_7|b0_7
          · exact Or.inl (fast9 131980642893825 0 7 6 3 5 4 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_6 G) (r6_3 G r3_6) r3_5 (r5_4 G) r4_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
          · rcases e14 G with r1_6|b1_6
            · exact Or.inl (fast9 131980106022945 0 1 6 3 5 4 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_3 G r3_6) r3_5 (r5_4 G) r4_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
            · rcases e24 G with r2_8|b2_8
              · rcases e46 G with r5_10|b5_10
                · exact Or.inl (fast9 95146468450560 2 3 6 4 11 10 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_4 G r4_6) r4_11 (r11_10 G) (r10_5 G r5_10) r5_9 (r9_8 G) (r8_2 G r2_8))
                · rcases e28 G with r3_4|b3_4
                  · rcases e33 G with r3_9|b3_9
                    · rcases e18 G with r1_10|b1_10
                      · exact Or.inl (fast9 3887037038625 0 1 10 3 6 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_3 G r3_10) r3_6 (r6_4 G r4_6) (r4_5 G) r5_9 (r9_8 G) (r8_0 G r0_8))
                      · rcases e11 G with r1_3|b1_3
                        · exact Or.inl (fast9 132254933594145 0 1 3 9 5 4 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_9 (r9_5 G r5_9) (r5_4 G) r4_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                        · rcases e12 G with r1_4|b1_4
                          · exact Or.inl (fast9 76454720397345 0 1 4 11 10 3 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_11 (r11_10 G) (r10_3 G r3_10) r3_5 r5_9 (r9_8 G) (r8_0 G r0_8))
                          · exact Or.inr (fast10 185818061165665 0 7 6 2 3 1 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) (b3_1 G b1_3) b1_4 (b4_5 G) b5_10 (b10_11 G) (b11_0 G b0_11))
                    · rcases e52 G with r7_8|b7_8
                      · exact Or.inl (fast9 150857876705280 3 5 9 8 7 6 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_5 r5_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_4 G r4_6) r4_11 (r11_10 G) (r10_3 G r3_10))
                      · exact Or.inr (fast10 186188719735585 0 1 2 3 9 8 7 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_9 (b9_8 G) (b8_7 G b7_8) (b7_5 G b5_7) b5_10 (b10_11 G) (b11_0 G b0_11))
                  · exact Or.inr (fast10 185819670664225 0 1 6 2 3 4 5 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_2 G b2_6) (b2_3 G) b3_4 (b4_5 G) b5_7 b7_10 (b10_11 G) (b11_0 G b0_11))
              · rcases e11 G with r1_3|b1_3
                · exact Or.inl (fast9 92947394998305 0 1 3 10 11 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) r5_9 (r9_8 G) (r8_0 G r0_8))
                · rcases e39 G with r4_9|b4_9
                  · rcases e12 G with r1_4|b1_4
                    · exact Or.inl (fast9 76454720397345 0 1 4 11 10 3 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_11 (r11_10 G) (r10_3 G r3_10) r3_5 r5_9 (r9_8 G) (r8_0 G r0_8))
                    · rcases e58 G with r9_10|b9_10
                      · rcases e21 G with r2_5|b2_5
                        · exact Or.inl (fast9 95137880613120 2 3 6 4 11 10 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_4 G r4_6) r4_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_5 G r5_9) (r5_2 G r2_5))
                        · exact Or.inr (fast10 186326423110945 0 1 4 5 2 8 9 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_2 G b2_5) b2_8 (b8_9 G) (b9_7 G b7_9) b7_10 (b10_11 G) (b11_0 G b0_11))
                      · exact Or.inr (fast10 186398632248865 0 1 4 5 7 2 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_7 (b7_2 G b2_7) b2_8 (b8_9 G) b9_10 (b10_11 G) (b11_0 G b0_11))
                  · exact Or.inr (fast10 186180397564705 0 1 2 8 9 4 5 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_7 b7_10 (b10_11 G) (b11_0 G b0_11))
        · rcases e11 G with r1_3|b1_3
          · rcases e46 G with r5_10|b5_10
            · rcases e5 G with r0_7|b0_7
              · exact Or.inl (fast9 371921989665 0 1 3 5 9 8 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_5 r5_9 (r9_8 G) (r8_4 G r4_8) r4_6 (r6_7 G) (r7_0 G r0_7))
              · rcases e7 G with r0_9|b0_9
                · exact Or.inl (fast9 113902537224225 0 1 3 5 4 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_5 (r5_4 G) r4_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                · rcases e28 G with r3_4|b3_4
                  · rcases e52 G with r7_8|b7_8
                    · exact Or.inl (fast9 57619290132480 3 4 11 10 5 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_4 r4_11 (r11_10 G) (r10_5 G r5_10) r5_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_3 G r3_6))
                    · rcases e21 G with r2_5|b2_5
                      · exact Or.inl (fast9 95137880613120 2 3 6 4 11 10 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_4 G r4_6) r4_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_5 G r5_9) (r5_2 G r2_5))
                      · rcases e40 G with r4_10|b4_10
                        · rcases e39 G with r4_9|b4_9
                          · rcases e2 G with r0_4|b0_4
                            · exact Or.inl (fast9 148803441733665 0 1 3 5 9 8 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_5 r5_9 (r9_8 G) r8_10 (r10_11 G) (r11_4 G r4_11) (r4_0 G r0_4))
                            · rcases e59 G with r9_11|b9_11
                              · rcases e50 G with r6_10|b6_10
                                · rcases e4 G with r0_6|b0_6
                                  · exact Or.inl (fast9 9238631165985 0 1 3 4 5 9 8 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_4 (r4_5 G) r5_9 (r9_8 G) r8_10 (r10_6 G r6_10) (r6_0 G r0_6))
                                  · rcases e31 G with r3_7|b3_7
                                    · exact Or.inl (fast9 113613027348480 3 5 4 8 9 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_5 (r5_4 G) r4_8 (r8_9 G) r9_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_3 G r3_7))
                                    · rcases e24 G with r2_8|b2_8
                                      · exact Or.inl (fast9 130330869899520 2 3 5 4 6 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_6 r6_10 (r10_11 G) (r11_9 G r9_11) (r9_8 G) (r8_2 G r2_8))
                                      · exact Or.inr (fast10 57618338547745 0 1 11 10 7 9 8 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_7 G b7_10) b7_9 (b9_8 G) (b8_2 G b2_8) b2_5 (b5_4 G) (b4_0 G b0_4))
                                · rcases e31 G with r3_7|b3_7
                                  · exact Or.inl (fast9 111276565401600 3 5 9 8 10 11 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_5 r5_9 (r9_8 G) r8_10 (r10_11 G) (r11_4 G r4_11) r4_6 (r6_7 G) (r7_3 G r3_7))
                                  · exact Or.inr (fast10 57176846136865 0 1 11 10 6 2 3 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_6 G b6_10) (b6_2 G b2_6) (b2_3 G) b3_7 (b7_5 G b5_7) (b5_4 G) (b4_0 G b0_4))
                              · exact Or.inr (fast10 53074649024545 0 1 11 9 8 7 6 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_9 G b9_11) (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_2 G b2_6) b2_5 (b5_4 G) (b4_0 G b0_4))
                          · exact Or.inr (fast10 186261998732065 0 1 2 5 4 9 8 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_5 (b5_4 G) b4_9 (b9_8 G) (b8_7 G b7_8) b7_10 (b10_11 G) (b11_0 G b0_11))
                        · exact Or.inr (fast10 130470373557025 0 1 2 5 4 10 11 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_5 (b5_4 G) b4_10 (b10_11 G) (b11_7 G b7_11) b7_8 (b8_9 G) (b9_0 G b0_9))
                  · rcases e44 G with r5_8|b5_8
                    · rcases e25 G with r2_9|b2_9
                      · exact Or.inl (fast9 95210892960000 2 3 6 4 11 10 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_4 G r4_6) r4_11 (r11_10 G) (r10_5 G r5_10) r5_8 (r8_9 G) (r9_2 G r2_9))
                      · exact Or.inr (fast10 53439062505505 0 1 11 7 5 4 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_7 G b7_11) (b7_5 G b5_7) (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_9 (b9_8 G) (b8_0 G b0_8))
                    · exact Or.inr (fast10 176504103584545 0 1 2 3 4 5 8 9 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 (b4_5 G) b5_8 (b8_9 G) (b9_7 G b7_9) b7_11 (b11_0 G b0_11))
            · rcases e28 G with r3_4|b3_4
              · rcases e39 G with r4_9|b4_9
                · rcases e5 G with r0_7|b0_7
                  · exact Or.inl (fast9 371921989665 0 1 3 5 9 8 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_5 r5_9 (r9_8 G) (r8_4 G r4_8) r4_6 (r6_7 G) (r7_0 G r0_7))
                  · rcases e25 G with r2_9|b2_9
                    · rcases e8 G with r0_10|b0_10
                      · exact Or.inl (fast9 10273568535585 0 1 3 2 9 5 4 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_9 (r9_5 G r5_9) (r5_4 G) r4_8 r8_10 (r10_0 G r0_10))
                      · rcases e33 G with r3_9|b3_9
                        · rcases e52 G with r7_8|b7_8
                          · exact Or.inl (fast9 130383446810880 2 3 6 7 8 10 11 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_7 G) r7_8 r8_10 (r10_11 G) (r11_4 G r4_11) r4_9 (r9_2 G r2_9))
                          · rcases e20 G with r2_4|b2_4
                            · rcases e51 G with r6_11|b6_11
                              · exact Or.inl (fast9 113902619992320 2 3 5 4 6 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_6 r6_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9))
                              · rcases e2 G with r0_4|b0_4
                                · exact Or.inl (fast9 148803437540385 0 1 3 2 9 8 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_9 (r9_8 G) r8_10 (r10_11 G) (r11_4 G r4_11) (r4_0 G r0_4))
                                · rcases e31 G with r3_7|b3_7
                                  · exact Or.inl (fast9 113903405441280 2 3 7 6 4 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) r4_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9))
                                  · exact Or.inr (fast10 131942848283425 0 1 2 3 7 6 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 (b7_6 G) b6_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
                            · exact Or.inr (fast10 130405950030625 0 1 2 4 5 10 11 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_4 (b4_5 G) b5_10 (b10_11 G) (b11_7 G b7_11) b7_9 (b9_8 G) (b8_0 G b0_8))
                        · exact Or.inr (fast10 57837645498145 0 1 11 10 5 7 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_5 G b5_10) b5_7 (b7_2 G b2_7) (b2_3 G) b3_9 (b9_8 G) (b8_0 G b0_8))
                    · exact Or.inr (fast10 57837762906145 0 1 11 10 5 7 6 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_5 G b5_10) b5_7 (b7_6 G) (b6_2 G b2_6) b2_9 (b9_8 G) (b8_0 G b0_8))
                · exact Or.inr (fast10 186231200088865 0 1 2 6 7 9 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_6 (b6_7 G) b7_9 (b9_4 G b4_9) (b4_5 G) b5_10 (b10_11 G) (b11_0 G b0_11))
              · exact Or.inr (fast10 8360160477985 0 1 2 3 4 5 10 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 (b4_5 G) b5_10 (b10_7 G b7_10) b7_9 (b9_8 G) (b8_0 G b0_8))
          · rcases e21 G with r2_5|b2_5
            · exact Or.inl (fast9 95137880613120 2 3 6 4 11 10 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_4 G r4_6) r4_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_5 G r5_9) (r5_2 G r2_5))
            · rcases e39 G with r4_9|b4_9
              · rcases e40 G with r4_10|b4_10
                · rcases e59 G with r9_11|b9_11
                  · rcases e50 G with r6_10|b6_10
                    · rcases e52 G with r7_8|b7_8
                      · exact Or.inl (fast9 151141310730240 3 5 4 6 7 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_5 (r5_4 G) r4_6 (r6_7 G) r7_8 (r8_9 G) r9_11 (r11_10 G) (r10_3 G r3_10))
                      · rcases e2 G with r0_4|b0_4
                        · rcases e5 G with r0_7|b0_7
                          · exact Or.inl (fast9 7995487576065 0 4 5 9 8 3 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) r5_9 (r9_8 G) (r8_3 G r3_8) r3_10 (r10_6 G r6_10) (r6_7 G) (r7_0 G r0_7))
                          · rcases e47 G with r5_11|b5_11
                            · rcases e31 G with r3_7|b3_7
                              · exact Or.inl (fast9 113613027348480 3 5 4 8 9 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_5 (r5_4 G) r4_8 (r8_9 G) r9_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_3 G r3_7))
                              · rcases e14 G with r1_6|b1_6
                                · exact Or.inl (fast9 123579153334305 0 1 6 3 8 9 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_3 G r3_6) r3_8 (r8_9 G) r9_11 (r11_5 G r5_11) (r5_4 G) (r4_0 G r0_4))
                                · rcases e20 G with r2_4|b2_4
                                  · exact Or.inl (fast9 127977199837440 2 3 6 10 8 9 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 r6_10 (r10_8 G r8_10) (r8_9 G) r9_11 (r11_5 G r5_11) (r5_4 G) (r4_2 G r2_4))
                                  · rcases e58 G with r9_10|b9_10
                                    · rcases e46 G with r5_10|b5_10
                                      · rcases e26 G with r2_10|b2_10
                                        · exact Or.inl (fast9 115964172837120 2 3 6 4 5 11 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_4 G r4_6) (r4_5 G) r5_11 (r11_9 G r9_11) (r9_8 G) r8_10 (r10_2 G r2_10))
                                        · exact Or.inr (fast10 57838184826145 0 1 11 10 2 4 5 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_2 G b2_10) b2_4 (b4_5 G) b5_7 b7_9 (b9_8 G) (b8_0 G b0_8))
                                      · exact Or.inr (fast10 130405950030625 0 1 2 4 5 10 11 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_4 (b4_5 G) b5_10 (b10_11 G) (b11_7 G b7_11) b7_9 (b9_8 G) (b8_0 G b0_8))
                                    · exact Or.inr (fast10 186398901797665 0 1 2 4 5 7 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_4 (b4_5 G) b5_7 b7_8 (b8_9 G) b9_10 (b10_11 G) (b11_0 G b0_11))
                            · exact Or.inr (fast10 113913275364385 0 1 3 2 5 11 10 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_5 b5_11 (b11_10 G) (b10_7 G b7_10) b7_9 (b9_8 G) (b8_0 G b0_8))
                        · rcases e25 G with r2_9|b2_9
                          · rcases e47 G with r5_11|b5_11
                            · exact Or.inl (fast9 76519241621760 2 3 5 11 10 6 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 r5_11 (r11_10 G) (r10_6 G r6_10) (r6_4 G r4_6) r4_8 (r8_9 G) (r9_2 G r2_9))
                            · exact Or.inr (fast10 113913275364385 0 1 3 2 5 11 10 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_5 b5_11 (b11_10 G) (b10_7 G b7_10) b7_9 (b9_8 G) (b8_0 G b0_8))
                          · exact Or.inr (fast10 57682763057185 0 1 11 10 7 8 9 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_7 G b7_10) b7_8 (b8_9 G) (b9_2 G b2_9) b2_5 (b5_4 G) (b4_0 G b0_4))
                    · exact Or.inr (fast10 130406028424225 0 1 3 2 6 10 11 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_6 b6_10 (b10_11 G) (b11_7 G b7_11) b7_9 (b9_8 G) (b8_0 G b0_8))
                  · exact Or.inr (fast10 149097110582305 0 1 3 2 5 7 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_5 b5_7 b7_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_0 G b0_8))
                · exact Or.inr (fast10 130405949047585 0 1 2 5 4 10 11 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_5 (b5_4 G) b4_10 (b10_11 G) (b11_7 G b7_11) b7_9 (b9_8 G) (b8_0 G b0_8))
              · exact Or.inr (fast10 186300654564385 0 1 3 2 5 4 9 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_5 (b5_4 G) b4_9 (b9_7 G b7_9) b7_10 (b10_11 G) (b11_0 G b0_11))
    · rcases e44 G with r5_8|b5_8
      · rcases e13 G with r1_5|b1_5
        · rcases e5 G with r0_7|b0_7
          · exact Or.inl (fast9 6621098176545 0 1 5 4 8 10 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_8 r8_10 (r10_3 G r3_10) r3_6 (r6_7 G) (r7_0 G r0_7))
          · rcases e6 G with r0_8|b0_8
            · rcases e51 G with r6_11|b6_11
              · exact Or.inl (fast9 113288439693345 0 1 5 4 6 11 10 3 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 r6_11 (r11_10 G) (r10_3 G r3_10) r3_8 (r8_0 G r0_8))
              · rcases e24 G with r2_8|b2_8
                · rcases e59 G with r9_11|b9_11
                  · exact Or.inl (fast9 94871535777825 0 1 5 9 11 10 3 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 r9_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) r2_8 (r8_0 G r0_8))
                  · rcases e39 G with r4_9|b4_9
                    · rcases e8 G with r0_10|b0_10
                      · exact Or.inl (fast9 9930051708705 0 1 5 4 6 3 2 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_3 G r3_6) (r3_2 G) r2_8 r8_10 (r10_0 G r0_10))
                      · rcases e31 G with r3_7|b3_7
                        · exact Or.inl (fast9 589856981025 0 1 5 3 7 6 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) r3_7 (r7_6 G) (r6_4 G r4_6) r4_9 (r9_8 G) (r8_0 G r0_8))
                        · rcases e21 G with r2_5|b2_5
                          · exact Or.inl (fast9 588514808865 0 1 5 2 3 6 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_6 (r6_4 G r4_6) r4_9 (r9_8 G) (r8_0 G r0_8))
                          · rcases e17 G with r1_9|b1_9
                            · exact Or.inl (fast9 244918351905 0 1 9 5 4 6 3 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_5 G r5_9) (r5_4 G) r4_6 (r6_3 G r3_6) (r3_2 G) r2_8 (r8_0 G r0_8))
                            · exact Or.inr (fast10 169532030735905 0 1 9 7 3 2 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_7 G b7_9) (b7_3 G b3_7) (b3_2 G) b2_5 (b5_4 G) b4_11 (b11_10 G) (b10_0 G b0_10))
                    · rcases e57 G with r8_11|b8_11
                      · exact Or.inl (fast9 148472811773985 0 1 5 4 6 3 10 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_3 G r3_6) r3_10 (r10_11 G) (r11_8 G r8_11) (r8_0 G r0_8))
                      · rcases e43 G with r5_7|b5_7
                        · rcases e28 G with r3_4|b3_4
                          · exact Or.inl (fast9 39815903265 0 1 5 7 6 4 3 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_7 (r7_6 G) (r6_4 G r4_6) (r4_3 G r3_4) (r3_2 G) r2_8 (r8_0 G r0_8))
                          · exact Or.inr (fast10 141182705681185 0 1 2 3 4 9 8 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 b4_9 (b9_8 G) b8_11 (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
                        · exact Or.inr (fast10 176511687000865 0 1 2 6 7 5 4 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_9 (b9_8 G) b8_11 (b11_0 G b0_11))
                · rcases e58 G with r9_10|b9_10
                  · exact Or.inl (fast9 8285079232545 0 1 5 4 6 3 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_3 G r3_6) r3_10 (r10_9 G r9_10) (r9_8 G) (r8_0 G r0_8))
                  · rcases e43 G with r5_7|b5_7
                    · rcases e12 G with r1_4|b1_4
                      · exact Or.inl (fast9 8836194988065 0 1 4 5 7 6 3 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_7 (r7_6 G) (r6_3 G r3_6) r3_10 (r10_8 G r8_10) (r8_0 G r0_8))
                      · exact Or.inr (fast10 76311519496225 0 1 4 11 10 9 8 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_2 G b2_8) b2_6 (b6_7 G) (b7_0 G b0_7))
                    · exact Or.inr (fast10 130105843647265 0 1 2 8 9 10 11 4 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_8 (b8_9 G) b9_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_7 (b7_0 G b0_7))
            · rcases e21 G with r2_5|b2_5
              · rcases e58 G with r9_10|b9_10
                · rcases e51 G with r6_11|b6_11
                  · exact Or.inl (fast9 76308744249600 2 3 6 11 10 9 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 r6_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_4 G r4_8) (r4_5 G) (r5_2 G r2_5))
                  · rcases e28 G with r3_4|b3_4
                    · rcases e27 G with r2_11|b2_11
                      · exact Or.inl (fast9 167632629408000 2 3 6 4 5 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_4 G r4_6) (r4_5 G) r5_8 (r8_9 G) r9_10 (r10_11 G) (r11_2 G r2_11))
                      · rcases e43 G with r5_7|b5_7
                        · exact Or.inl (fast9 3597162389760 2 3 10 9 8 4 6 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_9 G r9_10) (r9_8 G) (r8_4 G r4_8) r4_6 (r6_7 G) (r7_5 G r5_7) (r5_2 G r2_5))
                        · rcases e35 G with r3_11|b3_11
                          · rcases e39 G with r4_9|b4_9
                            · rcases e8 G with r0_10|b0_10
                              · exact Or.inl (fast9 10475428795425 0 1 5 2 3 4 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_4 r4_8 (r8_9 G) r9_10 (r10_0 G r0_10))
                              · rcases e25 G with r2_9|b2_9
                                · exact Or.inl (fast9 113902602113280 2 5 4 6 3 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_5 (r5_4 G) r4_6 (r6_3 G r3_6) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9))
                                · exact Or.inr (fast10 53439716657185 0 1 11 4 5 7 6 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_4 G b4_11) (b4_5 G) b5_7 (b7_6 G) (b6_2 G b2_6) b2_9 (b9_8 G) (b8_0 G b0_8))
                            · exact Or.inr (fast10 130405206852385 0 1 2 6 7 10 11 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_6 (b6_7 G) b7_10 (b10_11 G) (b11_4 G b4_11) b4_9 (b9_8 G) (b8_0 G b0_8))
                          · exact Or.inr (fast10 88624510419745 0 1 2 3 11 4 5 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_11 (b11_4 G b4_11) (b4_5 G) b5_7 b7_9 (b9_8 G) (b8_0 G b0_8))
                    · exact Or.inr (fast10 106216806499105 0 1 2 3 4 11 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 b4_11 (b11_6 G b6_11) (b6_7 G) b7_9 (b9_8 G) (b8_0 G b0_8))
                · rcases e28 G with r3_4|b3_4
                  · rcases e43 G with r5_7|b5_7
                    · rcases e35 G with r3_11|b3_11
                      · exact Or.inl (fast9 57198354243840 2 3 11 10 8 4 6 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_4 G r4_8) r4_6 (r6_7 G) (r7_5 G r5_7) (r5_2 G r2_5))
                      · exact Or.inr (fast10 132603692737825 0 1 7 6 2 3 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_0 G b0_8))
                    · exact Or.inr (fast10 132603899675425 0 1 2 7 5 4 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_7 (b7_5 G b5_7) (b5_4 G) b4_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_0 G b0_8))
                  · exact Or.inr (fast10 113913270453025 0 1 2 3 4 11 10 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 b4_11 (b11_10 G) (b10_7 G b7_10) b7_9 (b9_8 G) (b8_0 G b0_8))
              · exact Or.inr (fast10 113913274630945 0 1 2 5 4 11 10 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_5 (b5_4 G) b4_11 (b11_10 G) (b10_7 G b7_10) b7_9 (b9_8 G) (b8_0 G b0_8))
        · rcases e25 G with r2_9|b2_9
          · rcases e57 G with r8_11|b8_11
            · rcases e58 G with r9_10|b9_10
              · exact Or.inl (fast9 132585696272640 2 3 6 4 5 8 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_4 G r4_6) (r4_5 G) r5_8 r8_11 (r11_10 G) (r10_9 G r9_10) (r9_2 G r2_9))
              · exact Or.inr (fast10 95041338214945 0 1 5 4 11 10 9 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_10 G) (b10_9 G b9_10) (b9_7 G b7_9) (b7_6 G) (b6_2 G b2_6) (b2_0 G b0_2))
            · exact Or.inr (fast10 88470038252065 0 1 5 4 11 8 9 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_8 G b8_11) (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_2 G b2_6) (b2_0 G b0_2))
          · rcases e6 G with r0_8|b0_8
            · rcases e11 G with r1_3|b1_3
              · rcases e50 G with r6_10|b6_10
                · exact Or.inl (fast9 4986548662305 0 1 3 10 6 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_10 (r10_6 G r6_10) (r6_4 G r4_6) (r4_5 G) r5_9 (r9_8 G) (r8_0 G r0_8))
                · exact Or.inr (fast10 95178743613985 0 1 5 4 11 10 6 7 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) b7_9 (b9_2 G b2_9) (b2_0 G b0_2))
              · rcases e48 G with r6_8|b6_8
                · rcases e57 G with r8_11|b8_11
                  · rcases e1 G with r0_3|b0_3
                    · rcases e50 G with r6_10|b6_10
                      · rcases e58 G with r9_10|b9_10
                        · rcases e27 G with r2_11|b2_11
                          · exact Or.inl (fast9 75905066541825 0 3 2 11 10 6 4 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_11 (r11_10 G) (r10_6 G r6_10) (r6_4 G r4_6) (r4_5 G) r5_8 (r8_0 G r0_8))
                          · rcases e5 G with r0_7|b0_7
                            · exact Or.inl (fast9 8132926644225 0 3 5 4 8 9 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 r3_5 (r5_4 G) r4_8 (r8_9 G) r9_10 (r10_6 G r6_10) (r6_7 G) (r7_0 G r0_7))
                            · rcases e24 G with r2_8|b2_8
                              · exact Or.inl (fast9 148885097160960 2 3 6 4 5 9 10 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_4 G r4_6) (r4_5 G) r5_9 r9_10 (r10_11 G) (r11_8 G r8_11) (r8_2 G r2_8))
                              · exact Or.inr (fast10 95148292966945 0 1 5 4 11 10 7 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_10 G) (b10_7 G b7_10) b7_9 (b9_8 G) (b8_2 G b2_8) (b2_0 G b0_2))
                        · exact Or.inr (fast10 95041338214945 0 1 5 4 11 10 9 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_10 G) (b10_9 G b9_10) (b9_7 G b7_9) (b7_6 G) (b6_2 G b2_6) (b2_0 G b0_2))
                      · exact Or.inr (fast10 95178743613985 0 1 5 4 11 10 6 7 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) b7_9 (b9_2 G b2_9) (b2_0 G b0_2))
                    · exact Or.inr (fast10 94560016705825 0 1 5 4 11 10 7 6 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_2 G b2_6) (b2_3 G) (b3_0 G b0_3))
                  · exact Or.inr (fast10 88470038252065 0 1 5 4 11 8 9 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_8 G b8_11) (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_2 G b2_6) (b2_0 G b0_2))
                · exact Or.inr (fast10 186326502618145 0 1 3 2 6 8 9 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_6 b6_8 (b8_9 G) (b9_7 G b7_9) b7_10 (b10_11 G) (b11_0 G b0_11))
            · exact Or.inr (fast10 88624086648865 0 1 5 4 11 7 6 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_7 G b7_11) (b7_6 G) (b6_2 G b2_6) b2_9 (b9_8 G) (b8_0 G b0_8))
      · exact Or.inr (fast10 176365660341025 0 1 2 6 7 9 8 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_6 (b6_7 G) b7_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_11 (b11_0 G b0_11))

theorem b910_419 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (r8_10 : G.red 8 10) (r5_9 : G.red 5 9) (b7_11 : G.blue 7 11) (b1_7 : G.blue 1 7) (r3_10 : G.red 3 10) (b2_7 : G.blue 2 7) (r4_8 : G.red 4 8) (b1_2 : G.blue 1 2) (b2_6 : G.blue 2 6) (r3_8 : G.red 3 8) (b0_11 : G.blue 0 11) (r3_5 : G.red 3 5) (b1_11 : G.blue 1 11) (b7_10 : G.blue 7 10) (b3_6 : G.blue 3 6) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e7 G with r0_9|b0_9
  · rcases e13 G with r1_5|b1_5
    · rcases e41 G with r4_11|b4_11
      · exact Or.inl (fast9 111703513055265 0 1 5 3 10 11 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) r3_10 (r10_11 G) (r11_4 G r4_11) r4_8 (r8_9 G) (r9_0 G r0_9))
      · rcases e21 G with r2_5|b2_5
        · rcases e58 G with r9_10|b9_10
          · rcases e51 G with r6_11|b6_11
            · exact Or.inl (fast9 113902619983905 0 1 5 4 6 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 r6_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
            · rcases e5 G with r0_7|b0_7
              · exact Or.inl (fast9 28323566625 0 1 5 2 3 8 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_8 (r8_4 G r4_8) r4_6 (r6_7 G) (r7_0 G r0_7))
              · rcases e16 G with r1_8|b1_8
                · exact Or.inl (fast9 9427458749985 0 1 8 4 5 2 3 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_4 G r4_8) (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_10 (r10_9 G r9_10) (r9_0 G r0_9))
                · rcases e53 G with r7_9|b7_9
                  · exact Or.inl (fast9 4756266819840 2 3 8 10 9 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 r8_10 (r10_9 G r9_10) (r9_7 G r7_9) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5))
                  · exact Or.inr (fast10 130031611320865 0 1 8 9 7 10 11 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_7 G b7_9) b7_10 (b10_11 G) (b11_6 G b6_11) (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
          · rcases e52 G with r7_8|b7_8
            · rcases e28 G with r3_4|b3_4
              · exact Or.inl (fast9 654818230305 0 1 5 3 4 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) r3_4 r4_6 (r6_7 G) r7_8 (r8_9 G) (r9_0 G r0_9))
              · rcases e49 G with r6_9|b6_9
                · exact Or.inl (fast9 646261527585 0 1 5 2 3 8 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_8 (r8_7 G r7_8) (r7_6 G) r6_9 (r9_0 G r0_9))
                · exact Or.inr (fast10 130086842440225 0 1 7 6 9 10 11 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_9 b9_10 (b10_11 G) (b11_4 G b4_11) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
            · exact Or.inr (fast10 186398980195105 0 1 2 3 6 7 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_6 (b6_7 G) b7_8 (b8_9 G) b9_10 (b10_11 G) (b11_0 G b0_11))
        · rcases e8 G with r0_10|b0_10
          · rcases e49 G with r6_9|b6_9
            · exact Or.inl (fast9 10338073608225 0 1 5 4 6 9 8 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 r6_9 (r9_8 G) (r8_3 G r3_8) r3_10 (r10_0 G r0_10))
            · rcases e52 G with r7_8|b7_8
              · exact Or.inl (fast9 9927367360545 0 1 5 4 6 7 8 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_7 G) r7_8 (r8_3 G r3_8) r3_10 (r10_0 G r0_10))
              · exact Or.inr (fast10 186262078112545 0 1 2 3 6 9 8 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_6 b6_9 (b9_8 G) (b8_7 G b7_8) b7_10 (b10_11 G) (b11_0 G b0_11))
          · exact Or.inr (fast10 169325670979105 0 1 7 6 3 2 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_5 (b5_4 G) b4_11 (b11_10 G) (b10_0 G b0_10))
    · rcases e41 G with r4_11|b4_11
      · rcases e20 G with r2_4|b2_4
        · rcases e18 G with r1_10|b1_10
          · exact Or.inl (fast9 3934198912545 0 1 10 8 3 2 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_3 G r3_8) (r3_2 G) r2_4 (r4_5 G) r5_9 (r9_0 G r0_9))
          · rcases e37 G with r4_7|b4_7
            · rcases e14 G with r1_6|b1_6
              · exact Or.inl (fast9 8349467043105 0 1 6 4 2 3 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_2 G r2_4) (r2_3 G) r3_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
              · rcases e48 G with r6_8|b6_8
                · exact Or.inl (fast9 150858128363520 3 5 9 8 6 7 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_5 r5_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_4 G r4_7) r4_11 (r11_10 G) (r10_3 G r3_10))
                · rcases e53 G with r7_9|b7_9
                  · rcases e59 G with r9_11|b9_11
                    · exact Or.inl (fast9 92786192359680 2 3 8 10 11 9 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 r8_10 (r10_11 G) (r11_9 G r9_11) (r9_7 G r7_9) (r7_6 G) (r6_4 G r4_6) (r4_2 G r2_4))
                    · exact Or.inr (fast10 92802297928225 0 1 7 10 11 9 8 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_6 G b6_8) (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
                  · exact Or.inr (fast10 186326502621985 0 1 2 3 6 8 9 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_6 b6_8 (b8_9 G) (b9_7 G b7_9) b7_10 (b10_11 G) (b11_0 G b0_11))
            · exact Or.inr (fast10 185818882126465 0 2 3 6 7 4 5 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) (b5_1 G b1_5) b1_10 (b10_11 G) (b11_0 G b0_11))
        · exact Or.inr (fast10 185819733452065 0 1 5 4 2 3 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_6 (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
      · exact Or.inr (fast10 94560016701985 0 1 5 4 11 10 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
  · rcases e44 G with r5_8|b5_8
    · rcases e52 G with r7_8|b7_8
      · rcases e21 G with r2_5|b2_5
        · rcases e57 G with r8_11|b8_11
          · exact Or.inl (fast9 73690491920640 2 3 10 11 8 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_11 G) (r11_8 G r8_11) (r8_7 G r7_8) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5))
          · exact Or.inr (fast10 149161613738785 0 1 2 3 6 7 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_6 (b6_7 G) b7_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
        · rcases e41 G with r4_11|b4_11
          · exact Or.inl (fast9 150857876705280 3 5 9 8 7 6 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_5 r5_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_4 G r4_6) r4_11 (r11_10 G) (r10_3 G r3_10))
          · rcases e59 G with r9_11|b9_11
            · exact Or.inl (fast9 151141310730240 3 5 4 6 7 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_5 (r5_4 G) r4_6 (r6_7 G) r7_8 (r8_9 G) r9_11 (r11_10 G) (r10_3 G r3_10))
            · exact Or.inr (fast10 159017749468705 0 1 7 6 3 2 5 4 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_5 (b5_4 G) b4_11 (b11_9 G b9_11) (b9_0 G b0_9))
      · rcases e51 G with r6_11|b6_11
        · rcases e21 G with r2_5|b2_5
          · exact Or.inl (fast9 74247193370880 2 3 10 11 6 4 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_11 G) (r11_6 G r6_11) (r6_4 G r4_6) r4_8 (r8_9 G) (r9_5 G r5_9) (r5_2 G r2_5))
          · rcases e39 G with r4_9|b4_9
            · rcases e40 G with r4_10|b4_10
              · rcases e16 G with r1_8|b1_8
                · rcases e2 G with r0_4|b0_4
                  · rcases e41 G with r4_11|b4_11
                    · exact Or.inl (fast9 148721838415905 0 1 8 9 5 3 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_5 G r5_9) (r5_3 G r3_5) r3_10 (r10_11 G) (r11_4 G r4_11) (r4_0 G r0_4))
                    · exact Or.inr (fast10 113977699140385 0 1 2 5 4 11 10 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_5 (b5_4 G) b4_11 (b11_10 G) (b10_7 G b7_10) b7_8 (b8_9 G) (b9_0 G b0_9))
                  · exact Or.inr (fast10 57176057608225 0 1 11 10 7 6 3 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_5 (b5_4 G) (b4_0 G b0_4))
                · exact Or.inr (fast10 130469630849665 0 2 3 6 7 10 11 1 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_6 (b6_7 G) b7_10 (b10_11 G) (b11_1 G b1_11) b1_8 (b8_9 G) (b9_0 G b0_9))
              · exact Or.inr (fast10 130470373557025 0 1 2 5 4 10 11 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_5 (b5_4 G) b4_10 (b10_11 G) (b11_7 G b7_11) b7_8 (b8_9 G) (b9_0 G b0_9))
            · exact Or.inr (fast10 186261998732065 0 1 2 5 4 9 8 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_5 (b5_4 G) b4_9 (b9_8 G) (b8_7 G b7_8) b7_10 (b10_11 G) (b11_0 G b0_11))
        · exact Or.inr (fast10 113977778520865 0 1 2 3 6 11 10 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_6 b6_11 (b11_10 G) (b10_7 G b7_10) b7_8 (b8_9 G) (b9_0 G b0_9))
    · rcases e28 G with r3_4|b3_4
      · rcases e41 G with r4_11|b4_11
        · rcases e20 G with r2_4|b2_4
          · rcases e40 G with r4_10|b4_10
            · rcases e47 G with r5_11|b5_11
              · rcases e37 G with r4_7|b4_7
                · rcases e21 G with r2_5|b2_5
                  · rcases e53 G with r7_9|b7_9
                    · exact Or.inl (fast9 148804520321280 2 3 4 7 9 8 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 r4_7 r7_9 (r9_8 G) r8_10 (r10_11 G) (r11_5 G r5_11) (r5_2 G r2_5))
                    · rcases e48 G with r6_8|b6_8
                      · exact Or.inl (fast9 148461006823680 2 3 4 7 6 8 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 r4_7 (r7_6 G) r6_8 r8_10 (r10_11 G) (r11_5 G r5_11) (r5_2 G r2_5))
                      · exact Or.inr (fast10 186326502621985 0 1 2 3 6 8 9 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_6 b6_8 (b8_9 G) (b9_7 G b7_9) b7_10 (b10_11 G) (b11_0 G b0_11))
                  · exact Or.inr (fast10 53503573649185 0 1 11 7 6 3 2 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_7 G b7_11) (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_5 b5_8 (b8_9 G) (b9_0 G b0_9))
                · exact Or.inr (fast10 727552836385 0 1 2 3 6 7 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_8 (b8_9 G) (b9_0 G b0_9))
              · exact Or.inr (fast10 123872854688545 0 1 2 3 6 7 11 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_6 (b6_7 G) b7_11 (b11_5 G b5_11) b5_8 (b8_9 G) (b9_0 G b0_9))
            · exact Or.inr (fast10 7324337373985 0 1 2 6 7 10 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_6 (b6_7 G) b7_10 (b10_4 G b4_10) (b4_5 G) b5_8 (b8_9 G) (b9_0 G b0_9))
          · exact Or.inr (fast10 726730757665 0 1 7 6 3 2 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_4 (b4_5 G) b5_8 (b8_9 G) (b9_0 G b0_9))
        · exact Or.inr (fast10 106280383873825 0 1 2 6 7 11 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_6 (b6_7 G) b7_11 (b11_4 G b4_11) (b4_5 G) b5_8 (b8_9 G) (b9_0 G b0_9))
      · exact Or.inr (fast10 727015973665 0 1 2 7 6 3 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_7 (b7_6 G) (b6_3 G b3_6) b3_4 (b4_5 G) b5_8 (b8_9 G) (b9_0 G b0_9))

theorem b910_420 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (r8_10 : G.red 8 10) (r5_9 : G.red 5 9) (b7_11 : G.blue 7 11) (b1_7 : G.blue 1 7) (r3_10 : G.red 3 10) (b2_7 : G.blue 2 7) (r4_8 : G.red 4 8) (b1_2 : G.blue 1 2) (b2_6 : G.blue 2 6) (r3_8 : G.red 3 8) (b0_11 : G.blue 0 11) (b3_5 : G.blue 3 5) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e40 G with r4_10|b4_10
  · rcases e2 G with r0_4|b0_4
    · rcases e19 G with r1_11|b1_11
      · exact Or.inl (fast9 57681419784225 0 1 11 10 3 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_3 G r3_10) r3_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
      · rcases e50 G with r6_10|b6_10
        · rcases e5 G with r0_7|b0_7
          · exact Or.inl (fast9 7995487576065 0 4 5 9 8 3 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) r5_9 (r9_8 G) (r8_3 G r3_8) r3_10 (r10_6 G r6_10) (r6_7 G) (r7_0 G r0_7))
          · rcases e57 G with r8_11|b8_11
            · rcases e11 G with r1_3|b1_3
              · exact Or.inl (fast9 92865791864865 0 1 3 10 11 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
              · rcases e14 G with r1_6|b1_6
                · exact Or.inl (fast9 4904911982625 0 1 6 10 3 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_10 (r10_3 G r3_10) r3_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
                · rcases e52 G with r7_8|b7_8
                  · rcases e25 G with r2_9|b2_9
                    · exact Or.inl (fast9 7229596442880 2 3 8 7 6 10 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_7 G r7_8) (r7_6 G) r6_10 (r10_4 G r4_10) (r4_5 G) r5_9 (r9_2 G r2_9))
                    · rcases e41 G with r4_11|b4_11
                      · rcases e21 G with r2_5|b2_5
                        · exact Or.inl (fast9 129756424577280 2 3 8 7 6 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_7 G r7_8) (r7_6 G) r6_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) (r5_2 G r2_5))
                        · rcases e58 G with r9_10|b9_10
                          · rcases e27 G with r2_11|b2_11
                            · exact Or.inl (fast9 167413653315840 2 3 8 9 5 4 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_6 r6_10 (r10_11 G) (r11_2 G r2_11))
                            · rcases e16 G with r1_8|b1_8
                              · exact Or.inl (fast9 7092157612065 0 1 8 7 6 10 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_7 G r7_8) (r7_6 G) r6_10 (r10_9 G r9_10) (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
                              · rcases e39 G with r4_9|b4_9
                                · rcases e49 G with r6_9|b6_9
                                  · exact Or.inl (fast9 150986159493120 3 8 7 6 9 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_8 (r8_7 G r7_8) (r7_6 G) r6_9 (r9_5 G r5_9) (r5_4 G) r4_11 (r11_10 G) (r10_3 G r3_10))
                                  · rcases e46 G with r5_10|b5_10
                                    · rcases e12 G with r1_4|b1_4
                                      · rcases e8 G with r0_10|b0_10
                                        · exact Or.inl (fast9 10266989494305 0 1 4 5 9 8 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) r6_10 (r10_0 G r0_10))
                                        · exact Or.inr (fast10 169760847311425 0 2 3 1 8 9 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) (b3_1 G b1_3) b1_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
                                      · exact Or.inr (fast10 176405451331105 0 1 4 5 3 2 9 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_9 (b9_6 G b6_9) (b6_7 G) b7_11 (b11_0 G b0_11))
                                    · exact Or.inr (fast10 186161943311905 0 1 7 6 9 2 3 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_9 (b9_2 G b2_9) (b2_3 G) b3_5 b5_10 (b10_11 G) (b11_0 G b0_11))
                                · exact Or.inr (fast10 176212180010785 0 1 8 9 4 5 2 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_2 G b2_5) b2_6 (b6_7 G) b7_11 (b11_0 G b0_11))
                          · rcases e44 G with r5_8|b5_8
                            · rcases e39 G with r4_9|b4_9
                              · rcases e42 G with r5_6|b5_6
                                · rcases e37 G with r4_7|b4_7
                                  · exact Or.inl (fast9 150849540526080 3 8 9 5 6 7 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_8 (r8_9 G) (r9_5 G r5_9) r5_6 (r6_7 G) (r7_4 G r4_7) r4_11 (r11_10 G) (r10_3 G r3_10))
                                  · exact Or.inr (fast10 186368351602465 0 1 6 7 4 5 2 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) (b5_2 G b2_5) b2_9 b9_10 (b10_11 G) (b11_0 G b0_11))
                                · exact Or.inr (fast10 186368098592545 0 1 7 6 5 3 2 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_5 G b5_6) (b5_3 G b3_5) (b3_2 G) b2_9 b9_10 (b10_11 G) (b11_0 G b0_11))
                              · exact Or.inr (fast10 167609493766945 0 1 2 3 5 4 9 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 (b5_4 G) b4_9 b9_10 (b10_11 G) (b11_7 G b7_11) (b7_0 G b0_7))
                            · exact Or.inr (fast10 167635263177505 0 1 2 3 5 8 9 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 b5_8 (b8_9 G) b9_10 (b10_11 G) (b11_7 G b7_11) (b7_0 G b0_7))
                      · rcases e18 G with r1_10|b1_10
                        · exact Or.inl (fast9 3806759288865 0 1 10 6 7 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_6 G r6_10) (r6_7 G) r7_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
                        · exact Or.inr (fast10 73670121060385 0 1 10 11 4 5 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_6 (b6_7 G) (b7_0 G b0_7))
                  · rcases e39 G with r4_9|b4_9
                    · rcases e25 G with r2_9|b2_9
                      · exact Or.inl (fast9 76497772028160 2 3 8 11 10 6 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 r8_11 (r11_10 G) (r10_6 G r6_10) (r6_4 G r4_6) (r4_5 G) r5_9 (r9_2 G r2_9))
                      · rcases e41 G with r4_11|b4_11
                        · rcases e46 G with r5_10|b5_10
                          · rcases e37 G with r4_7|b4_7
                            · rcases e47 G with r5_11|b5_11
                              · rcases e31 G with r3_7|b3_7
                                · exact Or.inl (fast9 151076067348480 3 7 6 4 5 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_9 (r9_8 G) r8_11 (r11_10 G) (r10_3 G r3_10))
                                · rcases e12 G with r1_4|b1_4
                                  · rcases e1 G with r0_3|b0_3
                                    · exact Or.inl (fast9 132310766948385 0 1 4 5 9 8 11 10 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_9 (r9_8 G) r8_11 (r11_10 G) (r10_3 G r3_10) (r3_0 G r0_3))
                                    · rcases e4 G with r0_6|b0_6
                                      · exact Or.inl (fast9 9165615624225 0 1 4 5 9 8 3 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_9 (r9_8 G) (r8_3 G r3_8) r3_10 (r10_6 G r6_10) (r6_0 G r0_6))
                                      · rcases e20 G with r2_4|b2_4
                                        · exact Or.inl (fast9 6887103340800 2 3 8 9 5 10 6 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_9 G) (r9_5 G r5_9) r5_10 (r10_6 G r6_10) (r6_7 G) (r7_4 G r4_7) (r4_2 G r2_4))
                                        · exact Or.inr (fast10 517984302625 0 1 3 5 4 2 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_5 (b5_4 G) (b4_2 G b2_4) b2_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
                                  · exact Or.inr (fast10 176439676851745 0 1 4 5 3 2 9 8 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_9 (b9_8 G) (b8_7 G b7_8) b7_11 (b11_0 G b0_11))
                              · exact Or.inr (fast10 176356785686305 0 1 6 7 8 9 2 3 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_5 b5_11 (b11_0 G b0_11))
                            · rcases e58 G with r9_10|b9_10
                              · rcases e26 G with r2_10|b2_10
                                · rcases e31 G with r3_7|b3_7
                                  · exact Or.inl (fast9 10411879768320 2 3 7 6 4 5 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_9 (r9_8 G) r8_10 (r10_2 G r2_10))
                                  · rcases e18 G with r1_10|b1_10
                                    · exact Or.inl (fast9 3805350024225 0 1 10 2 3 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_2 G r2_10) (r2_3 G) r3_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
                                    · exact Or.inr (fast10 185819197682305 0 2 3 5 4 7 6 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 (b5_4 G) b4_7 (b7_6 G) (b6_1 G b1_6) b1_10 (b10_11 G) (b11_0 G b0_11))
                                · exact Or.inr (fast10 185819197683745 0 1 3 5 4 7 6 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_5 (b5_4 G) b4_7 (b7_6 G) (b6_2 G b2_6) b2_10 (b10_11 G) (b11_0 G b0_11))
                              · exact Or.inr (fast10 186398980191265 0 1 3 2 6 7 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_6 (b6_7 G) b7_8 (b8_9 G) b9_10 (b10_11 G) (b11_0 G b0_11))
                          · exact Or.inr (fast10 186179056072225 0 1 7 8 9 2 3 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_5 b5_10 (b10_11 G) (b11_0 G b0_11))
                        · exact Or.inr (fast10 176283452012065 0 1 7 8 9 2 3 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_5 (b5_4 G) b4_11 (b11_0 G b0_11))
                    · exact Or.inr (fast10 176439678092065 0 1 2 3 5 4 9 8 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 (b5_4 G) b4_9 (b9_8 G) (b8_7 G b7_8) b7_11 (b11_0 G b0_11))
            · rcases e39 G with r4_9|b4_9
              · rcases e53 G with r7_9|b7_9
                · rcases e11 G with r1_3|b1_3
                  · exact Or.inl (fast9 9158598930465 0 1 3 8 9 7 6 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) r6_10 (r10_4 G r4_10) (r4_0 G r0_4))
                  · rcases e41 G with r4_11|b4_11
                    · rcases e27 G with r2_11|b2_11
                      · exact Or.inl (fast9 167483978031360 2 3 8 4 9 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_4 G r4_8) r4_9 (r9_7 G r7_9) (r7_6 G) r6_10 (r10_11 G) (r11_2 G r2_11))
                      · rcases e21 G with r2_5|b2_5
                        · exact Or.inl (fast9 7985797013760 2 3 8 9 7 6 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) r6_10 (r10_4 G r4_10) (r4_5 G) (r5_2 G r2_5))
                        · rcases e48 G with r6_8|b6_8
                          · exact Or.inl (fast9 150986411151360 3 8 6 7 9 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_8 (r8_6 G r6_8) (r6_7 G) r7_9 (r9_5 G r5_9) (r5_4 G) r4_11 (r11_10 G) (r10_3 G r3_10))
                          · rcases e46 G with r5_10|b5_10
                            · rcases e12 G with r1_4|b1_4
                              · rcases e1 G with r0_3|b0_3
                                · exact Or.inl (fast9 9141422886945 0 1 4 5 9 7 6 10 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_9 (r9_7 G r7_9) (r7_6 G) r6_10 (r10_3 G r3_10) (r3_0 G r0_3))
                                · rcases e8 G with r0_10|b0_10
                                  · exact Or.inl (fast9 10339395797025 0 1 4 6 7 9 8 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) r7_9 (r9_8 G) (r8_3 G r3_8) r3_10 (r10_0 G r0_10))
                                  · rcases e25 G with r2_9|b2_9
                                    · exact Or.inl (fast9 7230700396800 2 3 8 4 5 10 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_4 G r4_8) (r4_5 G) r5_10 (r10_6 G r6_10) (r6_7 G) r7_9 (r9_2 G r2_9))
                                    · exact Or.inr (fast10 169696422802465 0 1 3 2 9 8 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
                              · exact Or.inr (fast10 175962532828705 0 1 4 5 3 2 7 6 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_7 (b7_6 G) b6_8 b8_11 (b11_0 G b0_11))
                            · exact Or.inr (fast10 129779572425505 0 1 2 3 5 10 11 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 b5_10 (b10_11 G) (b11_8 G b8_11) (b8_6 G b6_8) (b6_7 G) (b7_0 G b0_7))
                    · rcases e17 G with r1_9|b1_9
                      · rcases e44 G with r5_8|b5_8
                        · exact Or.inl (fast9 6834459574305 0 1 9 7 6 10 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_7 G r7_9) (r7_6 G) r6_10 (r10_8 G r8_10) (r8_5 G r5_8) (r5_4 G) (r4_0 G r0_4))
                        · rcases e18 G with r1_10|b1_10
                          · exact Or.inl (fast9 3734340452385 0 1 10 3 8 9 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_3 G r3_10) r3_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
                          · exact Or.inr (fast10 73670121060385 0 1 10 11 4 5 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_6 (b6_7 G) (b7_0 G b0_7))
                      · exact Or.inr (fast10 88186960644385 0 1 9 8 11 4 5 3 2 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_11 (b11_4 G b4_11) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_7 (b7_0 G b0_7))
                · rcases e13 G with r1_5|b1_5
                  · rcases e41 G with r4_11|b4_11
                    · exact Or.inl (fast9 148730426253345 0 1 5 9 8 3 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_8 G) (r8_3 G r3_8) r3_10 (r10_11 G) (r11_4 G r4_11) (r4_0 G r0_4))
                    · exact Or.inr (fast10 123800827347745 0 1 2 3 5 4 11 8 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 (b5_4 G) b4_11 (b11_8 G b8_11) (b8_9 G) (b9_7 G b7_9) (b7_0 G b0_7))
                  · exact Or.inr (fast10 176512253838625 0 1 5 3 2 6 7 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_3 G b3_5) (b3_2 G) b2_6 (b6_7 G) b7_9 (b9_8 G) b8_11 (b11_0 G b0_11))
              · exact Or.inr (fast10 158847760483105 0 1 2 3 5 4 9 8 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 (b5_4 G) b4_9 (b9_8 G) b8_11 (b11_7 G b7_11) (b7_0 G b0_7))
        · rcases e52 G with r7_8|b7_8
          · rcases e41 G with r4_11|b4_11
            · rcases e12 G with r1_4|b1_4
              · rcases e25 G with r2_9|b2_9
                · exact Or.inl (fast9 3935641739520 2 3 10 8 7 6 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_8 G r8_10) (r8_7 G r7_8) (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_9 (r9_2 G r2_9))
                · rcases e6 G with r0_8|b0_8
                  · rcases e21 G with r2_5|b2_5
                    · exact Or.inl (fast9 4986464589345 0 1 4 10 3 2 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_10 (r10_3 G r3_10) (r3_2 G) r2_5 r5_9 (r9_8 G) (r8_0 G r0_8))
                    · rcases e11 G with r1_3|b1_3
                      · exact Or.inl (fast9 92947394998305 0 1 3 10 11 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) r5_9 (r9_8 G) (r8_0 G r0_8))
                      · rcases e58 G with r9_10|b9_10
                        · rcases e37 G with r4_7|b4_7
                          · rcases e14 G with r1_6|b1_6
                            · exact Or.inl (fast9 9316914757665 0 1 6 7 4 5 9 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_4 G r4_7) (r4_5 G) r5_9 r9_10 (r10_8 G r8_10) (r8_0 G r0_8))
                            · rcases e51 G with r6_11|b6_11
                              · exact Or.inl (fast9 113289510223905 0 1 4 7 6 11 10 3 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_7 (r7_6 G) r6_11 (r11_10 G) (r10_3 G r3_10) r3_8 (r8_0 G r0_8))
                              · rcases e46 G with r5_10|b5_10
                                · rcases e4 G with r0_6|b0_6
                                  · exact Or.inl (fast9 6973034790945 0 1 4 5 9 10 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_9 r9_10 (r10_8 G r8_10) (r8_7 G r7_8) (r7_6 G) (r6_0 G r0_6))
                                  · rcases e27 G with r2_11|b2_11
                                    · exact Or.inl (fast9 111089333536545 0 1 4 5 10 11 2 3 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) r3_8 (r8_0 G r0_8))
                                    · rcases e59 G with r9_11|b9_11
                                      · exact Or.inl (fast9 113631954173985 0 1 4 5 9 11 10 3 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_9 r9_11 (r11_10 G) (r10_3 G r3_10) r3_8 (r8_0 G r0_8))
                                      · rcases e39 G with r4_9|b4_9
                                        · rcases e44 G with r5_8|b5_8
                                          · rcases e3 G with r0_5|b0_5
                                            · exact Or.inl (fast9 9304318083105 0 1 4 6 7 8 9 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) r7_8 (r8_9 G) r9_10 (r10_5 G r5_10) (r5_0 G r0_5))
                                            · exact Or.inr (fast10 111532593682465 0 1 7 6 10 11 9 2 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_10 (b10_11 G) (b11_9 G b9_11) (b9_2 G b2_9) (b2_3 G) b3_5 (b5_0 G b0_5))
                                          · exact Or.inr (fast10 141246883447585 0 1 2 3 5 8 9 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 b5_8 (b8_9 G) b9_11 (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                                        · exact Or.inr (fast10 141221114037025 0 1 2 3 5 4 9 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 (b5_4 G) b4_9 b9_11 (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                                · rcases e49 G with r6_9|b6_9
                                  · exact Or.inl (fast9 76319539003425 0 1 4 11 10 9 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_11 (r11_10 G) (r10_9 G r9_10) (r9_6 G r6_9) (r6_7 G) r7_8 (r8_0 G r0_8))
                                  · exact Or.inr (fast10 186161943311905 0 1 7 6 9 2 3 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_9 (b9_2 G b2_9) (b2_3 G) b3_5 b5_10 (b10_11 G) (b11_0 G b0_11))
                          · exact Or.inr (fast10 185819484013345 0 1 2 3 5 4 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 (b5_4 G) b4_7 (b7_6 G) b6_10 (b10_11 G) (b11_0 G b0_11))
                        · rcases e42 G with r5_6|b5_6
                          · rcases e37 G with r4_7|b4_7
                            · exact Or.inl (fast9 150849540526080 3 8 9 5 6 7 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_8 (r8_9 G) (r9_5 G r5_9) r5_6 (r6_7 G) (r7_4 G r4_7) r4_11 (r11_10 G) (r10_3 G r3_10))
                            · exact Or.inr (fast10 185819484013345 0 1 2 3 5 4 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 (b5_4 G) b4_7 (b7_6 G) b6_10 (b10_11 G) (b11_0 G b0_11))
                          · exact Or.inr (fast10 186368098592545 0 1 7 6 5 3 2 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_5 G b5_6) (b5_3 G b3_5) (b3_2 G) b2_9 b9_10 (b10_11 G) (b11_0 G b0_11))
                  · rcases e42 G with r5_6|b5_6
                    · rcases e33 G with r3_9|b3_9
                      · exact Or.inl (fast9 150784581242880 3 9 8 7 6 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_5 G r5_6) (r5_4 G) r4_11 (r11_10 G) (r10_3 G r3_10))
                      · exact Or.inr (fast10 76528633284385 0 1 7 11 10 6 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_11 (b11_10 G) (b10_6 G b6_10) (b6_2 G b2_6) (b2_3 G) b3_9 (b9_8 G) (b8_0 G b0_8))
                    · exact Or.inr (fast10 53439147046945 0 1 11 7 6 5 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_7 G b7_11) (b7_6 G) (b6_5 G b5_6) (b5_3 G b3_5) (b3_2 G) b2_9 (b9_8 G) (b8_0 G b0_8))
              · exact Or.inr (fast10 185819482773025 0 1 4 5 3 2 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_7 (b7_6 G) b6_10 (b10_11 G) (b11_0 G b0_11))
            · exact Or.inr (fast10 111051555707425 0 1 7 6 10 11 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
          · rcases e39 G with r4_9|b4_9
            · rcases e17 G with r1_9|b1_9
              · rcases e41 G with r4_11|b4_11
                · rcases e37 G with r4_7|b4_7
                  · rcases e33 G with r3_9|b3_9
                    · rcases e51 G with r6_11|b6_11
                      · exact Or.inl (fast9 111259098365985 0 1 9 3 10 11 6 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) r3_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_4 G r4_7) (r4_0 G r0_4))
                      · rcases e44 G with r5_8|b5_8
                        · rcases e4 G with r0_6|b0_6
                          · exact Or.inl (fast9 229938511905 0 1 9 3 8 5 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) r3_8 (r8_5 G r5_8) (r5_4 G) r4_7 (r7_6 G) (r6_0 G r0_6))
                          · rcases e5 G with r0_7|b0_7
                            · exact Or.inl (fast9 230190170145 0 1 9 3 8 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) r3_8 (r8_5 G r5_8) (r5_4 G) r4_6 (r6_7 G) (r7_0 G r0_7))
                            · rcases e46 G with r5_10|b5_10
                              · rcases e27 G with r2_11|b2_11
                                · exact Or.inl (fast9 113455865087265 0 1 9 3 2 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) (r3_2 G) r2_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) (r4_0 G r0_4))
                                · rcases e14 G with r1_6|b1_6
                                  · exact Or.inl (fast9 7250749190160 1 6 7 4 5 10 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 (r6_7 G) (r7_4 G r4_7) (r4_5 G) r5_10 (r10_3 G r3_10) r3_8 (r8_9 G) (r9_1 G r1_9))
                                  · rcases e25 G with r2_9|b2_9
                                    · exact Or.inl (fast9 7928518628385 0 1 9 2 3 8 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) (r2_3 G) r3_8 r8_10 (r10_5 G r5_10) (r5_4 G) (r4_0 G r0_4))
                                    · rcases e47 G with r5_11|b5_11
                                      · exact Or.inl (fast9 129970014339105 0 1 9 3 8 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) r3_8 r8_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) (r4_0 G r0_4))
                                      · exact Or.inr (fast10 176356785686305 0 1 6 7 8 9 2 3 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_5 b5_11 (b11_0 G b0_11))
                              · rcases e25 G with r2_9|b2_9
                                · exact Or.inl (fast9 148665998595105 0 1 9 2 3 8 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) (r2_3 G) r3_8 r8_10 (r10_11 G) (r11_4 G r4_11) (r4_0 G r0_4))
                                · exact Or.inr (fast10 186179056072225 0 1 7 8 9 2 3 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_5 b5_10 (b10_11 G) (b11_0 G b0_11))
                        · exact Or.inr (fast10 185845253423905 0 1 2 3 5 8 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 b5_8 (b8_7 G b7_8) (b7_6 G) b6_10 (b10_11 G) (b11_0 G b0_11))
                    · exact Or.inr (fast10 186188845564705 0 1 2 3 9 8 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) b6_10 (b10_11 G) (b11_0 G b0_11))
                  · exact Or.inr (fast10 185819484013345 0 1 2 3 5 4 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 (b5_4 G) b4_7 (b7_6 G) b6_10 (b10_11 G) (b11_0 G b0_11))
                · exact Or.inr (fast10 111051555707425 0 1 7 6 10 11 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
              · rcases e41 G with r4_11|b4_11
                · rcases e1 G with r0_3|b0_3
                  · rcases e47 G with r5_11|b5_11
                    · rcases e12 G with r1_4|b1_4
                      · exact Or.inl (fast9 132302179110945 0 1 4 8 9 5 11 10 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_8 (r8_9 G) (r9_5 G r5_9) r5_11 (r11_10 G) (r10_3 G r3_10) (r3_0 G r0_3))
                      · exact Or.inr (fast10 185819482773025 0 1 4 5 3 2 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_7 (b7_6 G) b6_10 (b10_11 G) (b11_0 G b0_11))
                    · exact Or.inr (fast10 176146651055905 0 1 9 8 7 6 2 3 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_5 b5_11 (b11_0 G b0_11))
                  · exact Or.inr (fast10 113474512398625 0 1 9 8 7 11 10 6 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_7 G b7_8) b7_11 (b11_10 G) (b10_6 G b6_10) (b6_2 G b2_6) (b2_3 G) (b3_0 G b0_3))
                · exact Or.inr (fast10 111051555707425 0 1 7 6 10 11 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
            · exact Or.inr (fast10 176439678092065 0 1 2 3 5 4 9 8 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 (b5_4 G) b4_9 (b9_8 G) (b8_7 G b7_8) b7_11 (b11_0 G b0_11))
    · rcases e18 G with r1_10|b1_10
      · rcases e59 G with r9_11|b9_11
        · rcases e5 G with r0_7|b0_7
          · exact Or.inl (fast9 3661869023265 0 1 10 8 9 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_6 (r6_7 G) (r7_0 G r0_7))
          · rcases e48 G with r6_8|b6_8
            · rcases e31 G with r3_7|b3_7
              · exact Or.inl (fast9 132392959610880 3 7 6 4 5 9 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_9 r9_11 (r11_10 G) (r10_8 G r8_10) (r8_3 G r3_8))
              · rcases e50 G with r6_10|b6_10
                · rcases e21 G with r2_5|b2_5
                  · exact Or.inl (fast9 94845890208000 2 3 8 9 11 10 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_9 G) r9_11 (r11_10 G) (r10_6 G r6_10) (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5))
                  · rcases e16 G with r1_8|b1_8
                    · rcases e1 G with r0_3|b0_3
                      · exact Or.inl (fast9 132366602637345 0 1 8 4 5 9 11 10 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_4 G r4_8) (r4_5 G) r5_9 r9_11 (r11_10 G) (r10_3 G r3_10) (r3_0 G r0_3))
                      · rcases e4 G with r0_6|b0_6
                        · exact Or.inl (fast9 132366753595425 0 1 8 4 5 9 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_4 G r4_8) (r4_5 G) r5_9 r9_11 (r11_10 G) (r10_6 G r6_10) (r6_0 G r0_6))
                        · rcases e52 G with r7_8|b7_8
                          · exact Or.inl (fast9 151123598311440 1 8 7 6 4 5 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_8 (r8_7 G r7_8) (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_9 r9_11 (r11_10 G) (r10_1 G r1_10))
                          · rcases e58 G with r9_10|b9_10
                            · rcases e26 G with r2_10|b2_10
                              · exact Or.inl (fast9 151127087980800 2 3 8 6 4 5 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_6 G r6_8) (r6_4 G r4_6) (r4_5 G) r5_9 r9_11 (r11_10 G) (r10_2 G r2_10))
                              · rcases e39 G with r4_9|b4_9
                                · rcases e51 G with r6_11|b6_11
                                  · rcases e3 G with r0_5|b0_5
                                    · exact Or.inl (fast9 111063686725665 0 1 8 3 10 11 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_3 G r3_8) r3_10 (r10_11 G) (r11_6 G r6_11) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                                    · rcases e7 G with r0_9|b0_9
                                      · exact Or.inl (fast9 95189436137505 0 1 8 6 11 10 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_6 G r6_8) r6_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) r5_9 (r9_0 G r0_9))
                                      · exact Or.inr (fast10 130470372328705 0 4 5 3 2 10 11 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_10 (b10_11 G) (b11_7 G b7_11) b7_8 (b8_9 G) (b9_0 G b0_9))
                                  · exact Or.inr (fast10 92360966570785 0 1 2 10 11 6 7 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_3 G b3_7) b3_5 (b5_4 G) (b4_0 G b0_4))
                                · exact Or.inr (fast10 517985420065 0 1 2 3 5 4 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 (b5_4 G) b4_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
                            · exact Or.inr (fast10 186398899590145 0 4 5 2 3 7 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_7 b7_8 (b8_9 G) b9_10 (b10_11 G) (b11_0 G b0_11))
                    · rcases e53 G with r7_9|b7_9
                      · rcases e25 G with r2_9|b2_9
                        · rcases e1 G with r0_3|b0_3
                          · exact Or.inl (fast9 3781266020385 0 1 10 4 6 7 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_4 G r4_10) r4_6 (r6_7 G) r7_9 (r9_2 G r2_9) (r2_3 G) (r3_0 G r0_3))
                          · rcases e46 G with r5_10|b5_10
                            · exact Or.inl (fast9 7230700396800 2 3 8 4 5 10 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_4 G r4_8) (r4_5 G) r5_10 (r10_6 G r6_10) (r6_7 G) r7_9 (r9_2 G r2_9))
                            · rcases e51 G with r6_11|b6_11
                              · exact Or.inl (fast9 111684299792640 2 3 8 4 10 11 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_4 G r4_8) r4_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) r7_9 (r9_2 G r2_9))
                              · exact Or.inr (fast10 131942848283425 0 1 2 3 7 6 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 (b7_6 G) b6_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
                        · exact Or.inr (fast10 289752646945 0 1 8 9 2 6 7 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_2 G b2_9) b2_6 (b6_7 G) (b7_3 G b3_7) b3_5 (b5_4 G) (b4_0 G b0_4))
                      · exact Or.inr (fast10 289215776545 0 1 8 9 7 6 2 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_5 (b5_4 G) (b4_0 G b0_4))
                · exact Or.inr (fast10 75867218413345 0 1 7 11 10 6 2 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_11 (b11_10 G) (b10_6 G b6_10) (b6_2 G b2_6) (b2_3 G) b3_5 (b5_4 G) (b4_0 G b0_4))
            · rcases e25 G with r2_9|b2_9
              · rcases e50 G with r6_10|b6_10
                · rcases e31 G with r3_7|b3_7
                  · exact Or.inl (fast9 149079187595520 2 3 7 6 4 8 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) r4_8 r8_10 (r10_11 G) (r11_9 G r9_11) (r9_2 G r2_9))
                  · rcases e44 G with r5_8|b5_8
                    · exact Or.inl (fast9 149065535136000 2 3 8 5 4 6 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_5 G r5_8) (r5_4 G) r4_6 r6_10 (r10_11 G) (r11_9 G r9_11) (r9_2 G r2_9))
                    · rcases e58 G with r9_10|b9_10
                      · rcases e54 G with r7_10|b7_10
                        · exact Or.inl (fast9 149067124711680 2 3 8 4 6 7 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_4 G r4_8) r4_6 (r6_7 G) r7_10 (r10_11 G) (r11_9 G r9_11) (r9_2 G r2_9))
                        · exact Or.inr (fast10 185845505082145 0 1 2 3 5 8 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 b5_8 (b8_6 G b6_8) (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
                      · exact Or.inr (fast10 167635263177505 0 1 2 3 5 8 9 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 b5_8 (b8_9 G) b9_10 (b10_11 G) (b11_7 G b7_11) (b7_0 G b0_7))
                · exact Or.inr (fast10 75867218413345 0 1 7 11 10 6 2 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_11 (b11_10 G) (b10_6 G b6_10) (b6_2 G b2_6) (b2_3 G) b3_5 (b5_4 G) (b4_0 G b0_4))
              · exact Or.inr (fast10 434674239265 0 1 7 6 8 9 2 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_5 (b5_4 G) (b4_0 G b0_4))
        · rcases e52 G with r7_8|b7_8
          · rcases e6 G with r0_8|b0_8
            · rcases e50 G with r6_10|b6_10
              · rcases e25 G with r2_9|b2_9
                · exact Or.inl (fast9 3749514331425 0 1 10 3 2 9 5 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_3 G r3_10) (r3_2 G) r2_9 (r9_5 G r5_9) (r5_4 G) r4_8 (r8_0 G r0_8))
                · rcases e54 G with r7_10|b7_10
                  · exact Or.inl (fast9 3888110764065 0 1 10 7 6 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_7 G r7_10) (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_9 (r9_8 G) (r8_0 G r0_8))
                  · exact Or.inr (fast10 92772109027105 0 1 7 10 11 9 2 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_10 (b10_11 G) (b11_9 G b9_11) (b9_2 G b2_9) (b2_3 G) b3_5 (b5_4 G) (b4_0 G b0_4))
              · exact Or.inr (fast10 75867218413345 0 1 7 11 10 6 2 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_11 (b11_10 G) (b10_6 G b6_10) (b6_2 G b2_6) (b2_3 G) b3_5 (b5_4 G) (b4_0 G b0_4))
            · exact Or.inr (fast10 141400896324865 0 4 5 3 2 6 7 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_6 (b6_7 G) b7_11 (b11_9 G b9_11) (b9_8 G) (b8_0 G b0_8))
          · exact Or.inr (fast10 176576678479105 0 4 5 3 2 6 7 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_6 (b6_7 G) b7_8 (b8_9 G) b9_11 (b11_0 G b0_11))
      · exact Or.inr (fast10 73668732028705 0 1 10 11 7 6 2 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_5 (b5_4 G) (b4_0 G b0_4))
  · exact Or.inr (fast10 185818345399585 0 1 7 6 2 3 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_5 (b5_4 G) b4_10 (b10_11 G) (b11_0 G b0_11))

theorem b910_421 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (r8_10 : G.red 8 10) (r5_9 : G.red 5 9) (b7_11 : G.blue 7 11) (b1_7 : G.blue 1 7) (r3_10 : G.red 3 10) (b2_7 : G.blue 2 7) (r4_8 : G.red 4 8) (b1_2 : G.blue 1 2) (b2_6 : G.blue 2 6) (b3_8 : G.blue 3 8) (r0_9 : G.red 0 9) (r9_11 : G.red 9 11) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e46 G with r5_10|b5_10
  · rcases e14 G with r1_6|b1_6
    · rcases e1 G with r0_3|b0_3
      · exact Or.inl (fast9 9238530527265 0 1 6 4 5 9 8 10 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) r5_9 (r9_8 G) r8_10 (r10_3 G r3_10) (r3_0 G r0_3))
      · rcases e9 G with r0_11|b0_11
        · exact Or.inl (fast9 167568204890145 0 1 6 4 5 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) r5_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
        · rcases e54 G with r7_10|b7_10
          · exact Or.inl (fast9 6151523991585 0 1 6 7 10 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_10 (r10_5 G r5_10) (r5_4 G) r4_8 (r8_9 G) (r9_0 G r0_9))
          · rcases e42 G with r5_6|b5_6
            · exact Or.inl (fast9 149078369697825 0 1 6 5 4 8 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_5 G r5_6) (r5_4 G) r4_8 r8_10 (r10_11 G) (r11_9 G r9_11) (r9_0 G r0_9))
            · rcases e12 G with r1_4|b1_4
              · rcases e31 G with r3_7|b3_7
                · exact Or.inl (fast9 8350825930785 0 1 4 6 7 3 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) (r7_3 G r3_7) r3_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                · rcases e20 G with r2_4|b2_4
                  · exact Or.inl (fast9 8349467043105 0 1 6 4 2 3 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_2 G r2_4) (r2_3 G) r3_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                  · rcases e6 G with r0_8|b0_8
                    · exact Or.inl (fast9 132392422735905 0 1 6 4 5 9 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) r5_9 r9_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                    · exact Or.inr (fast10 185828326585345 0 8 3 2 4 5 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_8 (b8_3 G b3_8) (b3_2 G) b2_4 (b4_5 G) b5_6 (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
              · exact Or.inr (fast10 185819736646465 0 3 2 1 4 5 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 (b3_2 G) (b2_1 G b1_2) b1_4 (b4_5 G) b5_6 (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
    · rcases e5 G with r0_7|b0_7
      · rcases e18 G with r1_10|b1_10
        · exact Or.inl (fast9 3670456860705 0 1 10 5 9 8 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_5 G r5_10) r5_9 (r9_8 G) (r8_4 G r4_8) r4_6 (r6_7 G) (r7_0 G r0_7))
        · rcases e44 G with r5_8|b5_8
          · exact Or.inl (fast9 149078907551745 0 7 6 4 5 8 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_8 r8_10 (r10_11 G) (r11_9 G r9_11) (r9_0 G r0_9))
          · rcases e41 G with r4_11|b4_11
            · rcases e42 G with r5_6|b5_6
              · exact Or.inl (fast9 149078906568705 0 7 6 5 4 8 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_6 G) (r6_5 G r5_6) (r5_4 G) r4_8 r8_10 (r10_11 G) (r11_9 G r9_11) (r9_0 G r0_9))
              · exact Or.inr (fast10 73703089019425 0 1 10 11 7 6 5 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_5 G b5_6) b5_8 (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
            · exact Or.inr (fast10 87996421806625 0 1 6 7 11 4 5 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_4 G b4_11) (b4_5 G) b5_8 (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
      · rcases e13 G with r1_5|b1_5
        · rcases e20 G with r2_4|b2_4
          · exact Or.inl (fast9 8349419857185 0 1 5 4 2 3 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
          · rcases e58 G with r9_10|b9_10
            · rcases e31 G with r3_7|b3_7
              · exact Or.inl (fast9 9416266248225 0 1 5 4 6 7 3 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_7 G) (r7_3 G r3_7) r3_10 (r10_9 G r9_10) (r9_0 G r0_9))
              · rcases e8 G with r0_10|b0_10
                · rcases e52 G with r7_8|b7_8
                  · exact Or.inl (fast9 10477123141665 0 1 5 4 6 7 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_7 G) r7_8 (r8_9 G) r9_10 (r10_0 G r0_10))
                  · rcases e54 G with r7_10|b7_10
                    · exact Or.inl (fast9 8351114330145 0 1 5 4 6 7 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_7 G) r7_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                    · rcases e41 G with r4_11|b4_11
                      · rcases e53 G with r7_9|b7_9
                        · exact Or.inl (fast9 10412698632225 0 1 5 4 6 7 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_7 G) r7_9 (r9_8 G) r8_10 (r10_0 G r0_10))
                        · rcases e9 G with r0_11|b0_11
                          · rcases e24 G with r2_8|b2_8
                            · exact Or.inl (fast9 9436046587425 0 1 5 4 8 2 3 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_8 (r8_2 G r2_8) (r2_3 G) r3_10 (r10_9 G r9_10) (r9_0 G r0_9))
                            · rcases e42 G with r5_6|b5_6
                              · exact Or.inl (fast9 167632644145185 0 1 5 6 4 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_6 (r6_4 G r4_6) r4_8 (r8_9 G) r9_10 (r10_11 G) (r11_0 G r0_11))
                              · exact Or.inr (fast10 655574267425 0 1 6 5 4 2 3 8 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_5 G b5_6) (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_8 (b8_9 G) (b9_7 G b7_9) (b7_0 G b0_7))
                          · exact Or.inr (fast10 186326469071905 0 1 6 2 3 8 9 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_2 G b2_6) (b2_3 G) b3_8 (b8_9 G) (b9_7 G b7_9) b7_10 (b10_11 G) (b11_0 G b0_11))
                      · rcases e29 G with r3_5|b3_5
                        · rcases e17 G with r1_9|b1_9
                          · rcases e49 G with r6_9|b6_9
                            · rcases e27 G with r2_11|b2_11
                              · exact Or.inl (fast9 115964120155425 0 1 5 3 2 11 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_11 (r11_9 G r9_11) (r9_8 G) r8_10 (r10_0 G r0_10))
                              · rcases e6 G with r0_8|b0_8
                                · exact Or.inl (fast9 132392454193185 0 1 5 4 6 9 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 r6_9 r9_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                                · exact Or.inr (fast10 111094748649505 0 1 6 7 10 11 4 2 3 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_10 (b10_11 G) (b11_4 G b4_11) (b4_2 G b2_4) (b2_3 G) b3_8 (b8_0 G b0_8))
                            · rcases e9 G with r0_11|b0_11
                              · exact Or.inl (fast9 167349112369185 0 1 9 8 4 5 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) (r5_3 G r3_5) r3_10 (r10_11 G) (r11_0 G r0_11))
                              · exact Or.inr (fast10 186253521732385 0 1 2 3 8 9 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
                          · exact Or.inr (fast10 150859116140065 0 1 9 8 3 2 4 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_4 b4_11 (b11_10 G) (b10_7 G b7_10) (b7_0 G b0_7))
                        · exact Or.inr (fast10 150635834463265 0 1 6 2 3 5 4 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_2 G b2_6) (b2_3 G) b3_5 (b5_4 G) b4_11 (b11_10 G) (b10_7 G b7_10) (b7_0 G b0_7))
                · rcases e53 G with r7_9|b7_9
                  · rcases e47 G with r5_11|b5_11
                    · rcases e42 G with r5_6|b5_6
                      · rcases e24 G with r2_8|b2_8
                        · exact Or.inl (fast9 9436046587425 0 1 5 4 8 2 3 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_8 (r8_2 G r2_8) (r2_3 G) r3_10 (r10_9 G r9_10) (r9_0 G r0_9))
                        · rcases e41 G with r4_11|b4_11
                          · exact Or.inl (fast9 113902603272225 0 1 5 6 4 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_6 (r6_4 G r4_6) r4_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                          · rcases e29 G with r3_5|b3_5
                            · rcases e48 G with r6_8|b6_8
                              · exact Or.inl (fast9 149078402138145 0 1 5 4 6 8 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 r6_8 r8_10 (r10_11 G) (r11_9 G r9_11) (r9_0 G r0_9))
                              · exact Or.inr (fast10 169347138479905 0 1 7 6 8 3 2 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_8 (b8_3 G b3_8) (b3_2 G) b2_4 b4_11 (b11_10 G) (b10_0 G b0_10))
                            · exact Or.inr (fast10 169326207853345 0 1 2 6 7 3 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_6 (b6_7 G) (b7_3 G b3_7) b3_5 (b5_4 G) b4_11 (b11_10 G) (b10_0 G b0_10))
                      · exact Or.inr (fast10 169326993045025 0 1 6 5 4 2 3 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_5 G b5_6) (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_7 b7_11 (b11_10 G) (b10_0 G b0_10))
                    · exact Or.inr (fast10 169325923620385 0 1 6 7 3 2 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_4 (b4_5 G) b5_11 (b11_10 G) (b10_0 G b0_10))
                  · exact Or.inr (fast10 169833794655265 0 1 6 2 3 8 9 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_2 G b2_6) (b2_3 G) b3_8 (b8_9 G) (b9_7 G b7_9) b7_11 (b11_10 G) (b10_0 G b0_10))
            · exact Or.inr (fast10 167635308270625 0 1 6 2 3 8 9 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_2 G b2_6) (b2_3 G) b3_8 (b8_9 G) b9_10 (b10_11 G) (b11_7 G b7_11) (b7_0 G b0_7))
        · rcases e58 G with r9_10|b9_10
          · rcases e39 G with r4_9|b4_9
            · rcases e31 G with r3_7|b3_7
              · rcases e27 G with r2_11|b2_11
                · exact Or.inl (fast9 167607682801920 2 3 7 6 4 5 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_9 r9_10 (r10_11 G) (r11_2 G r2_11))
                · rcases e49 G with r6_9|b6_9
                  · rcases e24 G with r2_8|b2_8
                    · exact Or.inl (fast9 9316663107840 2 3 7 6 4 5 9 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_9 r9_10 (r10_8 G r8_10) (r8_2 G r2_8))
                    · rcases e21 G with r2_5|b2_5
                      · exact Or.inl (fast9 9303781351680 2 3 7 6 4 8 9 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) r4_8 (r8_9 G) r9_10 (r10_5 G r5_10) (r5_2 G r2_5))
                      · rcases e26 G with r2_10|b2_10
                        · exact Or.inl (fast9 10411879768320 2 3 7 6 4 5 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_9 (r9_8 G) r8_10 (r10_2 G r2_10))
                        · rcases e44 G with r5_8|b5_8
                          · exact Or.inl (fast9 151140491857920 3 7 6 4 5 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_8 (r8_9 G) r9_11 (r11_10 G) (r10_3 G r3_10))
                          · rcases e12 G with r1_4|b1_4
                            · exact Or.inl (fast9 6118051110945 0 1 4 5 10 3 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_10 (r10_3 G r3_10) r3_7 (r7_6 G) r6_9 (r9_0 G r0_9))
                            · exact Or.inr (fast10 167149931030305 0 1 4 5 8 3 2 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 (b8_3 G b3_8) (b3_2 G) b2_10 (b10_11 G) (b11_7 G b7_11) (b7_0 G b0_7))
                  · rcases e47 G with r5_11|b5_11
                    · exact Or.inl (fast9 115964709703680 3 7 6 4 5 11 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_11 (r11_9 G r9_11) (r9_8 G) r8_10 (r10_3 G r3_10))
                    · exact Or.inr (fast10 70951403283745 0 1 5 11 2 3 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_11 (b11_2 G b2_11) (b2_3 G) b3_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
              · rcases e53 G with r7_9|b7_9
                · rcases e21 G with r2_5|b2_5
                  · exact Or.inl (fast9 3661050159360 2 3 10 8 9 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_8 G r8_10) (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5))
                  · rcases e57 G with r8_11|b8_11
                    · rcases e11 G with r1_3|b1_3
                      · exact Or.inl (fast9 5018792374305 0 1 3 10 5 4 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_10 (r10_5 G r5_10) (r5_4 G) r4_6 (r6_7 G) r7_9 (r9_0 G r0_9))
                      · rcases e8 G with r0_10|b0_10
                        · rcases e16 G with r1_8|b1_8
                          · exact Or.inl (fast9 151128709005345 0 1 8 4 6 7 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_4 G r4_8) r4_6 (r6_7 G) r7_9 r9_11 (r11_10 G) (r10_0 G r0_10))
                          · rcases e40 G with r4_10|b4_10
                            · rcases e19 G with r1_11|b1_11
                              · exact Or.inl (fast9 63034668613665 0 1 11 8 9 7 6 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_8 G r8_11) (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_4 G r4_6) r4_10 (r10_0 G r0_10))
                              · rcases e2 G with r0_4|b0_4
                                · rcases e30 G with r3_6|b3_6
                                  · exact Or.inl (fast9 150938880184320 3 6 7 9 5 4 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_6 (r6_7 G) r7_9 (r9_5 G r5_9) (r5_4 G) r4_8 r8_11 (r11_10 G) (r10_3 G r3_10))
                                  · rcases e18 G with r1_10|b1_10
                                    · exact Or.inl (fast9 74309494505505 0 1 10 11 8 4 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_8 G r8_11) (r8_4 G r4_8) r4_6 (r6_7 G) r7_9 (r9_0 G r0_9))
                                    · rcases e25 G with r2_9|b2_9
                                      · exact Or.inl (fast9 74309494513920 2 3 10 11 8 4 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_11 G) (r11_8 G r8_11) (r8_4 G r4_8) r4_6 (r6_7 G) r7_9 (r9_2 G r2_9))
                                      · exact Or.inr (fast10 74321556961825 0 1 10 11 7 6 3 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_3 G b3_6) b3_8 (b8_9 G) (b9_2 G b2_9) (b2_0 G b0_2))
                                · rcases e17 G with r1_9|b1_9
                                  · exact Or.inl (fast9 150870474227745 0 1 9 7 6 4 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_7 G r7_9) (r7_6 G) (r6_4 G r4_6) r4_8 r8_11 (r11_10 G) (r10_0 G r0_10))
                                  · exact Or.inr (fast10 225076467745 0 1 9 8 3 7 6 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_3 G b3_8) b3_7 (b7_6 G) (b6_2 G b2_6) b2_5 (b5_4 G) (b4_0 G b0_4))
                            · exact Or.inr (fast10 167141343446305 0 1 8 3 2 5 4 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_3 G b3_8) (b3_2 G) b2_5 (b5_4 G) b4_10 (b10_11 G) (b11_7 G b7_11) (b7_0 G b0_7))
                        · rcases e28 G with r3_4|b3_4
                          · rcases e48 G with r6_8|b6_8
                            · exact Or.inl (fast9 150939481804800 3 4 5 9 7 6 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_4 (r4_5 G) r5_9 (r9_7 G r7_9) (r7_6 G) r6_8 r8_11 (r11_10 G) (r10_3 G r3_10))
                            · exact Or.inr (fast10 169352828572705 0 1 5 2 3 8 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_2 G b2_5) (b2_3 G) b3_8 (b8_6 G b6_8) (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
                          · exact Or.inr (fast10 169327061120545 0 1 3 4 5 2 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_4 (b4_5 G) (b5_2 G b2_5) b2_6 (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
                    · rcases e40 G with r4_10|b4_10
                      · rcases e2 G with r0_4|b0_4
                        · rcases e11 G with r1_3|b1_3
                          · exact Or.inl (fast9 5018792374305 0 1 3 10 5 4 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_10 (r10_5 G r5_10) (r5_4 G) r4_6 (r6_7 G) r7_9 (r9_0 G r0_9))
                          · rcases e19 G with r1_11|b1_11
                            · exact Or.inl (fast9 57795350495265 0 1 11 10 5 4 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) r4_6 (r6_7 G) r7_9 (r9_0 G r0_9))
                            · rcases e17 G with r1_9|b1_9
                              · rcases e50 G with r6_10|b6_10
                                · rcases e24 G with r2_8|b2_8
                                  · exact Or.inl (fast9 7919928698145 0 1 9 8 2 3 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) r3_10 (r10_5 G r5_10) (r5_4 G) (r4_0 G r0_4))
                                  · rcases e41 G with r4_11|b4_11
                                    · rcases e16 G with r1_8|b1_8
                                      · exact Or.inl (fast9 7230700388385 0 1 8 4 5 10 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_4 G r4_8) (r4_5 G) r5_10 (r10_6 G r6_10) (r6_7 G) r7_9 (r9_0 G r0_9))
                                      · rcases e27 G with r2_11|b2_11
                                        · exact Or.inl (fast9 146458385409825 0 1 9 8 10 3 2 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_3 G r3_10) (r3_2 G) r2_11 (r11_4 G r4_11) (r4_0 G r0_4))
                                        · rcases e37 G with r4_7|b4_7
                                          · rcases e3 G with r0_5|b0_5
                                            · exact Or.inl (fast9 132148721221665 0 1 9 7 6 4 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_7 G r7_9) (r7_6 G) (r6_4 G r4_6) r4_11 (r11_10 G) (r10_5 G r5_10) (r5_0 G r0_5))
                                            · rcases e20 G with r2_4|b2_4
                                              · exact Or.inl (fast9 6804386445345 0 1 9 7 6 10 3 2 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_7 G r7_9) (r7_6 G) r6_10 (r10_3 G r3_10) (r3_2 G) r2_4 (r4_0 G r0_4))
                                              · exact Or.inr (fast10 87987835205665 0 1 6 7 11 8 3 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_8 G b8_11) (b8_3 G b3_8) (b3_2 G) b2_4 (b4_5 G) (b5_0 G b0_5))
                                          · rcases e18 G with r1_10|b1_10
                                            · rcases e3 G with r0_5|b0_5
                                              · exact Or.inl (fast9 132148721221665 0 1 9 7 6 4 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_7 G r7_9) (r7_6 G) (r6_4 G r4_6) r4_11 (r11_10 G) (r10_5 G r5_10) (r5_0 G r0_5))
                                              · exact Or.inr (fast10 52796014024225 0 1 11 8 3 2 6 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_8 G b8_11) (b8_3 G b3_8) (b3_2 G) b2_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) (b5_0 G b0_5))
                                            · exact Or.inr (fast10 73691447256865 0 1 10 11 8 3 2 5 4 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_8 G b8_11) (b8_3 G b3_8) (b3_2 G) b2_5 (b5_4 G) b4_7 (b7_0 G b0_7))
                                    · exact Or.inr (fast10 87989538813985 0 1 5 4 11 8 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_8 G b8_11) (b8_3 G b3_8) (b3_2 G) b2_6 (b6_7 G) (b7_0 G b0_7))
                                · exact Or.inr (fast10 131970003653665 0 1 5 2 3 8 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_2 G b2_5) (b2_3 G) b3_8 b8_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_0 G b0_7))
                              · rcases e41 G with r4_11|b4_11
                                · rcases e50 G with r6_10|b6_10
                                  · rcases e16 G with r1_8|b1_8
                                    · exact Or.inl (fast9 7230700388385 0 1 8 4 5 10 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_4 G r4_8) (r4_5 G) r5_10 (r10_6 G r6_10) (r6_7 G) r7_9 (r9_0 G r0_9))
                                    · rcases e20 G with r2_4|b2_4
                                      · rcases e30 G with r3_6|b3_6
                                        · exact Or.inl (fast9 148778798096640 2 3 6 7 9 5 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_7 G) r7_9 (r9_5 G r5_9) r5_10 (r10_11 G) (r11_4 G r4_11) (r4_2 G r2_4))
                                        · rcases e47 G with r5_11|b5_11
                                          · exact Or.inl (fast9 126857572327680 2 3 10 6 7 9 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_6 G r6_10) (r6_7 G) r7_9 r9_11 (r11_5 G r5_11) (r5_4 G) (r4_2 G r2_4))
                                          · exact Or.inr (fast10 88187110197025 0 1 9 8 11 5 2 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_11 (b11_5 G b5_11) (b5_2 G b2_5) (b2_3 G) b3_6 (b6_7 G) (b7_0 G b0_7))
                                      · rcases e3 G with r0_5|b0_5
                                        · rcases e42 G with r5_6|b5_6
                                          · exact Or.inl (fast9 57610419175425 0 4 11 10 8 9 7 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 r4_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_5 G r5_6) (r5_0 G r0_5))
                                          · exact Or.inr (fast10 226182518305 0 1 9 8 3 2 4 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_4 (b4_5 G) b5_6 (b6_7 G) (b7_0 G b0_7))
                                        · exact Or.inr (fast10 87987835205665 0 1 6 7 11 8 3 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_8 G b8_11) (b8_3 G b3_8) (b3_2 G) b2_4 (b4_5 G) (b5_0 G b0_5))
                                  · exact Or.inr (fast10 131970003653665 0 1 5 2 3 8 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_2 G b2_5) (b2_3 G) b3_8 b8_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_0 G b0_7))
                                · exact Or.inr (fast10 87989538813985 0 1 5 4 11 8 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_8 G b8_11) (b8_3 G b3_8) (b3_2 G) b2_6 (b6_7 G) (b7_0 G b0_7))
                        · exact Or.inr (fast10 87987834222625 0 1 6 7 11 8 3 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_8 G b8_11) (b8_3 G b3_8) (b3_2 G) b2_5 (b5_4 G) (b4_0 G b0_4))
                      · exact Or.inr (fast10 111083426973985 0 1 5 4 10 11 8 3 2 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_11 G) (b11_8 G b8_11) (b8_3 G b3_8) (b3_2 G) b2_7 (b7_0 G b0_7))
                · rcases e40 G with r4_10|b4_10
                  · rcases e20 G with r2_4|b2_4
                    · rcases e11 G with r1_3|b1_3
                      · exact Or.inl (fast9 8349423055905 0 1 3 2 4 5 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_4 (r4_5 G) r5_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                      · rcases e19 G with r1_11|b1_11
                        · exact Or.inl (fast9 57793088804385 0 1 11 10 3 2 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) r2_4 (r4_5 G) r5_9 (r9_0 G r0_9))
                        · rcases e50 G with r6_10|b6_10
                          · rcases e43 G with r5_7|b5_7
                            · exact Or.inl (fast9 3815347134720 2 3 10 6 7 5 9 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_6 G r6_10) (r6_7 G) (r7_5 G r5_7) r5_9 (r9_8 G) (r8_4 G r4_8) (r4_2 G r2_4))
                            · rcases e52 G with r7_8|b7_8
                              · exact Or.inl (fast9 3669920129280 2 3 10 5 9 8 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_5 G r5_10) r5_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_4 G r4_6) (r4_2 G r2_4))
                              · rcases e18 G with r1_10|b1_10
                                · rcases e1 G with r0_3|b0_3
                                  · exact Or.inl (fast9 3667906762785 0 1 10 5 9 8 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_5 G r5_10) r5_9 (r9_8 G) (r8_4 G r4_8) (r4_2 G r2_4) (r2_3 G) (r3_0 G r0_3))
                                  · rcases e44 G with r5_8|b5_8
                                    · exact Or.inl (fast9 3951377663265 0 1 10 3 2 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_3 G r3_10) (r3_2 G) r2_4 (r4_5 G) r5_8 (r8_9 G) (r9_0 G r0_9))
                                    · rcases e41 G with r4_11|b4_11
                                      · rcases e2 G with r0_4|b0_4
                                        · rcases e47 G with r5_11|b5_11
                                          · exact Or.inl (fast9 144654506280225 0 1 10 3 2 4 5 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_3 G r3_10) (r3_2 G) r2_4 (r4_5 G) r5_11 (r11_9 G r9_11) (r9_0 G r0_9))
                                          · exact Or.inr (fast10 53212367333665 0 1 11 5 8 9 7 6 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_5 G b5_11) b5_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_2 G b2_6) (b2_3 G) (b3_0 G b0_3))
                                        · exact Or.inr (fast10 517100680225 0 1 3 2 6 7 9 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_6 (b6_7 G) b7_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) (b4_0 G b0_4))
                                      · exact Or.inr (fast10 88477940357665 0 1 5 4 11 7 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_7 G b7_11) b7_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                                · rcases e51 G with r6_11|b6_11
                                  · rcases e44 G with r5_8|b5_8
                                    · exact Or.inl (fast9 91701922832640 2 3 10 6 11 9 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_6 G r6_10) r6_11 (r11_9 G r9_11) (r9_8 G) (r8_5 G r5_8) (r5_4 G) (r4_2 G r2_4))
                                    · rcases e41 G with r4_11|b4_11
                                      · rcases e35 G with r3_11|b3_11
                                        · exact Or.inl (fast9 58780998508800 2 3 11 6 10 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_6 G r6_11) r6_10 (r10_8 G r8_10) (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_2 G r2_4))
                                        · exact Or.inr (fast10 74176383703585 0 1 10 11 3 8 9 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_3 G b3_11) b3_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_2 G b2_6) (b2_0 G b0_2))
                                      · exact Or.inr (fast10 88477940357665 0 1 5 4 11 7 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_7 G b7_11) b7_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                                  · exact Or.inr (fast10 74322882360865 0 1 10 11 6 2 3 8 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_6 G b6_11) (b6_2 G b2_6) (b2_3 G) b3_8 (b8_9 G) (b9_7 G b7_9) (b7_0 G b0_7))
                          · exact Or.inr (fast10 92876033792545 0 1 6 10 11 7 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_10 (b10_11 G) (b11_7 G b7_11) b7_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                    · rcases e9 G with r0_11|b0_11
                      · rcases e18 G with r1_10|b1_10
                        · rcases e52 G with r7_8|b7_8
                          · exact Or.inl (fast9 162209724629025 0 1 10 4 6 7 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_4 G r4_10) r4_6 (r6_7 G) r7_8 (r8_9 G) r9_11 (r11_0 G r0_11))
                          · rcases e47 G with r5_11|b5_11
                            · rcases e24 G with r2_8|b2_8
                              · exact Or.inl (fast9 3942788842785 0 1 10 3 2 8 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_3 G r3_10) (r3_2 G) r2_8 (r8_4 G r4_8) (r4_5 G) r5_9 (r9_0 G r0_9))
                              · rcases e49 G with r6_9|b6_9
                                · exact Or.inl (fast9 161989096046625 0 1 10 8 9 6 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_9 G) (r9_6 G r6_9) (r6_4 G r4_6) (r4_5 G) r5_11 (r11_0 G r0_11))
                                · exact Or.inr (fast10 582659368225 0 1 5 4 2 3 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
                            · rcases e54 G with r7_10|b7_10
                              · exact Or.inl (fast9 162179130458145 0 1 10 7 6 4 5 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_7 G r7_10) (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_9 r9_11 (r11_0 G r0_11))
                              · exact Or.inr (fast10 76383312189985 0 1 5 11 10 7 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_11 (b11_10 G) (b10_7 G b7_10) b7_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                        · exact Or.inr (fast10 169833746617360 1 5 4 2 3 8 9 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_8 (b8_9 G) (b9_7 G b7_9) b7_11 (b11_10 G) (b10_1 G b1_10))
                      · exact Or.inr (fast10 176504100381985 0 1 5 4 2 3 8 9 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_8 (b8_9 G) (b9_7 G b7_9) b7_11 (b11_0 G b0_11))
                  · exact Or.inr (fast10 132303794287120 1 2 3 8 9 7 11 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_8 (b8_9 G) (b9_7 G b7_9) b7_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) (b5_1 G b1_5))
            · exact Or.inr (fast10 372205975585 0 1 5 4 9 8 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_6 (b6_7 G) (b7_0 G b0_7))
          · exact Or.inr (fast10 167635308270625 0 1 6 2 3 8 9 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_2 G b2_6) (b2_3 G) b3_8 (b8_9 G) b9_10 (b10_11 G) (b11_7 G b7_11) (b7_0 G b0_7))
  · rcases e12 G with r1_4|b1_4
    · rcases e31 G with r3_7|b3_7
      · exact Or.inl (fast9 8350825930785 0 1 4 6 7 3 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) (r7_3 G r3_7) r3_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
      · rcases e9 G with r0_11|b0_11
        · rcases e21 G with r2_5|b2_5
          · exact Or.inl (fast9 8349420840225 0 1 4 5 2 3 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
          · rcases e49 G with r6_9|b6_9
            · rcases e54 G with r7_10|b7_10
              · exact Or.inl (fast9 167471348908065 0 1 4 5 9 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_9 (r9_6 G r6_9) (r6_7 G) r7_10 (r10_11 G) (r11_0 G r0_11))
              · rcases e39 G with r4_9|b4_9
                · rcases e17 G with r1_9|b1_9
                  · rcases e30 G with r3_6|b3_6
                    · exact Or.inl (fast9 167469469888545 0 1 4 5 9 6 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_9 (r9_6 G r6_9) (r6_3 G r3_6) r3_10 (r10_11 G) (r11_0 G r0_11))
                    · rcases e20 G with r2_4|b2_4
                      · exact Or.inl (fast9 165506564969505 0 1 4 2 3 10 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) (r2_3 G) r3_10 (r10_8 G r8_10) (r8_9 G) r9_11 (r11_0 G r0_11))
                      · rcases e25 G with r2_9|b2_9
                        · exact Or.inl (fast9 167469369226785 0 1 4 5 9 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_9 (r9_2 G r2_9) (r2_3 G) r3_10 (r10_11 G) (r11_0 G r0_11))
                        · exact Or.inr (fast10 93086557569280 2 4 5 10 11 7 6 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b2_4 (b4_5 G) b5_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_3 G b3_6) b3_8 (b8_9 G) (b9_2 G b2_9))
                  · rcases e3 G with r0_5|b0_5
                    · rcases e20 G with r2_4|b2_4
                      · exact Or.inl (fast9 7176900006945 0 1 4 2 3 10 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) (r2_3 G) r3_10 (r10_8 G r8_10) (r8_9 G) (r9_5 G r5_9) (r5_0 G r0_5))
                      · exact Or.inr (fast10 57900996658960 1 7 11 10 5 4 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 b7_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_8 (b8_9 G) (b9_1 G b1_9))
                    · exact Or.inr (fast10 10121218381345 0 1 9 8 3 2 6 7 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_6 (b6_7 G) b7_10 (b10_5 G b5_10) (b5_0 G b0_5))
                · exact Or.inr (fast10 4914253568545 0 1 7 10 5 4 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_10 (b10_5 G b5_10) (b5_4 G) b4_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
            · rcases e13 G with r1_5|b1_5
              · rcases e28 G with r3_4|b3_4
                · exact Or.inl (fast9 165506568179745 0 1 5 4 3 10 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_3 G r3_4) r3_10 (r10_8 G r8_10) (r8_9 G) r9_11 (r11_0 G r0_11))
                · exact Or.inr (fast10 370249595425 0 1 7 6 9 8 3 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_9 (b9_8 G) (b8_3 G b3_8) b3_4 (b4_5 G) (b5_2 G b2_5) (b2_0 G b0_2))
              · exact Or.inr (fast10 150995860468240 1 2 3 8 9 6 7 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) b7_11 (b11_10 G) (b10_5 G b5_10) (b5_1 G b1_5))
        · rcases e39 G with r4_9|b4_9
          · rcases e28 G with r3_4|b3_4
            · rcases e44 G with r5_8|b5_8
              · rcases e21 G with r2_5|b2_5
                · exact Or.inl (fast9 8349420840225 0 1 4 5 2 3 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                · rcases e53 G with r7_9|b7_9
                  · rcases e48 G with r6_8|b6_8
                    · exact Or.inl (fast9 151133006991360 3 4 5 8 6 7 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_4 (r4_5 G) r5_8 (r8_6 G r6_8) (r6_7 G) r7_9 r9_11 (r11_10 G) (r10_3 G r3_10))
                    · exact Or.inr (fast10 185839820760865 0 1 7 6 8 3 2 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_8 (b8_3 G b3_8) (b3_2 G) b2_5 b5_10 (b10_11 G) (b11_0 G b0_11))
                  · exact Or.inr (fast10 186114631558945 0 1 7 9 8 3 2 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_5 b5_10 (b10_11 G) (b11_0 G b0_11))
              · exact Or.inr (fast10 185848410694945 0 1 7 6 2 3 8 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_8 (b8_5 G b5_8) b5_10 (b10_11 G) (b11_0 G b0_11))
            · exact Or.inr (fast10 185818883253025 0 1 2 6 7 3 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_6 (b6_7 G) (b7_3 G b3_7) b3_4 (b4_5 G) b5_10 (b10_11 G) (b11_0 G b0_11))
          · exact Or.inr (fast10 186251265655585 0 1 2 3 8 9 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_10 (b10_11 G) (b11_0 G b0_11))
    · rcases e1 G with r0_3|b0_3
      · rcases e17 G with r1_9|b1_9
        · rcases e57 G with r8_11|b8_11
          · exact Or.inl (fast9 132173328125985 0 1 9 5 4 8 11 10 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_5 G r5_9) (r5_4 G) r4_8 r8_11 (r11_10 G) (r10_3 G r3_10) (r3_0 G r0_3))
          · exact Or.inr (fast10 92387585194000 1 4 5 10 11 8 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_5 G) b5_10 (b10_11 G) (b11_8 G b8_11) (b8_3 G b3_8) (b3_2 G) b2_6 (b6_7 G) (b7_1 G b1_7))
        · exact Or.inr (fast10 93086440130320 1 4 5 10 11 7 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_5 G) b5_10 (b10_11 G) (b11_7 G b7_11) (b7_2 G b2_7) (b2_3 G) b3_8 (b8_9 G) (b9_1 G b1_9))
      · exact Or.inr (fast10 111052692105505 0 1 4 5 10 11 7 6 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_2 G b2_6) (b2_3 G) (b3_0 G b0_3))

theorem b910_422 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (r8_10 : G.red 8 10) (r5_9 : G.red 5 9) (b7_11 : G.blue 7 11) (b1_7 : G.blue 1 7) (r3_10 : G.red 3 10) (_b2_7 : G.blue 2 7) (r4_8 : G.red 4 8) (b1_2 : G.blue 1 2) (b2_6 : G.blue 2 6) (b3_8 : G.blue 3 8) (r0_9 : G.red 0 9) (b9_11 : G.blue 9 11) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e13 G with r1_5|b1_5
  · rcases e50 G with r6_10|b6_10
    · rcases e8 G with r0_10|b0_10
      · rcases e20 G with r2_4|b2_4
        · exact Or.inl (fast9 8349419857185 0 1 5 4 2 3 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
        · rcases e54 G with r7_10|b7_10
          · exact Or.inl (fast9 8351114330145 0 1 5 4 6 7 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_7 G) r7_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
          · rcases e4 G with r0_6|b0_6
            · rcases e47 G with r5_11|b5_11
              · exact Or.inl (fast9 76519241613345 0 1 5 11 10 6 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_11 (r11_10 G) (r10_6 G r6_10) (r6_4 G r4_6) r4_8 (r8_9 G) (r9_0 G r0_9))
              · rcases e16 G with r1_8|b1_8
                · rcases e37 G with r4_7|b4_7
                  · exact Or.inl (fast9 8350862671905 0 1 5 4 7 6 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_7 (r7_6 G) r6_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                  · exact Or.inr (fast10 106069323192865 0 1 7 4 5 11 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_4 G b4_7) (b4_5 G) b5_11 (b11_9 G b9_11) (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                · rcases e37 G with r4_7|b4_7
                  · exact Or.inl (fast9 8350862671905 0 1 5 4 7 6 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_7 (r7_6 G) r6_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                  · exact Or.inr (fast10 106069323192865 0 1 7 4 5 11 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_4 G b4_7) (b4_5 G) b5_11 (b11_9 G b9_11) (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
            · exact Or.inr (fast10 132377770738465 0 1 2 3 8 9 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 (b8_9 G) b9_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
      · exact Or.inr (fast10 169905483703585 0 1 7 6 2 3 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_8 (b8_9 G) b9_11 (b11_10 G) (b10_0 G b0_10))
    · exact Or.inr (fast10 111566942935585 0 1 7 6 10 11 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
  · rcases e40 G with r4_10|b4_10
    · rcases e54 G with r7_10|b7_10
      · rcases e42 G with r5_6|b5_6
        · rcases e41 G with r4_11|b4_11
          · rcases e14 G with r1_6|b1_6
            · exact Or.inl (fast9 113902587543585 0 1 6 5 4 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_5 G r5_6) (r5_4 G) r4_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
            · rcases e20 G with r2_4|b2_4
              · exact Or.inl (fast9 3815095476480 2 3 10 7 6 5 9 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_7 G r7_10) (r7_6 G) (r6_5 G r5_6) r5_9 (r9_8 G) (r8_4 G r4_8) (r4_2 G r2_4))
              · exact Or.inr (fast10 141246880502800 1 5 4 2 3 8 9 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_8 (b8_9 G) b9_11 (b11_7 G b7_11) (b7_6 G) (b6_1 G b1_6))
          · exact Or.inr (fast10 70740949039120 1 5 4 11 9 8 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_11 (b11_9 G b9_11) (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_6 (b6_7 G) (b7_1 G b1_7))
        · exact Or.inr (fast10 106069924813345 0 1 5 6 7 11 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_6 (b6_7 G) b7_11 (b11_9 G b9_11) (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
      · rcases e14 G with r1_6|b1_6
        · rcases e20 G with r2_4|b2_4
          · exact Or.inl (fast9 8349467043105 0 1 6 4 2 3 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_2 G r2_4) (r2_3 G) r3_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
          · exact Or.inr (fast10 151142585816080 1 5 4 2 3 8 9 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_8 (b8_9 G) b9_11 (b11_10 G) (b10_7 G b7_10) (b7_1 G b1_7))
        · exact Or.inr (fast10 111567194593825 0 1 6 7 10 11 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
    · exact Or.inr (fast10 111566073928225 0 1 5 4 10 11 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))

theorem b910_423 (_b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (r8_10 : G.red 8 10) (r5_9 : G.red 5 9) (b7_11 : G.blue 7 11) (b1_7 : G.blue 1 7) (r3_10 : G.red 3 10) (b2_7 : G.blue 2 7) (r4_8 : G.red 4 8) (b1_2 : G.blue 1 2) (b2_6 : G.blue 2 6) (b3_8 : G.blue 3 8) (b0_9 : G.blue 0 9) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e51 G with r6_11|b6_11
  · rcases e18 G with r1_10|b1_10
    · rcases e3 G with r0_5|b0_5
      · exact Or.inl (fast9 74247193362465 0 1 10 11 6 4 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_6 G r6_11) (r6_4 G r4_6) r4_8 (r8_9 G) (r9_5 G r5_9) (r5_0 G r0_5))
      · rcases e37 G with r4_7|b4_7
        · rcases e47 G with r5_11|b5_11
          · rcases e5 G with r0_7|b0_7
            · exact Or.inl (fast9 126463573819425 0 1 10 8 4 5 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_4 G r4_8) (r4_5 G) r5_11 (r11_6 G r6_11) (r6_7 G) (r7_0 G r0_7))
            · rcases e28 G with r3_4|b3_4
              · rcases e4 G with r0_6|b0_6
                · exact Or.inl (fast9 3661617365025 0 1 10 8 9 5 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_7 (r7_6 G) (r6_0 G r0_6))
                · rcases e58 G with r9_10|b9_10
                  · rcases e21 G with r2_5|b2_5
                    · exact Or.inl (fast9 95137897324800 2 3 4 6 11 10 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 r4_6 r6_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_5 G r5_9) (r5_2 G r2_5))
                    · rcases e12 G with r1_4|b1_4
                      · rcases e24 G with r2_8|b2_8
                        · exact Or.inl (fast9 151066892186640 1 4 3 2 8 9 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_3 G r3_4) (r3_2 G) r2_8 (r8_9 G) (r9_5 G r5_9) r5_11 (r11_10 G) (r10_1 G r1_10))
                        · rcases e6 G with r0_8|b0_8
                          · exact Or.inl (fast9 111639092477985 0 1 4 3 10 11 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) r3_10 (r10_11 G) (r11_5 G r5_11) r5_9 (r9_8 G) (r8_0 G r0_8))
                          · rcases e40 G with r4_10|b4_10
                            · rcases e25 G with r2_9|b2_9
                              · exact Or.inl (fast9 113903690522880 2 3 4 7 6 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 r4_7 (r7_6 G) r6_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9))
                              · rcases e27 G with r2_11|b2_11
                                · exact Or.inl (fast9 161989127512320 2 3 10 8 9 5 4 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_8 G r8_10) (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_6 r6_11 (r11_2 G r2_11))
                                · rcases e39 G with r4_9|b4_9
                                  · rcases e52 G with r7_8|b7_8
                                    · exact Or.inl (fast9 150931177078800 1 4 5 9 8 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) r5_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) r6_11 (r11_10 G) (r10_1 G r1_10))
                                    · rcases e41 G with r4_11|b4_11
                                      · rcases e2 G with r0_4|b0_4
                                        · rcases e53 G with r7_9|b7_9
                                          · exact Or.inl (fast9 144398529134625 0 1 10 8 9 7 6 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_9 G) (r9_7 G r7_9) (r7_6 G) r6_11 (r11_4 G r4_11) (r4_0 G r0_4))
                                          · rcases e46 G with r5_10|b5_10
                                            · rcases e31 G with r3_7|b3_7
                                              · exact Or.inl (fast9 126445289029665 0 1 10 3 7 6 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_3 G r3_10) r3_7 (r7_6 G) r6_11 (r11_5 G r5_11) (r5_4 G) (r4_0 G r0_4))
                                              · rcases e50 G with r6_10|b6_10
                                                · rcases e16 G with r1_8|b1_8
                                                  · exact Or.inl (fast9 6887103332385 0 1 8 9 5 10 6 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_5 G r5_9) r5_10 (r10_6 G r6_10) (r6_7 G) (r7_4 G r4_7) (r4_0 G r0_4))
                                                  · rcases e20 G with r2_4|b2_4
                                                    · rcases e8 G with r0_10|b0_10
                                                      · rcases e48 G with r6_8|b6_8
                                                        · exact Or.inl (fast9 151002582024225 0 1 4 5 9 8 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_9 (r9_8 G) (r8_6 G r6_8) r6_11 (r11_10 G) (r10_0 G r0_10))
                                                        · rcases e43 G with r5_7|b5_7
                                                          · exact Or.inl (fast9 10412416499745 0 1 4 6 7 5 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) (r7_5 G r5_7) r5_9 (r9_8 G) r8_10 (r10_0 G r0_10))
                                                          · rcases e54 G with r7_10|b7_10
                                                            · rcases e17 G with r1_9|b1_9
                                                              · exact Or.inl (fast9 115657149775905 0 1 9 4 5 11 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_4 G r4_9) (r4_5 G) r5_11 (r11_6 G r6_11) (r6_7 G) r7_10 (r10_0 G r0_10))
                                                              · rcases e26 G with r2_10|b2_10
                                                                · rcases e1 G with r0_3|b0_3
                                                                  · exact Or.inl (fast9 8065953011745 0 1 4 5 9 8 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_9 (r9_8 G) r8_10 (r10_2 G r2_10) (r2_3 G) (r3_0 G r0_3))
                                                                  · rcases e11 G with r1_3|b1_3
                                                                    · exact Or.inl (fast9 10411007357985 0 1 3 2 4 5 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_4 (r4_5 G) r5_9 (r9_8 G) r8_10 (r10_0 G r0_10))
                                                                    · rcases e57 G with r8_11|b8_11
                                                                      · exact Or.inl (fast9 133410412757025 0 1 4 5 9 8 11 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_9 (r9_8 G) r8_11 (r11_6 G r6_11) r6_10 (r10_0 G r0_10))
                                                                      · rcases e42 G with r5_6|b5_6
                                                                        · exact Or.inl (fast9 10412164841505 0 1 4 7 6 5 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_7 (r7_6 G) (r6_5 G r5_6) r5_9 (r9_8 G) r8_10 (r10_0 G r0_10))
                                                                        · exact Or.inr (fast10 141465322796065 0 1 3 2 5 6 7 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_5 b5_6 (b6_7 G) b7_11 (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
                                                                · exact Or.inr (fast10 148659834476065 0 1 9 8 3 2 10 11 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_10 (b10_11 G) (b11_7 G b7_11) (b7_5 G b5_7) (b5_0 G b0_5))
                                                            · rcases e19 G with r1_11|b1_11
                                                              · exact Or.inl (fast9 63187632586785 0 1 11 6 4 5 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_6 G r6_11) (r6_4 G r4_6) (r4_5 G) r5_9 (r9_8 G) r8_10 (r10_0 G r0_10))
                                                              · exact Or.inr (fast10 57901930538785 0 1 11 10 7 3 2 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_7 G b7_10) (b7_3 G b3_7) (b3_2 G) b2_6 b6_8 (b8_9 G) (b9_0 G b0_9))
                                                      · rcases e49 G with r6_9|b6_9
                                                        · exact Or.inl (fast9 126804724088865 0 1 10 8 9 6 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_9 G) (r9_6 G r6_9) r6_11 (r11_5 G r5_11) (r5_4 G) (r4_0 G r0_4))
                                                        · exact Or.inr (fast10 169760847315745 0 1 2 3 8 9 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
                                                    · rcases e13 G with r1_5|b1_5
                                                      · exact Or.inl (fast9 6895691169825 0 1 5 9 8 10 6 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_8 G) r8_10 (r10_6 G r6_10) (r6_7 G) (r7_4 G r4_7) (r4_0 G r0_4))
                                                      · exact Or.inr (fast10 582407709985 0 1 5 4 2 3 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_0 G b0_6))
                                                · exact Or.inr (fast10 151068931539745 0 1 2 3 8 9 7 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 (b8_9 G) (b9_7 G b7_9) b7_11 (b11_10 G) (b10_6 G b6_10) (b6_0 G b0_6))
                                            · exact Or.inr (fast10 151068774253345 0 1 2 3 8 9 7 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 (b8_9 G) (b9_7 G b7_9) b7_11 (b11_10 G) (b10_5 G b5_10) (b5_0 G b0_5))
                                        · rcases e46 G with r5_10|b5_10
                                          · rcases e29 G with r3_5|b3_5
                                            · exact Or.inl (fast9 95138702561280 3 4 7 6 11 10 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_4 r4_7 (r7_6 G) r6_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_5 G r5_9) (r5_3 G r3_5))
                                            · exact Or.inr (fast10 443264173345 0 1 7 6 2 9 8 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_2 G b2_6) b2_9 (b9_8 G) (b8_3 G b3_8) b3_5 (b5_4 G) (b4_0 G b0_4))
                                          · exact Or.inr (fast10 131964490892065 0 1 2 3 8 7 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 (b8_7 G b7_8) b7_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
                                      · exact Or.inr (fast10 71095405610785 0 1 7 11 4 5 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_11 (b11_4 G b4_11) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_8 (b8_9 G) (b9_0 G b0_9))
                                  · exact Or.inr (fast10 580704101665 0 1 7 6 2 3 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_0 G b0_5))
                            · exact Or.inr (fast10 75910065068065 0 1 7 11 10 4 5 2 3 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_8 (b8_0 G b0_8))
                      · exact Or.inr (fast10 727294641985 0 5 4 1 7 6 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) (b4_1 G b1_4) b1_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_8 (b8_9 G) (b9_0 G b0_9))
                  · exact Or.inr (fast10 148870445155105 0 1 2 3 8 9 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 (b8_9 G) b9_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
              · rcases e49 G with r6_9|b6_9
                · rcases e25 G with r2_9|b2_9
                  · exact Or.inl (fast9 74287773262080 2 3 10 11 5 4 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) r4_7 (r7_6 G) r6_9 (r9_2 G r2_9))
                  · exact Or.inr (fast10 443265156385 0 1 7 6 2 9 8 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_2 G b2_6) b2_9 (b9_8 G) (b8_3 G b3_8) b3_4 (b4_5 G) (b5_0 G b0_5))
                · exact Or.inr (fast10 443550368545 0 1 2 7 6 9 8 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_7 (b7_6 G) b6_9 (b9_8 G) (b8_3 G b3_8) b3_4 (b4_5 G) (b5_0 G b0_5))
          · rcases e2 G with r0_4|b0_4
            · rcases e59 G with r9_11|b9_11
              · exact Or.inl (fast9 109214693916705 0 1 10 8 9 11 6 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_9 G) r9_11 (r11_6 G r6_11) (r6_7 G) (r7_4 G r4_7) (r4_0 G r0_4))
              · exact Or.inr (fast10 158910377911585 0 1 7 6 2 3 8 9 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_8 (b8_9 G) b9_11 (b11_5 G b5_11) (b5_0 G b0_5))
            · exact Or.inr (fast10 71096039802625 0 4 5 11 7 6 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) b5_11 (b11_7 G b7_11) (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_8 (b8_9 G) (b9_0 G b0_9))
        · rcases e59 G with r9_11|b9_11
          · rcases e13 G with r1_5|b1_5
            · rcases e5 G with r0_7|b0_7
              · exact Or.inl (fast9 123581647552545 0 1 5 4 8 9 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_8 (r8_9 G) r9_11 (r11_6 G r6_11) (r6_7 G) (r7_0 G r0_7))
              · rcases e14 G with r1_6|b1_6
                · rcases e49 G with r6_9|b6_9
                  · rcases e1 G with r0_3|b0_3
                    · exact Or.inl (fast9 9238561984545 0 1 5 4 6 9 8 10 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 r6_9 (r9_8 G) r8_10 (r10_3 G r3_10) (r3_0 G r0_3))
                    · rcases e21 G with r2_5|b2_5
                      · exact Or.inl (fast9 10118983157520 1 6 9 8 4 5 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 r6_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_10 (r10_1 G r1_10))
                      · rcases e8 G with r0_10|b0_10
                        · exact Or.inl (fast9 115964204285985 0 1 5 4 6 11 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 r6_11 (r11_9 G r9_11) (r9_8 G) r8_10 (r10_0 G r0_10))
                        · exact Or.inr (fast10 169477268784385 0 9 8 3 2 5 4 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_5 (b5_4 G) b4_7 b7_11 (b11_10 G) (b10_0 G b0_10))
                  · exact Or.inr (fast10 436067713825 0 1 2 3 8 9 6 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_4 G b4_7) (b4_5 G) (b5_0 G b0_5))
                · exact Or.inr (fast10 727009429345 0 5 4 7 6 1 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) b4_7 (b7_6 G) (b6_1 G b1_6) b1_2 (b2_3 G) b3_8 (b8_9 G) (b9_0 G b0_9))
            · exact Or.inr (fast10 727295756065 0 1 5 4 7 6 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_8 (b8_9 G) (b9_0 G b0_9))
          · exact Or.inr (fast10 123581252584225 0 1 2 3 8 9 11 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 (b8_9 G) b9_11 (b11_7 G b7_11) (b7_4 G b4_7) (b4_5 G) (b5_0 G b0_5))
    · exact Or.inr (fast10 74394571409185 0 1 10 11 7 6 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_8 (b8_9 G) (b9_0 G b0_9))
  · rcases e18 G with r1_10|b1_10
    · rcases e3 G with r0_5|b0_5
      · rcases e54 G with r7_10|b7_10
        · exact Or.inl (fast9 3879522926625 0 1 10 7 6 4 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_7 G r7_10) (r7_6 G) (r6_4 G r4_6) r4_8 (r8_9 G) (r9_5 G r5_9) (r5_0 G r0_5))
        · exact Or.inr (fast10 93085732210465 0 1 7 10 11 6 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_10 (b10_11 G) (b11_6 G b6_11) (b6_2 G b2_6) (b2_3 G) b3_8 (b8_9 G) (b9_0 G b0_9))
      · rcases e40 G with r4_10|b4_10
        · rcases e46 G with r5_10|b5_10
          · rcases e41 G with r4_11|b4_11
            · rcases e59 G with r9_11|b9_11
              · rcases e5 G with r0_7|b0_7
                · exact Or.inl (fast9 3670456860705 0 1 10 5 9 8 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_5 G r5_10) r5_9 (r9_8 G) (r8_4 G r4_8) r4_6 (r6_7 G) (r7_0 G r0_7))
                · rcases e54 G with r7_10|b7_10
                  · rcases e12 G with r1_4|b1_4
                    · rcases e4 G with r0_6|b0_6
                      · exact Or.inl (fast9 8068251451425 0 1 4 5 9 8 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_9 (r9_8 G) r8_10 (r10_7 G r7_10) (r7_6 G) (r6_0 G r0_6))
                      · rcases e26 G with r2_10|b2_10
                        · rcases e1 G with r0_3|b0_3
                          · exact Or.inl (fast9 8065953011745 0 1 4 5 9 8 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_9 (r9_8 G) r8_10 (r10_2 G r2_10) (r2_3 G) (r3_0 G r0_3))
                          · rcases e31 G with r3_7|b3_7
                            · exact Or.inl (fast9 10411879768320 2 3 7 6 4 5 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_9 (r9_8 G) r8_10 (r10_2 G r2_10))
                            · rcases e58 G with r9_10|b9_10
                              · rcases e6 G with r0_8|b0_8
                                · exact Or.inl (fast9 7186897109025 0 1 4 6 7 10 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) r7_10 (r10_5 G r5_10) r5_9 (r9_8 G) (r8_0 G r0_8))
                                · rcases e8 G with r0_10|b0_10
                                  · rcases e47 G with r5_11|b5_11
                                    · rcases e24 G with r2_8|b2_8
                                      · exact Or.inl (fast9 10264976262945 0 1 4 5 9 8 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) r3_10 (r10_0 G r0_10))
                                      · rcases e14 G with r1_6|b1_6
                                        · exact Or.inl (fast9 115964172828705 0 1 6 4 5 11 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) r5_11 (r11_9 G r9_11) (r9_8 G) r8_10 (r10_0 G r0_10))
                                        · rcases e28 G with r3_4|b3_4
                                          · rcases e52 G with r7_8|b7_8
                                            · exact Or.inl (fast9 98301068378145 0 1 4 5 11 9 8 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_11 (r11_9 G r9_11) (r9_8 G) (r8_7 G r7_8) r7_10 (r10_0 G r0_10))
                                            · rcases e27 G with r2_11|b2_11
                                              · exact Or.inl (fast9 115964117206305 0 1 4 3 2 11 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) (r3_2 G) r2_11 (r11_9 G r9_11) (r9_8 G) r8_10 (r10_0 G r0_10))
                                              · rcases e39 G with r4_9|b4_9
                                                · rcases e16 G with r1_8|b1_8
                                                  · exact Or.inl (fast9 10183373125665 0 1 8 9 5 4 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_10 (r10_0 G r0_10))
                                                  · rcases e20 G with r2_4|b2_4
                                                    · rcases e11 G with r1_3|b1_3
                                                      · exact Or.inl (fast9 10411007357985 0 1 3 2 4 5 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_4 (r4_5 G) r5_9 (r9_8 G) r8_10 (r10_0 G r0_10))
                                                      · rcases e30 G with r3_6|b3_6
                                                        · exact Or.inl (fast9 115964172837120 2 3 6 4 5 11 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_4 G r4_6) (r4_5 G) r5_11 (r11_9 G r9_11) (r9_8 G) r8_10 (r10_2 G r2_10))
                                                        · rcases e50 G with r6_10|b6_10
                                                          · rcases e37 G with r4_7|b4_7
                                                            · rcases e48 G with r6_8|b6_8
                                                              · exact Or.inl (fast9 10267241152545 0 1 4 5 9 8 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) r7_10 (r10_0 G r0_10))
                                                              · rcases e9 G with r0_11|b0_11
                                                                · exact Or.inl (fast9 165506564969505 0 1 4 2 3 10 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) (r2_3 G) r3_10 (r10_8 G r8_10) (r8_9 G) r9_11 (r11_0 G r0_11))
                                                                · rcases e29 G with r3_5|b3_5
                                                                  · exact Or.inl (fast9 10411007235105 0 1 4 2 3 5 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) (r2_3 G) r3_5 r5_9 (r9_8 G) r8_10 (r10_0 G r0_10))
                                                                  · rcases e2 G with r0_4|b0_4
                                                                    · rcases e13 G with r1_5|b1_5
                                                                      · exact Or.inl (fast9 10191960966945 0 1 5 9 8 4 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_8 G) (r8_4 G r4_8) (r4_2 G r2_4) (r2_3 G) r3_10 (r10_0 G r0_10))
                                                                      · exact Or.inr (fast10 106281233827105 0 1 5 3 2 11 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_3 G b3_5) (b3_2 G) b2_11 (b11_6 G b6_11) (b6_7 G) b7_8 (b8_9 G) (b9_0 G b0_9))
                                                                    · exact Or.inr (fast10 105567420581665 0 1 8 6 7 11 2 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_6 G b6_8) (b6_7 G) b7_11 (b11_2 G b2_11) (b2_3 G) b3_5 (b5_4 G) (b4_0 G b0_4))
                                                            · exact Or.inr (fast10 105568277185825 0 1 8 3 2 11 6 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_3 G b3_8) (b3_2 G) b2_11 (b11_6 G b6_11) (b6_7 G) (b7_4 G b4_7) (b4_5 G) (b5_0 G b0_5))
                                                          · exact Or.inr (fast10 130470452937505 0 1 2 3 6 10 11 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_6 b6_10 (b10_11 G) (b11_7 G b7_11) b7_8 (b8_9 G) (b9_0 G b0_9))
                                                    · exact Or.inr (fast10 727579841665 0 5 4 2 3 7 6 1 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_7 (b7_6 G) (b6_1 G b1_6) b1_8 (b8_9 G) (b9_0 G b0_9))
                                                · exact Or.inr (fast10 581240972065 0 1 2 6 7 3 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_6 (b6_7 G) (b7_3 G b3_7) b3_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_0 G b0_5))
                                          · rcases e17 G with r1_9|b1_9
                                            · exact Or.inl (fast9 80472777818145 0 1 9 11 5 4 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 r9_11 (r11_5 G r5_11) (r5_4 G) r4_6 (r6_7 G) r7_10 (r10_0 G r0_10))
                                            · exact Or.inr (fast10 225329120545 0 1 9 8 2 6 7 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_2 G b2_8) b2_6 (b6_7 G) (b7_3 G b3_7) b3_4 (b4_5 G) (b5_0 G b0_5))
                                    · rcases e39 G with r4_9|b4_9
                                      · rcases e20 G with r2_4|b2_4
                                        · rcases e30 G with r3_6|b3_6
                                          · exact Or.inl (fast9 6014085177600 2 3 6 7 10 5 9 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_7 G) r7_10 (r10_5 G r5_10) r5_9 (r9_8 G) (r8_4 G r4_8) (r4_2 G r2_4))
                                          · rcases e13 G with r1_5|b1_5
                                            · exact Or.inl (fast9 10191960966945 0 1 5 9 8 4 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_8 G) (r8_4 G r4_8) (r4_2 G r2_4) (r2_3 G) r3_10 (r10_0 G r0_10))
                                            · exact Or.inr (fast10 71096291329825 0 1 5 11 6 7 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_11 (b11_6 G b6_11) (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_8 (b8_9 G) (b9_0 G b0_9))
                                        · exact Or.inr (fast10 88004759099425 0 1 7 6 11 5 4 2 3 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_11 (b11_5 G b5_11) (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_8 (b8_0 G b0_8))
                                      · exact Or.inr (fast10 123833948914465 0 1 2 3 7 6 11 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 (b7_6 G) b6_11 (b11_5 G b5_11) (b5_4 G) b4_9 (b9_0 G b0_9))
                                  · exact Or.inr (fast10 169477127816545 0 9 8 3 2 1 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_1 G b1_2) b1_7 (b7_6 G) b6_11 (b11_10 G) (b10_0 G b0_10))
                              · exact Or.inr (fast10 148870696813345 0 1 2 3 8 9 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 (b8_9 G) b9_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
                        · exact Or.inr (fast10 95284721911585 0 1 7 6 11 10 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_8 (b8_9 G) (b9_0 G b0_9))
                    · exact Or.inr (fast10 727294641985 0 5 4 1 7 6 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) (b4_1 G b1_4) b1_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_8 (b8_9 G) (b9_0 G b0_9))
                  · exact Or.inr (fast10 93085732210465 0 1 7 10 11 6 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_10 (b10_11 G) (b11_6 G b6_11) (b6_2 G b2_6) (b2_3 G) b3_8 (b8_9 G) (b9_0 G b0_9))
              · rcases e43 G with r5_7|b5_7
                · rcases e20 G with r2_4|b2_4
                  · exact Or.inl (fast9 3661332291840 2 3 10 8 9 5 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_8 G r8_10) (r8_9 G) (r9_5 G r5_9) r5_7 (r7_6 G) (r6_4 G r4_6) (r4_2 G r2_4))
                  · exact Or.inr (fast10 70738927777825 0 1 7 11 9 8 3 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_11 (b11_9 G b9_11) (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_4 (b4_5 G) (b5_0 G b0_5))
                · exact Or.inr (fast10 123581654647585 0 1 2 3 8 9 11 6 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 (b8_9 G) b9_11 (b11_6 G b6_11) (b6_7 G) (b7_5 G b5_7) (b5_0 G b0_5))
            · exact Or.inr (fast10 71096290477825 0 5 4 11 6 7 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) b4_11 (b11_6 G b6_11) (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_8 (b8_9 G) (b9_0 G b0_9))
          · exact Or.inr (fast10 74394825164545 0 5 10 11 6 7 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 b5_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_8 (b8_9 G) (b9_0 G b0_9))
        · exact Or.inr (fast10 93084929197825 0 5 4 10 11 6 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) b4_10 (b10_11 G) (b11_6 G b6_11) (b6_2 G b2_6) (b2_3 G) b3_8 (b8_9 G) (b9_0 G b0_9))
    · exact Or.inr (fast10 74394823067425 0 1 10 11 6 7 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_8 (b8_9 G) (b9_0 G b0_9))

theorem b910_424 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (r8_10 : G.red 8 10) (r5_9 : G.red 5 9) (b7_11 : G.blue 7 11) (b1_7 : G.blue 1 7) (r3_10 : G.red 3 10) (b2_7 : G.blue 2 7) (b4_8 : G.blue 4 8) (r5_11 : G.red 5 11) (r3_9 : G.red 3 9) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e22 G with r2_6|b2_6
  · exact Or.inl (fast9 111274171572480 2 3 9 8 10 11 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_8 G) r8_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) r4_6 (r6_2 G r2_6))
  · rcases e7 G with r0_9|b0_9
    · rcases e14 G with r1_6|b1_6
      · exact Or.inl (fast9 113868228821025 0 1 6 4 5 11 10 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) r5_11 (r11_10 G) (r10_3 G r3_10) r3_9 (r9_0 G r0_9))
      · rcases e29 G with r3_5|b3_5
        · rcases e5 G with r0_7|b0_7
          · exact Or.inl (fast9 8350009155585 0 7 6 4 5 3 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_3 G r3_5) r3_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
          · rcases e59 G with r9_11|b9_11
            · rcases e52 G with r7_8|b7_8
              · exact Or.inl (fast9 151141310730240 3 5 4 6 7 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_5 (r5_4 G) r4_6 (r6_7 G) r7_8 (r8_9 G) r9_11 (r11_10 G) (r10_3 G r3_10))
              · rcases e10 G with r1_2|b1_2
                · exact Or.inl (fast9 113902537949985 0 1 2 3 5 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 r5_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                · rcases e35 G with r3_11|b3_11
                  · rcases e31 G with r3_7|b3_7
                    · exact Or.inl (fast9 167568741765120 3 7 6 4 5 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_9 (r9_8 G) r8_10 (r10_11 G) (r11_3 G r3_11))
                    · rcases e12 G with r1_4|b1_4
                      · exact Or.inl (fast9 113902537101345 0 1 4 5 3 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                      · rcases e49 G with r6_9|b6_9
                        · rcases e24 G with r2_8|b2_8
                          · exact Or.inl (fast9 132392454201600 2 3 5 4 6 9 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_6 r6_9 r9_11 (r11_10 G) (r10_8 G r8_10) (r8_2 G r2_8))
                          · rcases e46 G with r5_10|b5_10
                            · rcases e8 G with r0_10|b0_10
                              · rcases e11 G with r1_3|b1_3
                                · exact Or.inl (fast9 10411105923105 0 1 3 5 4 6 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_5 (r5_4 G) r4_6 r6_9 (r9_8 G) r8_10 (r10_0 G r0_10))
                                · rcases e3 G with r0_5|b0_5
                                  · rcases e20 G with r2_4|b2_4
                                    · exact Or.inl (fast9 115964119307265 0 5 4 2 3 11 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_11 (r11_9 G r9_11) (r9_8 G) r8_10 (r10_0 G r0_10))
                                    · rcases e58 G with r9_10|b9_10
                                      · rcases e16 G with r1_8|b1_8
                                        · exact Or.inl (fast9 10183459110945 0 1 8 9 6 4 5 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_6 G r6_9) (r6_4 G r4_6) (r4_5 G) (r5_3 G r3_5) r3_10 (r10_0 G r0_10))
                                        · rcases e19 G with r1_11|b1_11
                                          · exact Or.inl (fast9 63187664044065 0 1 11 5 4 6 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_5 G r5_11) (r5_4 G) r4_6 r6_9 (r9_8 G) r8_10 (r10_0 G r0_10))
                                          · rcases e53 G with r7_9|b7_9
                                            · exact Or.inl (fast9 151046821474305 0 5 4 6 7 9 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) r4_6 (r6_7 G) r7_9 (r9_3 G r3_9) r3_11 (r11_10 G) (r10_0 G r0_10))
                                            · rcases e26 G with r2_10|b2_10
                                              · exact Or.inl (fast9 63187664052480 2 3 11 5 4 6 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_5 G r5_11) (r5_4 G) r4_6 r6_9 (r9_8 G) r8_10 (r10_2 G r2_10))
                                              · rcases e21 G with r2_5|b2_5
                                                · exact Or.inl (fast9 150770587825665 0 9 6 4 5 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_9 (r9_6 G r6_9) (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_11 (r11_10 G) (r10_0 G r0_10))
                                                · exact Or.inr (fast10 57830130779425 0 1 11 10 2 5 4 8 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_2 G b2_10) b2_5 (b5_4 G) b4_8 (b8_9 G) (b9_7 G b7_9) (b7_0 G b0_7))
                                      · exact Or.inr (fast10 167635258258465 0 1 3 2 4 8 9 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_4 b4_8 (b8_9 G) b9_10 (b10_11 G) (b11_7 G b7_11) (b7_0 G b0_7))
                                  · rcases e53 G with r7_9|b7_9
                                    · exact Or.inl (fast9 150771411021825 0 9 7 6 4 5 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_9 (r9_7 G r7_9) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_3 G r3_5) r3_11 (r11_10 G) (r10_0 G r0_10))
                                    · exact Or.inr (fast10 517101663265 0 1 3 2 6 7 9 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_6 (b6_7 G) b7_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_0 G b0_5))
                              · rcases e21 G with r2_5|b2_5
                                · exact Or.inl (fast9 57608523751680 2 3 11 10 8 9 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_6 G r6_9) (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5))
                                · rcases e58 G with r9_10|b9_10
                                  · rcases e53 G with r7_9|b7_9
                                    · exact Or.inl (fast9 167569560637440 3 5 4 6 7 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_5 (r5_4 G) r4_6 (r6_7 G) r7_9 (r9_8 G) r8_10 (r10_11 G) (r11_3 G r3_11))
                                    · exact Or.inr (fast10 169833748824865 0 1 2 5 4 8 9 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_5 (b5_4 G) b4_8 (b8_9 G) (b9_7 G b7_9) b7_11 (b11_10 G) (b10_0 G b0_10))
                                  · exact Or.inr (fast10 167635262440225 0 1 2 5 4 8 9 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_5 (b5_4 G) b4_8 (b8_9 G) b9_10 (b10_11 G) (b11_7 G b7_11) (b7_0 G b0_7))
                            · exact Or.inr (fast10 94597786634785 0 1 6 7 11 10 5 4 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_8 (b8_2 G b2_8) (b2_0 G b0_2))
                        · rcases e13 G with r1_5|b1_5
                          · rcases e21 G with r2_5|b2_5
                            · exact Or.inl (fast9 113902535857185 0 1 5 2 3 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                            · exact Or.inr (fast10 299095201825 0 1 6 9 8 4 5 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_7 (b7_0 G b0_7))
                          · exact Or.inr (fast10 436596938785 0 1 5 4 8 9 6 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_9 G) (b9_6 G b6_9) (b6_2 G b2_6) (b2_3 G) b3_7 (b7_0 G b0_7))
                  · rcases e13 G with r1_5|b1_5
                    · rcases e40 G with r4_10|b4_10
                      · rcases e24 G with r2_8|b2_8
                        · exact Or.inl (fast9 149078318007585 0 1 5 3 2 8 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_8 r8_10 (r10_11 G) (r11_9 G r9_11) (r9_0 G r0_9))
                        · rcases e46 G with r5_10|b5_10
                          · rcases e20 G with r2_4|b2_4
                            · exact Or.inl (fast9 8349419980065 0 1 5 3 2 4 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_4 r4_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                            · rcases e18 G with r1_10|b1_10
                              · rcases e31 G with r3_7|b3_7
                                · exact Or.inl (fast9 3918461878305 0 1 10 3 7 6 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_3 G r3_10) r3_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_9 (r9_0 G r0_9))
                                · rcases e54 G with r7_10|b7_10
                                  · exact Or.inl (fast9 8316754624545 0 1 5 4 6 7 10 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_7 G) r7_10 (r10_3 G r3_10) r3_9 (r9_0 G r0_9))
                                  · rcases e2 G with r0_4|b0_4
                                    · rcases e49 G with r6_9|b6_9
                                      · exact Or.inl (fast9 76373246410785 0 1 5 11 10 8 9 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_6 G r6_9) (r6_4 G r4_6) (r4_0 G r0_4))
                                      · exact Or.inr (fast10 150932180465185 0 1 6 9 8 2 3 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_11 (b11_10 G) (b10_7 G b7_10) (b7_0 G b0_7))
                                    · exact Or.inr (fast10 111090453870625 0 1 6 7 10 11 3 2 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_8 (b8_4 G b4_8) (b4_0 G b0_4))
                              · rcases e43 G with r5_7|b5_7
                                · exact Or.inl (fast9 8350577590305 0 1 5 7 6 4 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_7 (r7_6 G) (r6_4 G r4_6) r4_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                                · exact Or.inr (fast10 73700038170145 0 1 10 11 3 2 8 4 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_8 (b8_4 G b4_8) (b4_5 G) b5_7 (b7_0 G b0_7))
                          · exact Or.inr (fast10 94599346930465 0 1 2 3 11 10 5 4 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_8 (b8_7 G b7_8) (b7_0 G b0_7))
                      · exact Or.inr (fast10 148456669092385 0 1 6 7 8 4 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_8 (b8_4 G b4_8) b4_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                    · rcases e58 G with r9_10|b9_10
                      · rcases e53 G with r7_9|b7_9
                        · rcases e25 G with r2_9|b2_9
                          · exact Or.inl (fast9 74288024920320 2 3 10 11 5 4 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) r4_6 (r6_7 G) r7_9 (r9_2 G r2_9))
                          · exact Or.inr (fast10 158766153893665 0 1 5 4 8 9 2 3 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_11 (b11_7 G b7_11) (b7_0 G b0_7))
                        · exact Or.inr (fast10 141173162547745 0 1 5 4 8 9 7 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_9 G) (b9_7 G b7_9) b7_11 (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                      · exact Or.inr (fast10 148867864893985 0 1 5 4 8 9 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_9 G) b9_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
            · rcases e13 G with r1_5|b1_5
              · rcases e28 G with r3_4|b3_4
                · rcases e21 G with r2_5|b2_5
                  · rcases e54 G with r7_10|b7_10
                    · exact Or.inl (fast9 8316754624545 0 1 5 4 6 7 10 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_7 G) r7_10 (r10_3 G r3_10) r3_9 (r9_0 G r0_9))
                    · rcases e32 G with r3_8|b3_8
                      · rcases e12 G with r1_4|b1_4
                        · exact Or.inl (fast9 113902538145825 0 1 4 3 5 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) r3_5 r5_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                        · exact Or.inr (fast10 113612773591585 0 1 4 8 9 11 10 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_8 (b8_9 G) b9_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_2 G b2_6) (b2_0 G b0_2))
                      · exact Or.inr (fast10 151142633853985 0 1 6 2 3 8 9 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_2 G b2_6) (b2_3 G) b3_8 (b8_9 G) b9_11 (b11_10 G) (b10_7 G b7_10) (b7_0 G b0_7))
                  · exact Or.inr (fast10 88404445891105 0 1 6 7 11 9 8 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_9 G b9_11) (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_2 G b2_5) (b2_0 G b0_2))
                · exact Or.inr (fast10 88404436490785 0 1 6 7 11 9 8 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_9 G b9_11) (b9_8 G) (b8_4 G b4_8) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
              · exact Or.inr (fast10 123581395896865 0 1 5 4 8 9 11 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_9 G) b9_11 (b11_7 G b7_11) (b7_6 G) (b6_2 G b2_6) (b2_0 G b0_2))
        · rcases e53 G with r7_9|b7_9
          · rcases e18 G with r1_10|b1_10
            · exact Or.inl (fast9 74288024911905 0 1 10 11 5 4 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) r4_6 (r6_7 G) r7_9 (r9_0 G r0_9))
            · rcases e6 G with r0_8|b0_8
              · exact Or.inl (fast9 74296614846465 0 8 10 11 5 4 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_8 r8_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) r4_6 (r6_7 G) r7_9 (r9_0 G r0_9))
              · exact Or.inr (fast10 73711579919905 0 1 10 11 7 2 3 5 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_7 G b7_11) (b7_2 G b2_7) (b2_3 G) b3_5 (b5_4 G) b4_8 (b8_0 G b0_8))
          · exact Or.inr (fast10 370500147745 0 1 6 7 9 8 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
    · rcases e18 G with r1_10|b1_10
      · rcases e29 G with r3_5|b3_5
        · rcases e5 G with r0_7|b0_7
          · exact Or.inl (fast9 3644689170465 0 1 10 3 9 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_3 G r3_10) r3_9 (r9_5 G r5_9) (r5_4 G) r4_6 (r6_7 G) (r7_0 G r0_7))
          · rcases e4 G with r0_6|b0_6
            · exact Or.inl (fast9 3659471020065 0 1 10 8 9 3 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_9 G) (r9_3 G r3_9) r3_5 (r5_4 G) r4_6 (r6_0 G r0_6))
            · rcases e21 G with r2_5|b2_5
              · rcases e35 G with r3_11|b3_11
                · rcases e52 G with r7_8|b7_8
                  · exact Or.inl (fast9 57197817504000 2 3 11 10 8 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_7 G r7_8) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5))
                  · rcases e28 G with r3_4|b3_4
                    · rcases e6 G with r0_8|b0_8
                      · exact Or.inl (fast9 74255696942625 0 1 10 11 3 2 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_5 r5_9 (r9_8 G) (r8_0 G r0_8))
                      · rcases e53 G with r7_9|b7_9
                        · exact Or.inl (fast9 3661050159360 2 3 10 8 9 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_8 G r8_10) (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5))
                        · rcases e2 G with r0_4|b0_4
                          · exact Or.inl (fast9 3659321141025 0 1 10 8 9 3 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_5 (r5_4 G) (r4_0 G r0_4))
                          · rcases e27 G with r2_11|b2_11
                            · rcases e11 G with r1_3|b1_3
                              · rcases e54 G with r7_10|b7_10
                                · exact Or.inl (fast9 80266619396880 1 3 2 11 5 4 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_11 (r11_5 G r5_11) (r5_4 G) r4_6 (r6_7 G) r7_10 (r10_1 G r1_10))
                                · rcases e9 G with r0_11|b0_11
                                  · exact Or.inl (fast9 167568154309665 0 1 3 2 5 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_5 r5_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                                  · rcases e30 G with r3_6|b3_6
                                    · exact Or.inl (fast9 167568204898560 2 3 6 4 5 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_4 G r4_6) (r4_5 G) r5_9 (r9_8 G) r8_10 (r10_11 G) (r11_2 G r2_11))
                                    · rcases e10 G with r1_2|b1_2
                                      · exact Or.inl (fast9 57608404242960 1 2 11 10 8 9 5 4 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 r2_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_3 G r3_4) (r3_1 G r1_3))
                                      · rcases e46 G with r5_10|b5_10
                                        · rcases e3 G with r0_5|b0_5
                                          · exact Or.inl (fast9 95137830024225 0 1 3 2 11 10 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_5 G r5_9) (r5_0 G r0_5))
                                          · exact Or.inr (fast10 517101667105 0 1 2 3 6 7 9 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_6 (b6_7 G) b7_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_0 G b0_5))
                                        · exact Or.inr (fast10 7741234561825 0 1 2 3 6 7 10 5 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_6 (b6_7 G) b7_10 (b10_5 G b5_10) (b5_4 G) b4_8 (b8_0 G b0_8))
                              · rcases e50 G with r6_10|b6_10
                                · exact Or.inl (fast9 164050680357120 2 3 9 8 10 6 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_8 G) r8_10 (r10_6 G r6_10) (r6_4 G r4_6) (r4_5 G) r5_11 (r11_2 G r2_11))
                                · exact Or.inr (fast10 130470452933665 0 1 3 2 6 10 11 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_6 b6_10 (b10_11 G) (b11_7 G b7_11) b7_8 (b8_9 G) (b9_0 G b0_9))
                            · rcases e46 G with r5_10|b5_10
                              · rcases e54 G with r7_10|b7_10
                                · exact Or.inl (fast9 7178309280000 2 3 4 6 7 10 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 r4_6 (r6_7 G) r7_10 (r10_8 G r8_10) (r8_9 G) (r9_5 G r5_9) (r5_2 G r2_5))
                                · rcases e1 G with r0_3|b0_3
                                  · rcases e14 G with r1_6|b1_6
                                    · exact Or.inl (fast9 9238530527265 0 1 6 4 5 9 8 10 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) r5_9 (r9_8 G) r8_10 (r10_3 G r3_10) (r3_0 G r0_3))
                                    · rcases e59 G with r9_11|b9_11
                                      · exact Or.inl (fast9 109212435781665 0 1 10 8 9 11 5 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_9 G) r9_11 (r11_5 G r5_11) (r5_2 G r2_5) (r2_3 G) (r3_0 G r0_3))
                                      · rcases e31 G with r3_7|b3_7
                                        · exact Or.inl (fast9 73669549658145 0 1 10 11 5 4 6 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) r4_6 (r6_7 G) (r7_3 G r3_7) (r3_0 G r0_3))
                                        · exact Or.inr (fast10 149097155679265 0 1 6 2 3 7 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_2 G b2_6) (b2_3 G) b3_7 b7_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_0 G b0_8))
                                  · rcases e43 G with r5_7|b5_7
                                    · exact Or.inl (fast9 167569278504960 3 4 6 7 5 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_4 r4_6 (r6_7 G) (r7_5 G r5_7) r5_9 (r9_8 G) r8_10 (r10_11 G) (r11_3 G r3_11))
                                    · exact Or.inr (fast10 76593770275585 0 3 2 11 10 7 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 (b3_2 G) b2_11 (b11_10 G) (b10_7 G b7_10) (b7_5 G b5_7) (b5_4 G) b4_8 (b8_9 G) (b9_0 G b0_9))
                              · exact Or.inr (fast10 95284662633505 0 1 7 2 11 10 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_2 G b2_7) b2_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_8 (b8_9 G) (b9_0 G b0_9))
                    · rcases e19 G with r1_11|b1_11
                      · rcases e26 G with r2_10|b2_10
                        · rcases e6 G with r0_8|b0_8
                          · exact Or.inl (fast9 109440069030945 0 1 10 2 3 11 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_2 G r2_10) (r2_3 G) r3_11 (r11_5 G r5_11) r5_9 (r9_8 G) (r8_0 G r0_8))
                          · rcases e53 G with r7_9|b7_9
                            · exact Or.inl (fast9 160817912152080 1 10 8 9 7 6 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_10 (r10_8 G r8_10) (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_11 (r11_1 G r1_11))
                            · rcases e8 G with r0_10|b0_10
                              · exact Or.inl (fast9 63187565167905 0 1 11 3 2 5 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) (r3_2 G) r2_5 r5_9 (r9_8 G) r8_10 (r10_0 G r0_10))
                              · exact Or.inr (fast10 169477379741185 0 9 8 4 3 2 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_9 (b9_8 G) (b8_4 G b4_8) (b4_3 G b3_4) (b3_2 G) b2_6 (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
                        · exact Or.inr (fast10 76592957650465 0 1 7 11 10 2 3 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_4 b4_8 (b8_9 G) (b9_0 G b0_9))
                      · exact Or.inr (fast10 53503565788705 0 1 11 7 6 2 3 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_7 G b7_11) (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_4 b4_8 (b8_9 G) (b9_0 G b0_9))
                · rcases e40 G with r4_10|b4_10
                  · rcases e52 G with r7_8|b7_8
                    · exact Or.inl (fast9 3880059674880 2 3 10 4 6 7 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_4 G r4_10) r4_6 (r6_7 G) r7_8 (r8_9 G) (r9_5 G r5_9) (r5_2 G r2_5))
                    · rcases e46 G with r5_10|b5_10
                      · rcases e41 G with r4_11|b4_11
                        · rcases e42 G with r5_6|b5_6
                          · exact Or.inl (fast9 111274156826880 2 3 9 8 10 11 4 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_8 G) r8_10 (r10_11 G) (r11_4 G r4_11) r4_6 (r6_5 G r5_6) (r5_2 G r2_5))
                          · exact Or.inr (fast10 71096044368385 0 2 3 11 7 6 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_11 (b11_7 G b7_11) (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_8 (b8_9 G) (b9_0 G b0_9))
                        · exact Or.inr (fast10 123872024749345 0 1 7 6 2 3 11 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_11 (b11_4 G b4_11) b4_8 (b8_9 G) (b9_0 G b0_9))
                      · exact Or.inr (fast10 148452061583905 0 1 7 8 4 5 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_8 (b8_4 G b4_8) (b4_5 G) b5_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                  · exact Or.inr (fast10 113976352986145 0 1 7 2 3 11 10 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_2 G b2_7) (b2_3 G) b3_11 (b11_10 G) (b10_4 G b4_10) b4_8 (b8_9 G) (b9_0 G b0_9))
              · rcases e11 G with r1_3|b1_3
                · rcases e26 G with r2_10|b2_10
                  · rcases e19 G with r1_11|b1_11
                    · rcases e2 G with r0_4|b0_4
                      · exact Or.inl (fast9 6004373271585 0 1 3 2 10 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_10 (r10_8 G r8_10) (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
                      · rcases e30 G with r3_6|b3_6
                        · exact Or.inl (fast9 167568204898320 1 3 6 4 5 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 r3_6 (r6_4 G r4_6) (r4_5 G) r5_9 (r9_8 G) r8_10 (r10_11 G) (r11_1 G r1_11))
                        · exact Or.inr (fast10 726729774625 0 1 7 6 3 2 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_5 (b5_4 G) b4_8 (b8_9 G) (b9_0 G b0_9))
                    · exact Or.inr (fast10 53503573100065 0 1 11 7 6 2 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_7 G b7_11) (b7_6 G) (b6_2 G b2_6) b2_5 (b5_4 G) b4_8 (b8_9 G) (b9_0 G b0_9))
                  · exact Or.inr (fast10 76592964961825 0 1 7 11 10 2 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_11 (b11_10 G) (b10_2 G b2_10) b2_5 (b5_4 G) b4_8 (b8_9 G) (b9_0 G b0_9))
                · exact Or.inr (fast10 726696220225 0 6 7 1 3 2 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_6 (b6_7 G) (b7_1 G b1_7) b1_3 (b3_2 G) b2_5 (b5_4 G) b4_8 (b8_9 G) (b9_0 G b0_9))
        · exact Or.inr (fast10 726729778465 0 1 7 6 2 3 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_5 (b5_4 G) b4_8 (b8_9 G) (b9_0 G b0_9))
      · rcases e21 G with r2_5|b2_5
        · rcases e28 G with r3_4|b3_4
          · rcases e52 G with r7_8|b7_8
            · exact Or.inl (fast9 148461258481920 2 3 4 6 7 8 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 r4_6 (r6_7 G) r7_8 r8_10 (r10_11 G) (r11_5 G r5_11) (r5_2 G r2_5))
            · rcases e51 G with r6_11|b6_11
              · exact Or.inl (fast9 95137897324800 2 3 4 6 11 10 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 r4_6 r6_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_5 G r5_9) (r5_2 G r2_5))
              · rcases e43 G with r5_7|b5_7
                · exact Or.inl (fast9 113903662141440 3 4 6 7 5 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_4 r4_6 (r6_7 G) (r7_5 G r5_7) r5_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_3 G r3_9))
                · exact Or.inr (fast10 74394830897185 0 1 10 11 6 7 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_8 (b8_9 G) (b9_0 G b0_9))
          · exact Or.inr (fast10 74394471265825 0 1 10 11 7 2 3 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_7 G b7_11) (b7_2 G b2_7) (b2_3 G) b3_4 b4_8 (b8_9 G) (b9_0 G b0_9))
        · exact Or.inr (fast10 74394478577185 0 1 10 11 7 2 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_7 G b7_11) (b7_2 G b2_7) b2_5 (b5_4 G) b4_8 (b8_9 G) (b9_0 G b0_9))

theorem b910_425 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (r8_10 : G.red 8 10) (r5_9 : G.red 5 9) (b7_11 : G.blue 7 11) (b1_7 : G.blue 1 7) (r3_10 : G.red 3 10) (b2_7 : G.blue 2 7) (b4_8 : G.blue 4 8) (r5_11 : G.red 5 11) (b3_9 : G.blue 3 9) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e18 G with r1_10|b1_10
  · rcases e4 G with r0_6|b0_6
    · rcases e42 G with r5_6|b5_6
      · rcases e10 G with r1_2|b1_2
        · exact Or.inl (fast9 6004523680545 0 1 2 3 10 8 9 5 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_10 (r10_8 G r8_10) (r8_9 G) (r9_5 G r5_9) r5_6 (r6_0 G r0_6))
        · rcases e40 G with r4_10|b4_10
          · rcases e25 G with r2_9|b2_9
            · exact Or.inl (fast9 3711010620705 0 1 10 3 2 9 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_3 G r3_10) (r3_2 G) r2_9 (r9_5 G r5_9) (r5_4 G) r4_6 (r6_0 G r0_6))
            · rcases e24 G with r2_8|b2_8
              · exact Or.inl (fast9 3805500425505 0 1 10 3 2 8 9 5 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_3 G r3_10) (r3_2 G) r2_8 (r8_9 G) (r9_5 G r5_9) r5_6 (r6_0 G r0_6))
              · rcases e3 G with r0_5|b0_5
                · rcases e52 G with r7_8|b7_8
                  · exact Or.inl (fast9 3743220498465 0 1 10 4 5 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_4 G r4_10) (r4_5 G) r5_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_0 G r0_6))
                  · rcases e53 G with r7_9|b7_9
                    · exact Or.inl (fast9 3661050150945 0 1 10 8 9 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                    · rcases e19 G with r1_11|b1_11
                      · exact Or.inl (fast9 57608555200545 0 1 11 10 8 9 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_6 (r6_0 G r0_6))
                      · rcases e46 G with r5_10|b5_10
                        · rcases e43 G with r5_7|b5_7
                          · rcases e20 G with r2_4|b2_4
                            · exact Or.inl (fast9 3300841112865 0 1 10 3 2 4 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_3 G r3_10) (r3_2 G) r2_4 (r4_5 G) r5_7 (r7_6 G) (r6_0 G r0_6))
                            · rcases e2 G with r0_4|b0_4
                              · exact Or.inl (fast9 3661332283425 0 1 10 8 9 5 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_9 G) (r9_5 G r5_9) r5_7 (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
                              · rcases e21 G with r2_5|b2_5
                                · rcases e51 G with r6_11|b6_11
                                  · rcases e30 G with r3_6|b3_6
                                    · exact Or.inl (fast9 3659469457185 0 1 10 8 9 5 2 3 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_9 G) (r9_5 G r5_9) (r5_2 G r2_5) (r2_3 G) r3_6 (r6_0 G r0_6))
                                    · exact Or.inr (fast10 53366126962465 0 1 11 7 6 3 2 9 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_7 G b7_11) (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_9 (b9_8 G) (b8_4 G b4_8) (b4_0 G b0_4))
                                  · exact Or.inr (fast10 53366378624545 0 1 11 6 7 2 3 9 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_6 G b6_11) (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_9 (b9_8 G) (b8_4 G b4_8) (b4_0 G b0_4))
                                · exact Or.inr (fast10 53211433695265 0 1 11 7 8 9 3 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_7 G b7_11) b7_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_5 (b5_4 G) (b4_0 G b0_4))
                          · exact Or.inr (fast10 53357458135585 0 1 11 7 5 4 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_7 G b7_11) (b7_5 G b5_7) (b5_4 G) b4_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                        · exact Or.inr (fast10 76519949404705 0 1 7 11 10 5 4 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_8 (b8_9 G) (b9_2 G b2_9) (b2_0 G b0_2))
                · rcases e30 G with r3_6|b3_6
                  · rcases e27 G with r2_11|b2_11
                    · exact Or.inl (fast9 108851810026785 0 1 10 3 2 11 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_3 G r3_10) (r3_2 G) r2_11 (r11_5 G r5_11) (r5_4 G) r4_6 (r6_0 G r0_6))
                    · exact Or.inr (fast10 70884956661025 0 1 7 11 2 3 9 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_11 (b11_2 G b2_11) (b2_3 G) b3_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_0 G b0_5))
                  · exact Or.inr (fast10 516564804385 0 1 2 7 6 3 9 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_7 (b7_6 G) (b6_3 G b3_6) b3_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_0 G b0_5))
          · exact Or.inr (fast10 76446928640545 0 1 7 11 10 4 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_11 (b11_10 G) (b10_4 G b4_10) b4_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
      · exact Or.inr (fast10 580698675745 0 1 7 6 5 4 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
    · rcases e13 G with r1_5|b1_5
      · rcases e40 G with r4_10|b4_10
        · rcases e5 G with r0_7|b0_7
          · exact Or.inl (fast9 6895976251425 0 1 5 9 8 10 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_8 G) r8_10 (r10_4 G r4_10) r4_6 (r6_7 G) (r7_0 G r0_7))
          · rcases e42 G with r5_6|b5_6
            · rcases e31 G with r3_7|b3_7
              · rcases e25 G with r2_9|b2_9
                · exact Or.inl (fast9 10412126918160 1 5 6 7 3 2 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 r5_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_9 (r9_8 G) r8_10 (r10_1 G r1_10))
                · rcases e10 G with r1_2|b1_2
                  · exact Or.inl (fast9 150634258379280 1 2 3 7 6 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_11 (r11_10 G) (r10_1 G r1_10))
                  · rcases e41 G with r4_11|b4_11
                    · rcases e24 G with r2_8|b2_8
                      · exact Or.inl (fast9 9931375994640 1 5 4 6 7 3 2 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_8 r8_10 (r10_1 G r1_10))
                      · rcases e46 G with r5_10|b5_10
                        · rcases e1 G with r0_3|b0_3
                          · exact Or.inl (fast9 92361245233185 0 1 5 10 11 4 6 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_10 (r10_11 G) (r11_4 G r4_11) r4_6 (r6_7 G) (r7_3 G r3_7) (r3_0 G r0_3))
                          · rcases e3 G with r0_5|b0_5
                            · rcases e27 G with r2_11|b2_11
                              · exact Or.inl (fast9 73669301789985 0 1 10 11 2 3 7 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) r3_7 (r7_6 G) (r6_5 G r5_6) (r5_0 G r0_5))
                              · rcases e12 G with r1_4|b1_4
                                · exact Or.inl (fast9 148435488694305 0 1 4 6 7 3 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) (r7_3 G r3_7) r3_10 (r10_11 G) (r11_5 G r5_11) (r5_0 G r0_5))
                                · exact Or.inr (fast10 141100849522465 0 1 4 8 9 3 2 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_11 (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                            · exact Or.inr (fast10 363363264385 0 5 4 8 9 3 2 1 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) b4_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_1 G b1_2) b1_7 (b7_6 G) (b6_0 G b0_6))
                        · exact Or.inr (fast10 148453839930145 0 1 2 8 4 5 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_8 (b8_4 G b4_8) (b4_5 G) b5_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                    · exact Or.inr (fast10 141109439709985 0 1 2 3 9 8 4 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_9 (b9_8 G) (b8_4 G b4_8) b4_11 (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
              · rcases e41 G with r4_11|b4_11
                · rcases e7 G with r0_9|b0_9
                  · exact Or.inl (fast9 113902603272225 0 1 5 6 4 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_6 (r6_4 G r4_6) r4_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                  · rcases e21 G with r2_5|b2_5
                    · rcases e53 G with r7_9|b7_9
                      · exact Or.inl (fast9 3661050159360 2 3 10 8 9 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_8 G r8_10) (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5))
                      · rcases e52 G with r7_8|b7_8
                        · exact Or.inl (fast9 150857876701200 1 5 9 8 7 6 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 r5_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_4 G r4_6) r4_11 (r11_10 G) (r10_1 G r1_10))
                        · rcases e46 G with r5_10|b5_10
                          · rcases e1 G with r0_3|b0_3
                            · exact Or.inl (fast9 73667387430945 0 1 10 11 4 6 5 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_4 G r4_11) r4_6 (r6_5 G r5_6) (r5_2 G r2_5) (r2_3 G) (r3_0 G r0_3))
                            · rcases e3 G with r0_5|b0_5
                              · rcases e14 G with r1_6|b1_6
                                · exact Or.inl (fast9 94558060050465 0 1 6 4 11 10 3 2 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) r4_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) r2_5 (r5_0 G r0_5))
                                · rcases e43 G with r5_7|b5_7
                                  · rcases e6 G with r0_8|b0_8
                                    · exact Or.inl (fast9 131981211205665 0 1 5 7 6 4 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_7 (r7_6 G) (r6_4 G r4_6) r4_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                                    · rcases e20 G with r2_4|b2_4
                                      · exact Or.inl (fast9 3300809655585 0 1 10 3 2 4 6 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_3 G r3_10) (r3_2 G) r2_4 r4_6 (r6_7 G) (r7_5 G r5_7) (r5_0 G r0_5))
                                      · rcases e59 G with r9_11|b9_11
                                        · rcases e48 G with r6_8|b6_8
                                          · exact Or.inl (fast9 74247210074145 0 1 10 11 4 6 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_4 G r4_11) r4_6 r6_8 (r8_9 G) (r9_5 G r5_9) (r5_0 G r0_5))
                                          · rcases e19 G with r1_11|b1_11
                                            · exact Or.inl (fast9 59669990111265 0 1 11 9 8 10 3 2 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_9 G r9_11) (r9_8 G) r8_10 (r10_3 G r3_10) (r3_2 G) r2_5 (r5_0 G r0_5))
                                            · rcases e26 G with r2_10|b2_10
                                              · rcases e54 G with r7_10|b7_10
                                                · rcases e32 G with r3_8|b3_8
                                                  · exact Or.inl (fast9 144542838838305 0 1 10 2 3 8 9 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_2 G r2_10) (r2_3 G) r3_8 (r8_9 G) r9_11 (r11_5 G r5_11) (r5_0 G r0_5))
                                                  · rcases e58 G with r9_10|b9_10
                                                    · rcases e24 G with r2_8|b2_8
                                                      · exact Or.inl (fast9 126877638853665 0 1 10 2 8 9 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_2 G r2_10) r2_8 (r8_9 G) r9_11 (r11_4 G r4_11) (r4_5 G) (r5_0 G r0_5))
                                                      · rcases e50 G with r6_10|b6_10
                                                        · rcases e16 G with r1_8|b1_8
                                                          · exact Or.inl (fast9 5787595702305 0 1 8 9 10 4 6 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) r9_10 (r10_4 G r4_10) r4_6 (r6_7 G) (r7_5 G r5_7) (r5_0 G r0_5))
                                                          · rcases e44 G with r5_8|b5_8
                                                            · rcases e29 G with r3_5|b3_5
                                                              · rcases e8 G with r0_10|b0_10
                                                                · rcases e10 G with r1_2|b1_2
                                                                  · exact Or.inl (fast9 9897875227425 0 1 2 3 5 4 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 (r5_4 G) r4_6 (r6_7 G) r7_10 (r10_0 G r0_10))
                                                                  · rcases e11 G with r1_3|b1_3
                                                                    · exact Or.inl (fast9 9897875223585 0 1 3 2 5 4 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_5 (r5_4 G) r4_6 (r6_7 G) r7_10 (r10_0 G r0_10))
                                                                    · rcases e30 G with r3_6|b3_6
                                                                      · exact Or.inl (fast9 150633197294625 0 1 5 2 3 6 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_6 (r6_4 G r4_6) r4_11 (r11_10 G) (r10_0 G r0_10))
                                                                      · exact Or.inr (fast10 53503565784865 0 1 11 7 6 3 2 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_7 G b7_11) (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_4 b4_8 (b8_9 G) (b9_0 G b0_9))
                                                                · exact Or.inr (fast10 169687765772065 0 1 6 8 9 3 2 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_7 b7_11 (b11_10 G) (b10_0 G b0_10))
                                                              · exact Or.inr (fast10 726981436705 0 1 6 7 2 3 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_5 (b5_4 G) b4_8 (b8_9 G) (b9_0 G b0_9))
                                                            · exact Or.inr (fast10 653966877985 0 1 6 7 2 4 5 8 9 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_2 G b2_7) b2_4 (b4_5 G) b5_8 (b8_9 G) (b9_3 G b3_9) (b3_0 G b0_3))
                                                        · exact Or.inr (fast10 93086487185185 0 1 6 10 11 7 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_10 (b10_11 G) (b11_7 G b7_11) (b7_2 G b2_7) (b2_3 G) b3_8 (b8_9 G) (b9_0 G b0_9))
                                                    · exact Or.inr (fast10 95074520177185 0 1 6 7 11 10 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                                                · exact Or.inr (fast10 57764525143585 0 1 11 10 7 2 3 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_7 G b7_10) (b7_2 G b2_7) (b2_3 G) b3_9 (b9_8 G) (b8_6 G b6_8) (b6_0 G b0_6))
                                              · exact Or.inr (fast10 95220549060385 0 1 6 7 11 10 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_9 (b9_8 G) (b8_0 G b0_8))
                                        · exact Or.inr (fast10 88404436494625 0 1 6 7 11 9 8 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_9 G b9_11) (b9_8 G) (b8_4 G b4_8) (b4_2 G b2_4) (b2_3 G) (b3_0 G b0_3))
                                  · exact Or.inr (fast10 580950333985 0 1 6 7 5 4 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                              · rcases e14 G with r1_6|b1_6
                                · rcases e27 G with r2_11|b2_11
                                  · rcases e6 G with r0_8|b0_8
                                    · exact Or.inl (fast9 96795681388065 0 1 5 4 11 2 3 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_2 G r2_11) (r2_3 G) r3_10 (r10_8 G r8_10) (r8_0 G r0_8))
                                    · rcases e9 G with r0_11|b0_11
                                      · exact Or.inl (fast9 165223100086305 0 1 5 9 8 10 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_8 G) r8_10 (r10_3 G r3_10) (r3_2 G) r2_11 (r11_0 G r0_11))
                                      · rcases e22 G with r2_6|b2_6
                                        · rcases e32 G with r3_8|b3_8
                                          · exact Or.inl (fast9 75892225439760 1 5 4 11 10 8 3 2 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_11 (r11_10 G) (r10_8 G r8_10) (r8_3 G r3_8) (r3_2 G) r2_6 (r6_1 G r1_6))
                                          · rcases e17 G with r1_9|b1_9
                                            · exact Or.inl (fast9 8349485851920 1 5 4 6 2 3 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_6 (r6_2 G r2_6) (r2_3 G) r3_10 (r10_8 G r8_10) (r8_9 G) (r9_1 G r1_9))
                                            · rcases e10 G with r1_2|b1_2
                                              · exact Or.inl (fast9 4831997080080 1 2 3 10 8 9 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_10 (r10_8 G r8_10) (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_6 (r6_1 G r1_6))
                                              · exact Or.inr (fast10 363363272545 0 5 4 8 9 1 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) b4_8 (b8_9 G) (b9_1 G b1_9) b1_2 (b2_3 G) b3_7 (b7_6 G) (b6_0 G b0_6))
                                        · exact Or.inr (fast10 516279592225 0 1 7 6 2 3 9 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_0 G b0_5))
                                  · exact Or.inr (fast10 70884956661025 0 1 7 11 2 3 9 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_11 (b11_2 G b2_11) (b2_3 G) b3_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_0 G b0_5))
                                · exact Or.inr (fast10 516531250465 0 1 6 7 2 3 9 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_0 G b0_5))
                          · exact Or.inr (fast10 95284931080705 0 2 3 7 11 10 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_7 b7_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_8 (b8_9 G) (b9_0 G b0_9))
                    · rcases e14 G with r1_6|b1_6
                      · rcases e11 G with r1_3|b1_3
                        · rcases e26 G with r2_10|b2_10
                          · exact Or.inl (fast9 4831997076240 1 3 2 10 8 9 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_10 (r10_8 G r8_10) (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_6 (r6_1 G r1_6))
                          · exact Or.inr (fast10 76592964961825 0 1 7 11 10 2 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_11 (b11_10 G) (b10_2 G b2_10) b2_5 (b5_4 G) b4_8 (b8_9 G) (b9_0 G b0_9))
                        · exact Or.inr (fast10 298944182305 0 1 3 9 8 4 5 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_2 G b2_5) b2_7 (b7_6 G) (b6_0 G b0_6))
                      · exact Or.inr (fast10 726981432865 0 1 6 7 3 2 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_5 (b5_4 G) b4_8 (b8_9 G) (b9_0 G b0_9))
                · rcases e10 G with r1_2|b1_2
                  · rcases e54 G with r7_10|b7_10
                    · rcases e8 G with r0_10|b0_10
                      · rcases e32 G with r3_8|b3_8
                        · exact Or.inl (fast9 10329404228385 0 1 2 3 8 9 5 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_10 (r10_0 G r0_10))
                        · rcases e17 G with r1_9|b1_9
                          · exact Or.inl (fast9 5017973502480 1 2 3 10 7 6 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_10 (r10_7 G r7_10) (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_9 (r9_1 G r1_9))
                          · rcases e29 G with r3_5|b3_5
                            · exact Or.inl (fast9 9897875227425 0 1 2 3 5 4 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 (r5_4 G) r4_6 (r6_7 G) r7_10 (r10_0 G r0_10))
                            · exact Or.inr (fast10 140963417116705 0 1 9 8 3 5 4 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_3 G b3_8) b3_5 (b5_4 G) b4_11 (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                      · exact Or.inr (fast10 169767978161185 0 1 7 2 3 9 8 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_2 G b2_7) (b2_3 G) b3_9 (b9_8 G) (b8_4 G b4_8) b4_11 (b11_10 G) (b10_0 G b0_10))
                    · exact Or.inr (fast10 92939603057185 0 1 7 10 11 4 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_10 (b10_11 G) (b11_4 G b4_11) b4_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                  · exact Or.inr (fast10 141109439709985 0 1 2 3 9 8 4 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_9 (b9_8 G) (b8_4 G b4_8) b4_11 (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
            · exact Or.inr (fast10 443364693025 0 1 7 2 3 9 8 4 5 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_2 G b2_7) (b2_3 G) b3_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_6 (b6_0 G b0_6))
        · exact Or.inr (fast10 76446928640545 0 1 7 11 10 4 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_11 (b11_10 G) (b10_4 G b4_10) b4_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
      · exact Or.inr (fast10 436378826785 0 1 5 4 8 9 3 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_7 (b7_6 G) (b6_0 G b0_6))
  · rcases e4 G with r0_6|b0_6
    · rcases e13 G with r1_5|b1_5
      · rcases e48 G with r6_8|b6_8
        · rcases e2 G with r0_4|b0_4
          · rcases e22 G with r2_6|b2_6
            · exact Or.inl (fast9 6893576681505 0 1 5 9 8 10 3 2 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_8 G) r8_10 (r10_3 G r3_10) (r3_2 G) r2_6 (r6_0 G r0_6))
            · rcases e41 G with r4_11|b4_11
              · exact Or.inl (fast9 130038879485985 0 1 5 9 8 10 11 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_8 G) r8_10 (r10_11 G) (r11_4 G r4_11) r4_6 (r6_0 G r0_6))
              · exact Or.inr (fast10 169767760057360 1 7 6 2 3 9 8 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_9 (b9_8 G) (b8_4 G b4_8) b4_11 (b11_10 G) (b10_1 G b1_10))
          · exact Or.inr (fast10 74257032443425 0 1 10 11 7 2 3 9 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_7 G b7_11) (b7_2 G b2_7) (b2_3 G) b3_9 (b9_8 G) (b8_4 G b4_8) (b4_0 G b0_4))
        · exact Or.inr (fast10 74248542525985 0 1 10 11 7 6 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) b6_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
      · exact Or.inr (fast10 169687717734160 1 5 4 8 9 3 2 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_7 b7_11 (b11_10 G) (b10_1 G b1_10))
    · rcases e13 G with r1_5|b1_5
      · rcases e2 G with r0_4|b0_4
        · rcases e48 G with r6_8|b6_8
          · rcases e57 G with r8_11|b8_11
            · rcases e10 G with r1_2|b1_2
              · exact Or.inl (fast9 6004373275425 0 1 2 3 10 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_10 (r10_8 G r8_10) (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
              · rcases e43 G with r5_7|b5_7
                · rcases e40 G with r4_10|b4_10
                  · exact Or.inl (fast9 131968326500385 0 1 5 7 6 8 11 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_7 (r7_6 G) r6_8 r8_11 (r11_10 G) (r10_4 G r4_10) (r4_0 G r0_4))
                  · exact Or.inr (fast10 76446928640545 0 1 7 11 10 4 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_11 (b11_10 G) (b10_4 G b4_10) b4_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                · exact Or.inr (fast10 371959743265 0 1 2 3 9 8 4 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_7 (b7_6 G) (b6_0 G b0_6))
            · exact Or.inr (fast10 74103654479905 0 1 10 11 8 9 3 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_7 (b7_6 G) (b6_0 G b0_6))
          · exact Or.inr (fast10 74257199560225 0 1 10 11 7 2 3 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_7 G b7_11) (b7_2 G b2_7) (b2_3 G) b3_9 (b9_8 G) (b8_6 G b6_8) (b6_0 G b0_6))
        · exact Or.inr (fast10 74257032443425 0 1 10 11 7 2 3 9 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_7 G b7_11) (b7_2 G b2_7) (b2_3 G) b3_9 (b9_8 G) (b8_4 G b4_8) (b4_0 G b0_4))
      · exact Or.inr (fast10 436378826785 0 1 5 4 8 9 3 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_7 (b7_6 G) (b6_0 G b0_6))

theorem b910_426 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (r8_10 : G.red 8 10) (r5_9 : G.red 5 9) (b7_11 : G.blue 7 11) (b1_7 : G.blue 1 7) (r3_10 : G.red 3 10) (b2_7 : G.blue 2 7) (b4_8 : G.blue 4 8) (b5_11 : G.blue 5 11) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e33 G with r3_9|b3_9
  · rcases e18 G with r1_10|b1_10
    · rcases e7 G with r0_9|b0_9
      · rcases e22 G with r2_6|b2_6
        · exact Or.inl (fast9 3917119702305 0 1 10 3 2 6 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_3 G r3_10) (r3_2 G) r2_6 (r6_4 G r4_6) (r4_5 G) r5_9 (r9_0 G r0_9))
        · rcases e32 G with r3_8|b3_8
          · rcases e5 G with r0_7|b0_7
            · exact Or.inl (fast9 3644689170465 0 1 10 3 9 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_3 G r3_10) r3_9 (r9_5 G r5_9) (r5_4 G) r4_6 (r6_7 G) (r7_0 G r0_7))
            · rcases e25 G with r2_9|b2_9
              · rcases e51 G with r6_11|b6_11
                · exact Or.inl (fast9 92990446444800 2 3 8 10 11 6 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 r8_10 (r10_11 G) (r11_6 G r6_11) (r6_4 G r4_6) (r4_5 G) r5_9 (r9_2 G r2_9))
                · rcases e29 G with r3_5|b3_5
                  · rcases e54 G with r7_10|b7_10
                    · exact Or.inl (fast9 3918175567905 0 1 10 7 6 4 5 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_7 G r7_10) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_3 G r3_5) r3_9 (r9_0 G r0_9))
                    · rcases e16 G with r1_8|b1_8
                      · rcases e41 G with r4_11|b4_11
                        · exact Or.inl (fast9 111682043461665 0 1 8 3 10 11 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_3 G r3_8) r3_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) r5_9 (r9_0 G r0_9))
                        · rcases e4 G with r0_6|b0_6
                          · exact Or.inl (fast9 425360639265 0 1 8 3 2 9 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_3 G r3_8) (r3_2 G) r2_9 (r9_5 G r5_9) (r5_4 G) r4_6 (r6_0 G r0_6))
                          · rcases e49 G with r6_9|b6_9
                            · rcases e28 G with r3_4|b3_4
                              · rcases e27 G with r2_11|b2_11
                                · exact Or.inl (fast9 92990345344545 0 1 8 10 11 2 3 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) r3_5 r5_9 (r9_0 G r0_9))
                                · rcases e17 G with r1_9|b1_9
                                  · rcases e52 G with r7_8|b7_8
                                    · exact Or.inl (fast9 632518244385 0 1 8 7 6 4 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_7 G r7_8) (r7_6 G) (r6_4 G r4_6) (r4_3 G r3_4) (r3_2 G) r2_9 (r9_0 G r0_9))
                                    · rcases e13 G with r1_5|b1_5
                                      · rcases e9 G with r0_11|b0_11
                                        · exact Or.inl (fast9 167568152216865 0 1 5 3 2 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                                        · rcases e53 G with r7_9|b7_9
                                          · exact Or.inl (fast9 633630769185 0 1 8 3 5 4 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_3 G r3_8) r3_5 (r5_4 G) r4_6 (r6_7 G) r7_9 (r9_0 G r0_9))
                                          · rcases e35 G with r3_11|b3_11
                                            · exact Or.inl (fast9 113902536118305 0 1 5 4 3 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_3 G r3_4) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                                            · exact Or.inr (fast10 141034654177825 0 1 7 9 8 4 5 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_11 (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                                      · rcases e53 G with r7_9|b7_9
                                        · exact Or.inl (fast9 633630769185 0 1 8 3 5 4 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_3 G r3_8) r3_5 (r5_4 G) r4_6 (r6_7 G) r7_9 (r9_0 G r0_9))
                                        · exact Or.inr (fast10 158765482773025 0 1 5 4 8 9 7 6 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) b6_11 (b11_2 G b2_11) (b2_0 G b0_2))
                                  · exact Or.inr (fast10 123371482581025 0 1 9 8 4 5 11 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_11 (b11_2 G b2_11) b2_6 (b6_7 G) (b7_0 G b0_7))
                              · exact Or.inr (fast10 92359956597025 0 1 7 10 11 5 4 3 2 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_6 (b6_0 G b0_6))
                            · exact Or.inr (fast10 93012791590945 0 1 7 10 11 5 4 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_8 (b8_9 G) (b9_6 G b6_9) (b6_0 G b0_6))
                      · exact Or.inr (fast10 113264886549025 0 1 8 4 5 11 10 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_4 G b4_8) (b4_5 G) b5_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_2 G b2_6) (b2_0 G b0_2))
                  · rcases e57 G with r8_11|b8_11
                    · rcases e40 G with r4_10|b4_10
                      · rcases e31 G with r3_7|b3_7
                        · exact Or.inl (fast9 3918461878305 0 1 10 3 7 6 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_3 G r3_10) r3_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_9 (r9_0 G r0_9))
                        · rcases e16 G with r1_8|b1_8
                          · rcases e17 G with r1_9|b1_9
                            · rcases e21 G with r2_5|b2_5
                              · exact Or.inl (fast9 5029413357345 0 1 8 10 4 5 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_10 (r10_4 G r4_10) (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_9 (r9_0 G r0_9))
                              · rcases e3 G with r0_5|b0_5
                                · exact Or.inl (fast9 7984354190625 0 1 8 9 2 3 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_10 (r10_4 G r4_10) (r4_5 G) (r5_0 G r0_5))
                                · rcases e58 G with r9_10|b9_10
                                  · rcases e4 G with r0_6|b0_6
                                    · exact Or.inl (fast9 425360639265 0 1 8 3 2 9 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_3 G r3_8) (r3_2 G) r2_9 (r9_5 G r5_9) (r5_4 G) r4_6 (r6_0 G r0_6))
                                    · rcases e53 G with r7_9|b7_9
                                      · exact Or.inl (fast9 76499927826465 0 1 8 11 10 4 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_11 (r11_10 G) (r10_4 G r4_10) r4_6 (r6_7 G) r7_9 (r9_0 G r0_9))
                                      · exact Or.inr (fast10 297333590305 0 1 7 9 8 4 5 3 2 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_6 (b6_0 G b0_6))
                                  · exact Or.inr (fast10 95074279555105 0 1 7 6 11 10 9 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_0 G b0_5))
                            · exact Or.inr (fast10 226180298785 0 1 9 8 4 5 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_6 (b6_7 G) (b7_0 G b0_7))
                          · exact Or.inr (fast10 105568271637025 0 1 8 4 5 11 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_4 G b4_8) (b4_5 G) b5_11 (b11_6 G b6_11) (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
                      · exact Or.inr (fast10 94558881290785 0 1 7 6 11 10 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
                    · exact Or.inr (fast10 87987581327905 0 1 7 6 11 8 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_11 (b11_8 G b8_11) (b8_4 G b4_8) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
              · rcases e54 G with r7_10|b7_10
                · rcases e11 G with r1_3|b1_3
                  · exact Or.inl (fast9 5017973501985 0 1 3 10 7 6 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_10 (r10_7 G r7_10) (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_9 (r9_0 G r0_9))
                  · exact Or.inr (fast10 158701734802465 0 1 3 2 9 8 4 5 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_11 (b11_7 G b7_11) (b7_0 G b0_7))
                · exact Or.inr (fast10 93012623821345 0 1 7 10 11 5 4 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_8 (b8_9 G) (b9_2 G b2_9) (b2_0 G b0_2))
          · rcases e54 G with r7_10|b7_10
            · rcases e14 G with r1_6|b1_6
              · rcases e9 G with r0_11|b0_11
                · exact Or.inl (fast9 167538140147745 0 1 6 4 5 9 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) r5_9 (r9_3 G r3_9) r3_10 (r10_11 G) (r11_0 G r0_11))
                · exact Or.inr (fast10 175952807617825 0 1 7 6 2 3 8 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_8 (b8_4 G b4_8) (b4_5 G) b5_11 (b11_0 G b0_11))
              · exact Or.inr (fast10 87996420823585 0 1 6 7 11 5 4 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_5 G b5_11) (b5_4 G) b4_8 (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
            · exact Or.inr (fast10 92394148567585 0 1 7 10 11 5 4 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_8 (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
      · rcases e30 G with r3_6|b3_6
        · rcases e35 G with r3_11|b3_11
          · rcases e26 G with r2_10|b2_10
            · rcases e5 G with r0_7|b0_7
              · exact Or.inl (fast9 3644689170465 0 1 10 3 9 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_3 G r3_10) r3_9 (r9_5 G r5_9) (r5_4 G) r4_6 (r6_7 G) (r7_0 G r0_7))
              · rcases e11 G with r1_3|b1_3
                · rcases e50 G with r6_10|b6_10
                  · rcases e2 G with r0_4|b0_4
                    · exact Or.inl (fast9 6004373271585 0 1 3 2 10 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_10 (r10_8 G r8_10) (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
                    · rcases e3 G with r0_5|b0_5
                      · exact Or.inl (fast9 6893549924385 0 1 3 9 8 10 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_9 (r9_8 G) r8_10 (r10_6 G r6_10) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                      · rcases e32 G with r3_8|b3_8
                        · rcases e4 G with r0_6|b0_6
                          · exact Or.inl (fast9 4831997079585 0 1 3 10 8 9 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_10 (r10_8 G r8_10) (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_6 (r6_0 G r0_6))
                          · rcases e14 G with r1_6|b1_6
                            · exact Or.inl (fast9 4831997076240 1 3 2 10 8 9 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_10 (r10_8 G r8_10) (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_6 (r6_1 G r1_6))
                            · rcases e54 G with r7_10|b7_10
                              · exact Or.inl (fast9 10185638027280 1 3 8 9 5 4 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 r3_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_6 (r6_7 G) r7_10 (r10_1 G r1_10))
                              · exact Or.inr (fast10 111777655816225 0 1 6 7 10 11 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_8 (b8_9 G) (b9_0 G b0_9))
                        · rcases e51 G with r6_11|b6_11
                          · exact Or.inl (fast9 63187632595200 2 3 11 6 4 5 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_6 G r6_11) (r6_4 G r4_6) (r4_5 G) r5_9 (r9_8 G) r8_10 (r10_2 G r2_10))
                          · exact Or.inr (fast10 87996169165345 0 1 7 6 11 5 4 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_11 (b11_5 G b5_11) (b5_4 G) b4_8 (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                  · exact Or.inr (fast10 111777404157985 0 1 7 6 10 11 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_8 (b8_9 G) (b9_0 G b0_9))
                · exact Or.inr (fast10 106280315794465 0 1 3 2 7 11 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_7 b7_11 (b11_5 G b5_11) (b5_4 G) b4_8 (b8_9 G) (b9_0 G b0_9))
            · exact Or.inr (fast10 111777337050145 0 1 7 2 10 11 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_2 G b2_7) b2_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_8 (b8_9 G) (b9_0 G b0_9))
          · exact Or.inr (fast10 106279778931745 0 1 7 2 3 11 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_2 G b2_7) (b2_3 G) b3_11 (b11_5 G b5_11) (b5_4 G) b4_8 (b8_9 G) (b9_0 G b0_9))
        · exact Or.inr (fast10 106280382902785 0 2 3 6 7 11 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_6 (b6_7 G) b7_11 (b11_5 G b5_11) (b5_4 G) b4_8 (b8_9 G) (b9_0 G b0_9))
    · rcases e4 G with r0_6|b0_6
      · rcases e53 G with r7_9|b7_9
        · rcases e32 G with r3_8|b3_8
          · rcases e19 G with r1_11|b1_11
            · exact Or.inl (fast9 57683709284385 0 1 11 10 3 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_3 G r3_10) r3_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_0 G r0_6))
            · rcases e25 G with r2_9|b2_9
              · rcases e9 G with r0_11|b0_11
                · exact Or.inl (fast9 167469402781185 0 6 4 5 9 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_4 G r4_6) (r4_5 G) r5_9 (r9_2 G r2_9) (r2_3 G) r3_10 (r10_11 G) (r11_0 G r0_11))
                · rcases e29 G with r3_5|b3_5
                  · rcases e10 G with r1_2|b1_2
                    · exact Or.inl (fast9 433950573345 0 1 2 3 8 9 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_6 (r6_0 G r0_6))
                    · rcases e48 G with r6_8|b6_8
                      · rcases e41 G with r4_11|b4_11
                        · exact Or.inl (fast9 92992602251520 2 3 8 10 11 4 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 r8_10 (r10_11 G) (r11_4 G r4_11) r4_6 (r6_7 G) r7_9 (r9_2 G r2_9))
                        · rcases e49 G with r6_9|b6_9
                          · rcases e12 G with r1_4|b1_4
                            · exact Or.inl (fast9 483339228705 0 1 4 5 3 2 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_9 (r9_7 G r7_9) (r7_6 G) (r6_0 G r0_6))
                            · rcases e27 G with r2_11|b2_11
                              · exact Or.inl (fast9 167568236355840 2 3 5 4 6 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_6 r6_9 (r9_8 G) r8_10 (r10_11 G) (r11_2 G r2_11))
                              · rcases e59 G with r9_11|b9_11
                                · exact Or.inl (fast9 149078402146560 2 3 5 4 6 8 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_6 r6_8 r8_10 (r10_11 G) (r11_9 G r9_11) (r9_2 G r2_9))
                                · rcases e43 G with r5_7|b5_7
                                  · rcases e51 G with r6_11|b6_11
                                    · exact Or.inl (fast9 113902619992320 2 3 5 4 6 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_6 r6_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9))
                                    · rcases e1 G with r0_3|b0_3
                                      · rcases e13 G with r1_5|b1_5
                                        · exact Or.inl (fast9 6006665920545 0 1 5 3 10 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) r3_10 (r10_8 G r8_10) (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_0 G r0_6))
                                        · exact Or.inr (fast10 123581647555105 0 1 5 4 8 9 11 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_9 G) b9_11 (b11_6 G b6_11) (b6_7 G) (b7_2 G b2_7) (b2_0 G b0_2))
                                      · exact Or.inr (fast10 105916158683425 0 1 4 8 9 11 6 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_8 (b8_9 G) b9_11 (b11_6 G b6_11) (b6_7 G) (b7_2 G b2_7) (b2_3 G) (b3_0 G b0_3))
                                  · exact Or.inr (fast10 74039071017505 0 1 10 11 9 8 4 5 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_7 (b7_2 G b2_7) (b2_0 G b0_2))
                          · exact Or.inr (fast10 176365409665825 0 1 2 7 6 9 8 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_7 (b7_6 G) b6_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_11 (b11_0 G b0_11))
                      · exact Or.inr (fast10 73699899607585 0 1 10 11 5 4 8 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_8 (b8_6 G b6_8) (b6_7 G) (b7_2 G b2_7) (b2_0 G b0_2))
                  · rcases e17 G with r1_9|b1_9
                    · rcases e59 G with r9_11|b9_11
                      · rcases e48 G with r6_8|b6_8
                        · rcases e10 G with r1_2|b1_2
                          · exact Or.inl (fast9 433950573345 0 1 2 3 8 9 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_6 (r6_0 G r0_6))
                          · rcases e52 G with r7_8|b7_8
                            · exact Or.inl (fast9 6835591468065 0 1 9 2 3 10 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) (r2_3 G) r3_10 (r10_8 G r8_10) (r8_7 G r7_8) (r7_6 G) (r6_0 G r0_6))
                            · exact Or.inr (fast10 73694399928865 0 1 10 11 7 8 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_7 G b7_11) b7_8 (b8_4 G b4_8) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
                        · exact Or.inr (fast10 73699899607585 0 1 10 11 5 4 8 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_8 (b8_6 G b6_8) (b6_7 G) (b7_2 G b2_7) (b2_0 G b0_2))
                      · exact Or.inr (fast10 176575507551265 0 1 7 2 3 5 4 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_2 G b2_7) (b2_3 G) b3_5 (b5_4 G) b4_8 (b8_9 G) b9_11 (b11_0 G b0_11))
                    · exact Or.inr (fast10 176147621312545 0 1 9 8 4 5 3 2 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_7 b7_11 (b11_0 G b0_11))
              · rcases e46 G with r5_10|b5_10
                · rcases e1 G with r0_3|b0_3
                  · rcases e14 G with r1_6|b1_6
                    · exact Or.inl (fast9 9238530527265 0 1 6 4 5 9 8 10 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) r5_9 (r9_8 G) r8_10 (r10_3 G r3_10) (r3_0 G r0_3))
                    · exact Or.inr (fast10 88614896077345 0 1 6 7 11 5 4 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_5 G b5_11) (b5_4 G) b4_8 (b8_9 G) (b9_2 G b2_9) (b2_0 G b0_2))
                  · exact Or.inr (fast10 70949375748385 0 1 7 11 5 4 8 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_11 (b11_5 G b5_11) (b5_4 G) b4_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) (b3_0 G b0_3))
                · exact Or.inr (fast10 76519949404705 0 1 7 11 10 5 4 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_8 (b8_9 G) (b9_2 G b2_9) (b2_0 G b0_2))
          · rcases e51 G with r6_11|b6_11
            · rcases e3 G with r0_5|b0_5
              · rcases e39 G with r4_9|b4_9
                · rcases e10 G with r1_2|b1_2
                  · exact Or.inl (fast9 345335415585 0 1 2 3 9 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_9 (r9_7 G r7_9) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                  · rcases e14 G with r1_6|b1_6
                    · exact Or.inl (fast9 76347398971425 0 1 6 11 10 3 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_11 (r11_10 G) (r10_3 G r3_10) r3_9 (r9_4 G r4_9) (r4_5 G) (r5_0 G r0_5))
                    · exact Or.inr (fast10 87996420823585 0 1 6 7 11 5 4 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_5 G b5_11) (b5_4 G) b4_8 (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                · exact Or.inr (fast10 70884951235105 0 1 7 11 5 4 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_11 (b11_5 G b5_11) (b5_4 G) b4_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
              · exact Or.inr (fast10 73702992082465 0 1 10 11 7 2 3 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_7 G b7_11) (b7_2 G b2_7) (b2_3 G) b3_8 (b8_4 G b4_8) (b4_5 G) (b5_0 G b0_5))
            · exact Or.inr (fast10 87996169165345 0 1 7 6 11 5 4 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_11 (b11_5 G b5_11) (b5_4 G) b4_8 (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
        · exact Or.inr (fast10 74249521203745 0 1 10 11 5 4 8 9 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_8 (b8_9 G) (b9_7 G b7_9) (b7_2 G b2_7) (b2_0 G b0_2))
      · rcases e53 G with r7_9|b7_9
        · rcases e24 G with r2_8|b2_8
          · rcases e28 G with r3_4|b3_4
            · rcases e7 G with r0_9|b0_9
              · rcases e51 G with r6_11|b6_11
                · exact Or.inl (fast9 132186313662720 2 3 9 5 4 6 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_5 G r5_9) (r5_4 G) r4_6 r6_11 (r11_10 G) (r10_8 G r8_10) (r8_2 G r2_8))
                · rcases e29 G with r3_5|b3_5
                  · rcases e58 G with r9_10|b9_10
                    · exact Or.inl (fast9 9317481980160 2 3 5 4 6 7 9 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_6 (r6_7 G) r7_9 r9_10 (r10_8 G r8_10) (r8_2 G r2_8))
                    · exact Or.inr (fast10 144334967406625 0 1 10 9 8 4 5 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_9 G b9_10) (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_11 (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                  · rcases e59 G with r9_11|b9_11
                    · exact Or.inl (fast9 132393776390400 2 3 4 6 7 9 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 r4_6 (r6_7 G) r7_9 r9_11 (r11_10 G) (r10_8 G r8_10) (r8_2 G r2_8))
                    · exact Or.inr (fast10 70738925558305 0 1 7 11 9 8 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_11 (b11_9 G b9_11) (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
              · exact Or.inr (fast10 111777370603585 0 6 7 1 10 11 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_6 (b6_7 G) (b7_1 G b1_7) b1_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_8 (b8_9 G) (b9_0 G b0_9))
            · exact Or.inr (fast10 73669868419105 0 1 10 11 5 4 3 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_7 (b7_6 G) (b6_0 G b0_6))
          · exact Or.inr (fast10 73699933161505 0 1 10 11 5 4 8 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_8 (b8_2 G b2_8) b2_7 (b7_6 G) (b6_0 G b0_6))
        · exact Or.inr (fast10 74249521203745 0 1 10 11 5 4 8 9 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_8 (b8_9 G) (b9_7 G b7_9) (b7_2 G b2_7) (b2_0 G b0_2))
  · exact Or.inr (fast10 70949375744545 0 1 7 11 5 4 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_11 (b11_5 G b5_11) (b5_4 G) b4_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))

theorem b910_427 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (r8_10 : G.red 8 10) (r5_9 : G.red 5 9) (b7_11 : G.blue 7 11) (b1_7 : G.blue 1 7) (b3_10 : G.blue 3 10) (r4_11 : G.red 4 11) (r6_8 : G.red 6 8) (r6_9 : G.red 6 9) (r0_7 : G.red 0 7) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e18 G with r1_10|b1_10
  · exact Or.inl (fast9 3661869023265 0 1 10 8 9 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_6 (r6_7 G) (r7_0 G r0_7))
  · rcases e13 G with r1_5|b1_5
    · exact Or.inl (fast9 94590618304545 0 1 5 4 11 10 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_10 G) (r10_8 G r8_10) (r8_6 G r6_8) (r6_7 G) (r7_0 G r0_7))
    · rcases e19 G with r1_11|b1_11
      · exact Or.inl (fast9 53221495406625 0 1 11 4 5 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_4 G r4_11) (r4_5 G) r5_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_0 G r0_7))
      · rcases e42 G with r5_6|b5_6
        · rcases e38 G with r4_8|b4_8
          · rcases e17 G with r1_9|b1_9
            · exact Or.inl (fast9 111276563300385 0 1 9 8 10 11 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_11 G) (r11_4 G r4_11) r4_6 (r6_7 G) (r7_0 G r0_7))
            · rcases e9 G with r0_11|b0_11
              · exact Or.inl (fast9 167568741761025 0 7 6 4 5 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
              · rcases e20 G with r2_4|b2_4
                · rcases e11 G with r1_3|b1_3
                  · exact Or.inl (fast9 483593106465 0 1 3 2 4 5 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_4 (r4_5 G) r5_9 (r9_6 G r6_9) (r6_7 G) (r7_0 G r0_7))
                  · rcases e10 G with r1_2|b1_2
                    · exact Or.inl (fast9 444937274145 0 1 2 4 5 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_4 (r4_5 G) r5_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_0 G r0_7))
                    · rcases e1 G with r0_3|b0_3
                      · exact Or.inl (fast9 444937282305 0 3 2 4 5 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_4 (r4_5 G) r5_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_0 G r0_7))
                      · rcases e22 G with r2_6|b2_6
                        · rcases e35 G with r3_11|b3_11
                          · exact Or.inl (fast9 57745994031360 2 3 11 10 8 4 5 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_4 G r4_8) (r4_5 G) r5_9 (r9_6 G r6_9) (r6_2 G r2_6))
                          · rcases e24 G with r2_8|b2_8
                            · rcases e31 G with r3_7|b3_7
                              · exact Or.inl (fast9 131980928098560 2 3 7 6 5 4 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) (r6_5 G r5_6) (r5_4 G) r4_11 (r11_10 G) (r10_8 G r8_10) (r8_2 G r2_8))
                              · rcases e8 G with r0_10|b0_10
                                · exact Or.inl (fast9 10411594548225 0 7 6 2 4 5 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_6 G) (r6_2 G r2_6) r2_4 (r4_5 G) r5_9 (r9_8 G) r8_10 (r10_0 G r0_10))
                                · rcases e30 G with r3_6|b3_6
                                  · exact Or.inl (fast9 148803492061440 2 3 6 5 9 8 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_5 G r5_6) r5_9 (r9_8 G) r8_10 (r10_11 G) (r11_4 G r4_11) (r4_2 G r2_4))
                                  · rcases e6 G with r0_8|b0_8
                                    · exact Or.inl (fast9 132255520784385 0 7 6 9 5 4 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_6 G) r6_9 (r9_5 G r5_9) (r5_4 G) r4_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                                    · exact Or.inr (fast10 113912531923585 0 2 3 6 7 11 10 1 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_6 (b6_7 G) b7_11 (b11_10 G) (b10_1 G b1_10) b1_9 (b9_8 G) (b8_0 G b0_8))
                            · rcases e30 G with r3_6|b3_6
                              · exact Or.inl (fast9 148803492061440 2 3 6 5 9 8 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_5 G r5_6) r5_9 (r9_8 G) r8_10 (r10_11 G) (r11_4 G r4_11) (r4_2 G r2_4))
                              · rcases e7 G with r0_9|b0_9
                                · exact Or.inl (fast9 113903120221185 0 7 6 2 4 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_6 G) (r6_2 G r2_6) r2_4 r4_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                                · exact Or.inr (fast10 74394571405345 0 1 10 11 7 6 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_8 (b8_9 G) (b9_0 G b0_9))
                        · rcases e32 G with r3_8|b3_8
                          · rcases e6 G with r0_8|b0_8
                            · exact Or.inl (fast9 314125485825 0 7 6 9 5 4 2 3 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_6 G) r6_9 (r9_5 G r5_9) (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_8 (r8_0 G r0_8))
                            · exact Or.inr (fast10 113912531919745 0 3 2 6 7 11 10 1 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 (b3_2 G) b2_6 (b6_7 G) b7_11 (b11_10 G) (b10_1 G b1_10) b1_9 (b9_8 G) (b8_0 G b0_8))
                          · exact Or.inr (fast10 129968008878625 0 1 9 8 3 10 11 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_3 G b3_8) b3_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_2 G b2_6) (b2_0 G b0_2))
                · rcases e32 G with r3_8|b3_8
                  · rcases e30 G with r3_6|b3_6
                    · rcases e26 G with r2_10|b2_10
                      · exact Or.inl (fast9 151002515185920 2 3 6 5 9 8 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_5 G r5_6) r5_9 (r9_8 G) (r8_4 G r4_8) r4_11 (r11_10 G) (r10_2 G r2_10))
                      · rcases e6 G with r0_8|b0_8
                        · exact Or.inl (fast9 132255520784385 0 7 6 9 5 4 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_6 G) r6_9 (r9_5 G r5_9) (r5_4 G) r4_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                        · exact Or.inr (fast10 186032219129665 0 8 9 1 5 4 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_8 (b8_9 G) (b9_1 G b1_9) b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_10 (b10_11 G) (b11_0 G b0_11))
                    · rcases e3 G with r0_5|b0_5
                      · exact Or.inl (fast9 76375660888065 0 5 4 11 10 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) r4_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_0 G r0_7))
                      · exact Or.inr (fast10 73668733007905 0 1 10 11 7 6 3 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_4 (b4_5 G) (b5_0 G b0_5))
                  · rcases e3 G with r0_5|b0_5
                    · exact Or.inl (fast9 76375660888065 0 5 4 11 10 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) r4_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_0 G r0_7))
                    · exact Or.inr (fast10 186324273550465 0 5 4 2 3 8 9 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_8 (b8_9 G) (b9_1 G b1_9) b1_10 (b10_11 G) (b11_0 G b0_11))
          · rcases e25 G with r2_9|b2_9
            · rcases e7 G with r0_9|b0_9
              · exact Or.inl (fast9 113903124414465 0 7 6 5 4 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_6 G) (r6_5 G r5_6) (r5_4 G) r4_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
              · exact Or.inr (fast10 93084834083425 0 2 3 10 11 1 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_10 (b10_11 G) (b11_1 G b1_11) b1_5 (b5_4 G) b4_8 (b8_9 G) (b9_0 G b0_9))
            · exact Or.inr (fast10 167489231353360 1 5 4 8 9 2 3 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_10 (b10_11 G) (b11_7 G b7_11) (b7_1 G b1_7))
        · rcases e28 G with r3_4|b3_4
          · rcases e25 G with r2_9|b2_9
            · rcases e2 G with r0_4|b0_4
              · rcases e11 G with r1_3|b1_3
                · exact Or.inl (fast9 346154284065 0 1 3 2 9 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_9 (r9_5 G r5_9) (r5_4 G) r4_6 (r6_7 G) (r7_0 G r0_7))
                · rcases e35 G with r3_11|b3_11
                  · exact Or.inl (fast9 76375658737665 0 4 3 11 10 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_3 G r3_4) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_0 G r0_7))
                  · rcases e24 G with r2_8|b2_8
                    · rcases e40 G with r4_10|b4_10
                      · rcases e10 G with r1_2|b1_2
                        · exact Or.inl (fast9 483593110305 0 1 2 3 4 5 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_4 (r4_5 G) r5_9 (r9_6 G r6_9) (r6_7 G) (r7_0 G r0_7))
                        · rcases e9 G with r0_11|b0_11
                          · exact Or.inl (fast9 167156419679745 0 7 6 4 3 2 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_6 G) (r6_4 G r4_6) (r4_3 G r3_4) (r3_2 G) r2_8 r8_10 (r10_11 G) (r11_0 G r0_11))
                          · rcases e31 G with r3_7|b3_7
                            · exact Or.inl (fast9 57610812425985 0 4 11 10 8 9 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 r4_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_7 (r7_0 G r0_7))
                            · rcases e12 G with r1_4|b1_4
                              · exact Or.inl (fast9 509356492065 0 1 4 3 2 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) (r3_2 G) r2_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_0 G r0_7))
                              · exact Or.inr (fast10 131943094262305 0 1 4 5 6 7 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 (b6_7 G) b7_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
                      · exact Or.inr (fast10 148434947840545 0 1 7 6 5 4 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                    · rcases e53 G with r7_9|b7_9
                      · exact Or.inl (fast9 76512812540160 2 3 4 11 10 8 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 r4_11 (r11_10 G) (r10_8 G r8_10) (r8_6 G r6_8) (r6_7 G) r7_9 (r9_2 G r2_9))
                      · exact Or.inr (fast10 186187958486800 1 5 6 7 9 8 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 b5_6 (b6_7 G) b7_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_10 (b10_11 G) (b11_1 G b1_11))
              · exact Or.inr (fast10 92361000104545 0 2 3 10 11 1 7 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_10 (b10_11 G) (b11_1 G b1_11) b1_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) (b4_0 G b0_4))
            · rcases e6 G with r0_8|b0_8
              · exact Or.inl (fast9 132255520784385 0 7 6 9 5 4 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_6 G) r6_9 (r9_5 G r5_9) (r5_4 G) r4_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
              · rcases e35 G with r3_11|b3_11
                · rcases e20 G with r2_4|b2_4
                  · exact Or.inl (fast9 57677225468160 2 3 11 10 8 6 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_6 G r6_8) r6_9 (r9_5 G r5_9) (r5_4 G) (r4_2 G r2_4))
                  · exact Or.inr (fast10 53439147477025 0 1 11 7 6 5 4 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_7 G b7_11) (b7_6 G) (b6_5 G b5_6) (b5_4 G) (b4_2 G b2_4) b2_9 (b9_8 G) (b8_0 G b0_8))
                · exact Or.inr (fast10 106215953692705 0 1 5 6 7 11 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_6 (b6_7 G) b7_11 (b11_3 G b3_11) (b3_2 G) b2_9 (b9_8 G) (b8_0 G b0_8))
          · exact Or.inr (fast10 73668729805345 0 1 10 11 7 6 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_5 G b5_6) (b5_4 G) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))

theorem b910_428 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (r8_10 : G.red 8 10) (r5_9 : G.red 5 9) (b7_11 : G.blue 7 11) (b1_7 : G.blue 1 7) (b3_10 : G.blue 3 10) (r4_11 : G.red 4 11) (r6_8 : G.red 6 8) (r6_9 : G.red 6 9) (b0_7 : G.blue 0 7) (r3_5 : G.red 3 5) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e23 G with r2_7|b2_7
  · exact Or.inl (fast9 94590618312960 2 3 5 4 11 10 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_11 (r11_10 G) (r10_8 G r8_10) (r8_6 G r6_8) (r6_7 G) (r7_2 G r2_7))
  · rcases e31 G with r3_7|b3_7
    · exact Or.inl (fast9 76375660892160 3 5 4 11 10 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_5 (r5_4 G) r4_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_3 G r3_7))
    · rcases e22 G with r2_6|b2_6
      · exact Or.inl (fast9 95137974984960 2 3 5 4 11 10 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_6 G r6_9) (r6_2 G r2_6))
      · rcases e17 G with r1_9|b1_9
        · rcases e3 G with r0_5|b0_5
          · exact Or.inl (fast9 129970082414625 0 1 9 6 8 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) r6_8 r8_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) (r5_0 G r0_5))
          · rcases e25 G with r2_9|b2_9
            · exact Or.inl (fast9 95206677684480 2 3 5 4 11 10 8 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_11 (r11_10 G) (r10_8 G r8_10) (r8_6 G r6_8) r6_9 (r9_2 G r2_9))
            · rcases e19 G with r1_11|b1_11
              · rcases e38 G with r4_8|b4_8
                · rcases e26 G with r2_10|b2_10
                  · exact Or.inl (fast9 167263262238480 1 9 6 4 5 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_9 (r9_6 G r6_9) (r6_4 G r4_6) (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_10 (r10_11 G) (r11_1 G r1_11))
                  · rcases e4 G with r0_6|b0_6
                    · exact Or.inl (fast9 113490371346465 0 1 9 5 4 11 10 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_5 G r5_9) (r5_4 G) r4_11 (r11_10 G) (r10_8 G r8_10) (r8_6 G r6_8) (r6_0 G r0_6))
                    · rcases e44 G with r5_8|b5_8
                      · rcases e40 G with r4_10|b4_10
                        · rcases e27 G with r2_11|b2_11
                          · exact Or.inl (fast9 158480072013840 1 9 8 6 4 5 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_9 (r9_8 G) (r8_6 G r6_8) (r6_4 G r4_6) (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_11 (r11_1 G r1_11))
                          · rcases e10 G with r1_2|b1_2
                            · exact Or.inl (fast9 167155937391120 1 2 3 5 4 6 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_5 (r5_4 G) r4_6 r6_8 r8_10 (r10_11 G) (r11_1 G r1_11))
                            · rcases e6 G with r0_8|b0_8
                              · exact Or.inl (fast9 57694436524065 0 1 11 10 4 5 9 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) r5_9 (r9_6 G r6_9) r6_8 (r8_0 G r0_8))
                              · rcases e37 G with r4_7|b4_7
                                · exact Or.inl (fast9 167294717394960 1 9 5 4 7 6 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_9 (r9_5 G r5_9) (r5_4 G) r4_7 (r7_6 G) r6_8 r8_10 (r10_11 G) (r11_1 G r1_11))
                                · exact Or.inr (fast10 95220501018625 0 5 4 7 11 10 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) b4_7 b7_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_9 (b9_8 G) (b8_0 G b0_8))
                        · rcases e52 G with r7_8|b7_8
                          · exact Or.inl (fast9 167294969053200 1 9 5 4 6 7 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_9 (r9_5 G r5_9) (r5_4 G) r4_6 (r6_7 G) r7_8 r8_10 (r10_11 G) (r11_1 G r1_11))
                          · exact Or.inr (fast10 9157686687265 0 1 7 8 9 2 3 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_10 (b10_4 G b4_10) (b4_5 G) (b5_0 G b0_5))
                      · exact Or.inr (fast10 76455528654625 0 1 7 11 10 3 2 9 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_9 (b9_8 G) (b8_5 G b5_8) (b5_0 G b0_5))
                · exact Or.inr (fast10 167489231353345 0 5 4 8 9 2 3 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) b4_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_10 (b10_11 G) (b11_7 G b7_11) (b7_0 G b0_7))
              · rcases e38 G with r4_8|b4_8
                · rcases e6 G with r0_8|b0_8
                  · rcases e37 G with r4_7|b4_7
                    · exact Or.inl (fast9 132187618148385 0 1 9 6 7 4 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) (r6_7 G) (r7_4 G r4_7) r4_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                    · exact Or.inr (fast10 57176880666145 0 1 11 10 3 2 6 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) (b5_0 G b0_5))
                  · exact Or.inr (fast10 57837757683745 0 1 11 10 3 7 6 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_3 G b3_10) b3_7 (b7_6 G) (b6_2 G b2_6) b2_9 (b9_8 G) (b8_0 G b0_8))
                · exact Or.inr (fast10 53293039048225 0 1 11 7 3 2 9 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_7 G b7_11) (b7_3 G b3_7) (b3_2 G) b2_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_0 G b0_5))
        · rcases e57 G with r8_11|b8_11
          · rcases e26 G with r2_10|b2_10
            · exact Or.inl (fast9 151075561939200 2 3 5 4 6 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_6 r6_9 (r9_8 G) r8_11 (r11_10 G) (r10_2 G r2_10))
            · rcases e32 G with r3_8|b3_8
              · rcases e46 G with r5_10|b5_10
                · rcases e25 G with r2_9|b2_9
                  · exact Or.inl (fast9 95206677684480 2 3 5 4 11 10 8 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_11 (r11_10 G) (r10_8 G r8_10) (r8_6 G r6_8) r6_9 (r9_2 G r2_9))
                  · rcases e2 G with r0_4|b0_4
                    · rcases e10 G with r1_2|b1_2
                      · exact Or.inl (fast9 442521699105 0 1 2 3 5 9 8 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 r5_9 (r9_8 G) (r8_6 G r6_8) (r6_4 G r4_6) (r4_0 G r0_4))
                      · rcases e14 G with r1_6|b1_6
                        · exact Or.inl (fast9 148794904215585 0 1 6 8 9 5 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_8 (r8_9 G) (r9_5 G r5_9) r5_10 (r10_11 G) (r11_4 G r4_11) (r4_0 G r0_4))
                        · rcases e37 G with r4_7|b4_7
                          · exact Or.inl (fast9 74257420062720 3 5 10 11 4 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_5 r5_10 (r10_11 G) (r11_4 G r4_11) r4_7 (r7_6 G) r6_9 (r9_8 G) (r8_3 G r3_8))
                          · rcases e19 G with r1_11|b1_11
                            · exact Or.inl (fast9 57617126326305 0 1 11 10 5 9 8 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_5 G r5_10) r5_9 (r9_8 G) (r8_6 G r6_8) (r6_4 G r4_6) (r4_0 G r0_4))
                            · rcases e44 G with r5_8|b5_8
                              · rcases e38 G with r4_8|b4_8
                                · rcases e3 G with r0_5|b0_5
                                  · rcases e6 G with r0_8|b0_8
                                    · rcases e54 G with r7_10|b7_10
                                      · exact Or.inl (fast9 148749300137985 0 4 5 9 6 7 10 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) r5_9 (r9_6 G r6_9) (r6_7 G) r7_10 (r10_11 G) (r11_8 G r8_11) (r8_0 G r0_8))
                                      · rcases e18 G with r1_10|b1_10
                                        · exact Or.inl (fast9 74187110940705 0 1 10 11 4 5 9 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) r5_9 (r9_6 G r6_9) r6_8 (r8_0 G r0_8))
                                        · rcases e16 G with r1_8|b1_8
                                          · exact Or.inl (fast9 132229251858465 0 1 8 9 6 4 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_6 G r6_9) (r6_4 G r4_6) r4_11 (r11_10 G) (r10_5 G r5_10) (r5_0 G r0_5))
                                          · rcases e47 G with r5_11|b5_11
                                            · rcases e13 G with r1_5|b1_5
                                              · exact Or.inl (fast9 92947508232225 0 1 5 10 11 4 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_10 (r10_11 G) (r11_4 G r4_11) r4_6 r6_9 (r9_8 G) (r8_0 G r0_8))
                                              · exact Or.inr (fast10 95220501018640 1 5 4 7 11 10 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_7 b7_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_9 (b9_8 G) (b8_1 G b1_8))
                                            · exact Or.inr (fast10 129745115763745 0 1 6 2 3 10 11 5 4 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_2 G b2_6) (b2_3 G) b3_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_7 (b7_0 G b0_7))
                                    · exact Or.inr (fast10 95220549056545 0 1 6 7 11 10 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_9 (b9_8 G) (b8_0 G b0_8))
                                  · exact Or.inr (fast10 129744580989985 0 1 6 2 3 10 11 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_2 G b2_6) (b2_3 G) b3_10 (b10_11 G) (b11_7 G b7_11) (b7_4 G b4_7) (b4_5 G) (b5_0 G b0_5))
                                · exact Or.inr (fast10 132166344612385 0 1 9 8 4 7 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_4 G b4_8) b4_7 b7_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
                              · exact Or.inr (fast10 150858315991585 0 1 9 8 5 4 7 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_7 b7_11 (b11_10 G) (b10_2 G b2_10) (b2_0 G b0_2))
                    · rcases e43 G with r5_7|b5_7
                      · rcases e20 G with r2_4|b2_4
                        · exact Or.inl (fast9 148461000925440 2 3 5 7 6 8 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 r5_7 (r7_6 G) r6_8 r8_10 (r10_11 G) (r11_4 G r4_11) (r4_2 G r2_4))
                        · rcases e58 G with r9_10|b9_10
                          · exact Or.inl (fast9 113838983024640 3 5 7 6 4 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_5 r5_7 (r7_6 G) (r6_4 G r4_6) r4_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_3 G r3_8))
                          · rcases e44 G with r5_8|b5_8
                            · rcases e21 G with r2_5|b2_5
                              · exact Or.inl (fast9 132229251866880 2 3 8 9 6 4 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_9 G) (r9_6 G r6_9) (r6_4 G r4_6) r4_11 (r11_10 G) (r10_5 G r5_10) (r5_2 G r2_5))
                              · exact Or.inr (fast10 92566755899425 0 1 9 10 11 7 3 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 b9_10 (b10_11 G) (b11_7 G b7_11) (b7_3 G b3_7) (b3_2 G) b2_5 (b5_4 G) (b4_0 G b0_4))
                            · exact Or.inr (fast10 7113281262625 0 1 7 2 3 10 9 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_2 G b2_7) (b2_3 G) b3_10 (b10_9 G b9_10) (b9_8 G) (b8_5 G b5_8) (b5_4 G) (b4_0 G b0_4))
                      · exact Or.inr (fast10 129950688105505 0 1 9 2 3 10 11 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_2 G b2_9) (b2_3 G) b3_10 (b10_11 G) (b11_7 G b7_11) (b7_5 G b5_7) (b5_4 G) (b4_0 G b0_4))
                · rcases e38 G with r4_8|b4_8
                  · rcases e2 G with r0_4|b0_4
                    · rcases e10 G with r1_2|b1_2
                      · exact Or.inl (fast9 442521699105 0 1 2 3 5 9 8 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 r5_9 (r9_8 G) (r8_6 G r6_8) (r6_4 G r4_6) (r4_0 G r0_4))
                      · rcases e39 G with r4_9|b4_9
                        · rcases e27 G with r2_11|b2_11
                          · exact Or.inl (fast9 167568236355840 2 3 5 4 6 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_6 r6_9 (r9_8 G) r8_10 (r10_11 G) (r11_2 G r2_11))
                          · rcases e44 G with r5_8|b5_8
                            · rcases e54 G with r7_10|b7_10
                              · exact Or.inl (fast9 148749299159040 3 5 4 9 6 7 10 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_5 (r5_4 G) r4_9 (r9_6 G r6_9) (r6_7 G) r7_10 (r10_11 G) (r11_8 G r8_11) (r8_3 G r3_8))
                              · rcases e52 G with r7_8|b7_8
                                · rcases e18 G with r1_10|b1_10
                                  · exact Or.inl (fast9 3798202908705 0 1 10 8 7 6 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_7 G r7_8) (r7_6 G) r6_9 (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
                                  · rcases e19 G with r1_11|b1_11
                                    · exact Or.inl (fast9 53276226158625 0 1 11 8 7 6 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_8 G r8_11) (r8_7 G r7_8) (r7_6 G) r6_9 (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
                                    · rcases e24 G with r2_8|b2_8
                                      · rcases e11 G with r1_3|b1_3
                                        · exact Or.inl (fast9 502620828705 0 1 3 2 8 6 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_8 (r8_6 G r6_8) r6_9 (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
                                        · rcases e28 G with r3_4|b3_4
                                          · rcases e14 G with r1_6|b1_6
                                            · exact Or.inl (fast9 22607918625 0 1 6 7 8 2 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_8 (r8_2 G r2_8) (r2_3 G) r3_5 (r5_4 G) (r4_0 G r0_4))
                                            · rcases e59 G with r9_11|b9_11
                                              · exact Or.inl (fast9 132392454201600 2 3 5 4 6 9 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_6 r6_9 r9_11 (r11_10 G) (r10_8 G r8_10) (r8_2 G r2_8))
                                              · rcases e6 G with r0_8|b0_8
                                                · rcases e20 G with r2_4|b2_4
                                                  · rcases e16 G with r1_8|b1_8
                                                    · rcases e37 G with r4_7|b4_7
                                                      · rcases e50 G with r6_10|b6_10
                                                        · exact Or.inl (fast9 76360333197345 0 1 8 11 10 6 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_11 (r11_10 G) (r10_6 G r6_10) r6_9 (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
                                                        · rcases e13 G with r1_5|b1_5
                                                          · exact Or.inl (fast9 40923186465 0 1 5 3 2 4 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_4 r4_6 (r6_7 G) r7_8 (r8_0 G r0_8))
                                                          · rcases e40 G with r4_10|b4_10
                                                            · rcases e35 G with r3_11|b3_11
                                                              · exact Or.inl (fast9 132229163999265 0 1 8 9 5 3 11 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_5 G r5_9) (r5_3 G r3_5) r3_11 (r11_10 G) (r10_4 G r4_10) (r4_0 G r0_4))
                                                              · rcases e12 G with r1_4|b1_4
                                                                · rcases e51 G with r6_11|b6_11
                                                                  · exact Or.inl (fast9 132323752476705 0 1 4 5 9 6 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_9 (r9_6 G r6_9) r6_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                                                                  · rcases e8 G with r0_10|b0_10
                                                                    · exact Or.inl (fast9 150663164285985 0 1 4 2 3 5 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) (r2_3 G) r3_5 r5_8 r8_11 (r11_10 G) (r10_0 G r0_10))
                                                                    · rcases e9 G with r0_11|b0_11
                                                                      · exact Or.inl (fast9 167155838702625 0 1 4 2 3 5 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) (r2_3 G) r3_5 r5_8 r8_10 (r10_11 G) (r11_0 G r0_11))
                                                                      · rcases e25 G with r2_9|b2_9
                                                                        · exact Or.inl (fast9 453236704545 0 1 4 3 2 9 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) (r3_2 G) r2_9 (r9_6 G r6_9) (r6_7 G) r7_8 (r8_0 G r0_8))
                                                                        · rcases e42 G with r5_6|b5_6
                                                                          · exact Or.inl (fast9 40926139425 0 1 4 2 3 5 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) (r2_3 G) r3_5 r5_6 (r6_7 G) r7_8 (r8_0 G r0_8))
                                                                          · exact Or.inr (fast10 113596138796065 0 1 3 2 9 11 10 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_9 b9_11 (b11_10 G) (b10_5 G b5_10) b5_6 (b6_7 G) (b7_0 G b0_7))
                                                                · exact Or.inr (fast10 146237030636065 0 1 4 5 10 6 7 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_10 (b10_6 G b6_10) (b6_7 G) b7_11 (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                                                            · rcases e3 G with r0_5|b0_5
                                                              · exact Or.inl (fast9 14304053025 0 1 8 6 7 4 2 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_6 G r6_8) (r6_7 G) (r7_4 G r4_7) (r4_2 G r2_4) (r2_3 G) r3_5 (r5_0 G r0_5))
                                                              · exact Or.inr (fast10 131943100920865 0 1 3 2 6 7 11 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_6 (b6_7 G) b7_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) (b5_0 G b0_5))
                                                      · exact Or.inr (fast10 76074615020065 0 1 9 11 10 5 4 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 b9_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_7 (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
                                                    · exact Or.inr (fast10 94848598177825 0 1 8 9 11 10 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_6 (b6_7 G) (b7_0 G b0_7))
                                                  · exact Or.inr (fast10 76075151890465 0 1 9 11 10 5 4 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 b9_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_7 (b7_0 G b0_7))
                                                · exact Or.inr (fast10 149096904024865 0 1 2 6 7 3 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_6 (b6_7 G) (b7_3 G b3_7) b3_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_0 G b0_8))
                                          · exact Or.inr (fast10 129745212946465 0 1 3 4 5 10 11 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_4 (b4_5 G) b5_10 (b10_11 G) (b11_2 G b2_11) b2_6 (b6_7 G) (b7_0 G b0_7))
                                      · rcases e4 G with r0_6|b0_6
                                        · rcases e12 G with r1_4|b1_4
                                          · rcases e28 G with r3_4|b3_4
                                            · exact Or.inl (fast9 444685565985 0 1 4 3 5 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) r3_5 r5_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_0 G r0_6))
                                            · exact Or.inr (fast10 10121636177185 0 1 9 8 2 3 4 5 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_4 (b4_5 G) b5_10 (b10_7 G b7_10) (b7_0 G b0_7))
                                          · exact Or.inr (fast10 93086440126480 1 4 5 10 11 7 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_5 G) b5_10 (b10_11 G) (b11_7 G b7_11) (b7_3 G b3_7) (b3_2 G) b2_8 (b8_9 G) (b9_1 G b1_9))
                                        · exact Or.inr (fast10 148659991766305 0 1 9 8 2 3 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                                · rcases e20 G with r2_4|b2_4
                                  · rcases e3 G with r0_5|b0_5
                                    · rcases e18 G with r1_10|b1_10
                                      · exact Or.inl (fast9 3659322001185 0 1 10 8 9 4 2 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_9 G) (r9_4 G r4_9) (r4_2 G r2_4) (r2_3 G) r3_5 (r5_0 G r0_5))
                                      · rcases e19 G with r1_11|b1_11
                                        · exact Or.inl (fast9 53356388443425 0 1 11 4 2 3 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_4 G r4_11) (r4_2 G r2_4) (r2_3 G) r3_8 (r8_9 G) (r9_5 G r5_9) (r5_0 G r0_5))
                                        · rcases e4 G with r0_6|b0_6
                                          · rcases e12 G with r1_4|b1_4
                                            · exact Or.inl (fast9 579978089505 0 1 4 2 3 5 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) (r2_3 G) r3_5 r5_8 (r8_9 G) (r9_6 G r6_9) (r6_0 G r0_6))
                                            · exact Or.inr (fast10 5126164207120 1 4 5 10 3 2 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_5 G) b5_10 (b10_3 G b3_10) (b3_2 G) b2_6 (b6_7 G) b7_8 (b8_9 G) (b9_1 G b1_9))
                                          · exact Or.inr (fast10 113474545944865 0 1 9 8 7 11 10 3 2 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_7 G b7_8) b7_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_6 (b6_0 G b0_6))
                                    · exact Or.inr (fast10 150857783994145 0 1 9 8 7 3 2 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_7 G b7_8) (b7_3 G b3_7) (b3_2 G) b2_11 (b11_10 G) (b10_5 G b5_10) (b5_0 G b0_5))
                                  · exact Or.inr (fast10 113474387118625 0 1 9 8 7 11 10 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_7 G b7_8) b7_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_2 G b2_4) (b2_0 G b0_2))
                            · exact Or.inr (fast10 6823248689185 0 1 9 8 5 10 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_5 G b5_8) b5_10 (b10_3 G b3_10) (b3_2 G) b2_6 (b6_7 G) (b7_0 G b0_7))
                        · exact Or.inr (fast10 6806069082145 0 1 9 4 5 10 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_4 G b4_9) (b4_5 G) b5_10 (b10_3 G b3_10) (b3_2 G) b2_6 (b6_7 G) (b7_0 G b0_7))
                    · rcases e25 G with r2_9|b2_9
                      · exact Or.inl (fast9 95206677684480 2 3 5 4 11 10 8 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_11 (r11_10 G) (r10_8 G r8_10) (r8_6 G r6_8) r6_9 (r9_2 G r2_9))
                      · exact Or.inr (fast10 132149174490145 0 1 9 2 3 7 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_2 G b2_9) (b2_3 G) b3_7 b7_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
                  · exact Or.inr (fast10 7922610706465 0 1 9 8 4 5 10 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_10 (b10_2 G b2_10) (b2_3 G) b3_7 (b7_0 G b0_7))
              · exact Or.inr (fast10 129968008878625 0 1 9 8 3 10 11 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_3 G b3_8) b3_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_2 G b2_6) (b2_0 G b0_2))
          · exact Or.inr (fast10 94784173668385 0 1 9 8 11 10 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_6 (b6_7 G) (b7_0 G b0_7))

theorem b910_429 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (r8_10 : G.red 8 10) (r5_9 : G.red 5 9) (b7_11 : G.blue 7 11) (b1_7 : G.blue 1 7) (b3_10 : G.blue 3 10) (r4_11 : G.red 4 11) (r6_8 : G.red 6 8) (r6_9 : G.red 6 9) (b0_7 : G.blue 0 7) (b3_5 : G.blue 3 5) (r1_9 : G.red 1 9) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e3 G with r0_5|b0_5
  · exact Or.inl (fast9 129970082414625 0 1 9 6 8 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) r6_8 r8_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) (r5_0 G r0_5))
  · rcases e24 G with r2_8|b2_8
    · rcases e1 G with r0_3|b0_3
      · exact Or.inl (fast9 236328425505 0 1 9 5 4 6 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_5 G r5_9) (r5_4 G) r4_6 r6_8 (r8_2 G r2_8) (r2_3 G) (r3_0 G r0_3))
      · rcases e58 G with r9_10|b9_10
        · rcases e31 G with r3_7|b3_7
          · exact Or.inl (fast9 9316663107840 2 3 7 6 4 5 9 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_9 r9_10 (r10_8 G r8_10) (r8_2 G r2_8))
          · rcases e23 G with r2_7|b2_7
            · exact Or.inl (fast9 132255520784640 2 7 6 9 5 4 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_7 (r7_6 G) r6_9 (r9_5 G r5_9) (r5_4 G) r4_11 (r11_10 G) (r10_8 G r8_10) (r8_2 G r2_8))
            · rcases e14 G with r1_6|b1_6
              · rcases e9 G with r0_11|b0_11
                · exact Or.inl (fast9 167568204890145 0 1 6 4 5 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) r5_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                · rcases e11 G with r1_3|b1_3
                  · exact Or.inl (fast9 130103300858640 1 3 2 8 9 10 11 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_8 (r8_9 G) r9_10 (r10_11 G) (r11_4 G r4_11) r4_6 (r6_1 G r1_6))
                  · rcases e42 G with r5_6|b5_6
                    · rcases e6 G with r0_8|b0_8
                      · exact Or.inl (fast9 113838163034145 0 1 6 5 4 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_5 G r5_6) (r5_4 G) r4_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_0 G r0_8))
                      · rcases e22 G with r2_6|b2_6
                        · rcases e35 G with r3_11|b3_11
                          · exact Or.inl (fast9 88613802239760 1 6 5 4 11 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 (r6_5 G r5_6) (r5_4 G) r4_11 (r11_3 G r3_11) (r3_2 G) r2_8 (r8_9 G) (r9_1 G r1_9))
                          · rcases e53 G with r7_9|b7_9
                            · exact Or.inl (fast9 132255772442880 2 6 7 9 5 4 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_6 (r6_7 G) r7_9 (r9_5 G r5_9) (r5_4 G) r4_11 (r11_10 G) (r10_8 G r8_10) (r8_2 G r2_8))
                            · rcases e38 G with r4_8|b4_8
                              · rcases e8 G with r0_10|b0_10
                                · exact Or.inl (fast9 151002515177505 0 1 6 5 9 8 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_5 G r5_6) r5_9 (r9_8 G) (r8_4 G r4_8) r4_11 (r11_10 G) (r10_0 G r0_10))
                                · rcases e28 G with r3_4|b3_4
                                  · exact Or.inl (fast9 113902566589200 1 6 2 3 4 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 (r6_2 G r2_6) (r2_3 G) r3_4 r4_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_1 G r1_9))
                                  · rcases e13 G with r1_5|b1_5
                                    · exact Or.inl (fast9 76308837238800 1 5 4 11 10 9 8 2 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_2 G r2_8) r2_6 (r6_1 G r1_6))
                                    · exact Or.inr (fast10 130405947953185 0 1 5 4 3 10 11 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) b3_10 (b10_11 G) (b11_7 G b7_11) b7_9 (b9_8 G) (b8_0 G b0_8))
                              · exact Or.inr (fast10 92875994509345 0 1 3 10 11 7 9 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_10 (b10_11 G) (b11_7 G b7_11) b7_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_0 G b0_5))
                        · rcases e20 G with r2_4|b2_4
                          · rcases e35 G with r3_11|b3_11
                            · exact Or.inl (fast9 113902566462480 1 6 4 2 3 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 (r6_4 G r4_6) (r4_2 G r2_4) (r2_3 G) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_1 G r1_9))
                            · rcases e53 G with r7_9|b7_9
                              · rcases e46 G with r5_10|b5_10
                                · exact Or.inl (fast9 57765000249600 2 4 11 10 5 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_4 r4_11 (r11_10 G) (r10_5 G r5_10) r5_6 (r6_7 G) r7_9 (r9_8 G) (r8_2 G r2_8))
                                · rcases e33 G with r3_9|b3_9
                                  · exact Or.inl (fast9 132186281222400 2 3 9 6 5 4 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_6 G r6_9) (r6_5 G r5_6) (r5_4 G) r4_11 (r11_10 G) (r10_8 G r8_10) (r8_2 G r2_8))
                                  · exact Or.inr (fast10 74330148996865 0 5 10 11 7 6 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 b5_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_9 (b9_8 G) (b8_0 G b0_8))
                              · rcases e40 G with r4_10|b4_10
                                · rcases e47 G with r5_11|b5_11
                                  · rcases e18 G with r1_10|b1_10
                                    · exact Or.inl (fast9 150856472593680 1 6 9 8 2 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 r6_9 (r9_8 G) (r8_2 G r2_8) r2_4 (r4_5 G) r5_11 (r11_10 G) (r10_1 G r1_10))
                                    · exact Or.inr (fast10 74330968970785 0 1 10 11 3 2 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_6 (b6_7 G) b7_9 (b9_8 G) (b8_0 G b0_8))
                                  · exact Or.inr (fast10 57838296651265 0 5 11 10 3 2 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 b5_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_6 (b6_7 G) b7_9 (b9_8 G) (b8_0 G b0_8))
                                · exact Or.inr (fast10 131943100920865 0 1 3 2 6 7 11 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_6 (b6_7 G) b7_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) (b5_0 G b0_5))
                          · exact Or.inr (fast10 92360715876385 0 1 3 10 11 7 6 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_2 G b2_6) b2_4 (b4_5 G) (b5_0 G b0_5))
                    · rcases e6 G with r0_8|b0_8
                      · exact Or.inl (fast9 132254983913505 0 1 6 9 5 4 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_9 (r9_5 G r5_9) (r5_4 G) r4_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                      · rcases e39 G with r4_9|b4_9
                        · rcases e33 G with r3_9|b3_9
                          · rcases e20 G with r2_4|b2_4
                            · rcases e53 G with r7_9|b7_9
                              · exact Or.inl (fast9 132187366498560 2 3 9 7 6 4 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_7 G r7_9) (r7_6 G) (r6_4 G r4_6) r4_11 (r11_10 G) (r10_8 G r8_10) (r8_2 G r2_8))
                              · rcases e47 G with r5_11|b5_11
                                · exact Or.inl (fast9 132186282205440 2 3 9 6 4 5 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_6 G r6_9) (r6_4 G r4_6) (r4_5 G) r5_11 (r11_10 G) (r10_8 G r8_10) (r8_2 G r2_8))
                                · exact Or.inr (fast10 93022672924705 0 1 3 10 11 5 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_10 (b10_11 G) (b11_5 G b5_11) b5_6 (b6_7 G) b7_9 (b9_8 G) (b8_0 G b0_8))
                            · exact Or.inr (fast10 92360713779745 0 1 3 10 11 7 6 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_5 G b5_6) (b5_4 G) (b4_2 G b2_4) (b2_0 G b0_2))
                          · rcases e38 G with r4_8|b4_8
                            · rcases e40 G with r4_10|b4_10
                              · rcases e2 G with r0_4|b0_4
                                · rcases e46 G with r5_10|b5_10
                                  · exact Or.inl (fast9 148794904215585 0 1 6 8 9 5 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_8 (r8_9 G) (r9_5 G r5_9) r5_10 (r10_11 G) (r11_4 G r4_11) (r4_0 G r0_4))
                                  · exact Or.inr (fast10 186033949918465 0 8 9 3 2 7 6 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_7 (b7_6 G) (b6_5 G b5_6) b5_10 (b10_11 G) (b11_0 G b0_11))
                                · exact Or.inr (fast10 113912535220225 0 4 5 6 7 11 10 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) b5_6 (b6_7 G) b7_11 (b11_10 G) (b10_3 G b3_10) b3_9 (b9_8 G) (b8_0 G b0_8))
                              · exact Or.inr (fast10 185818915812385 0 1 3 2 7 6 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_10 (b10_11 G) (b11_0 G b0_11))
                            · exact Or.inr (fast10 298910628385 0 1 3 9 8 4 5 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_6 (b6_7 G) (b7_2 G b2_7) (b2_0 G b0_2))
                        · exact Or.inr (fast10 662875681825 0 1 3 2 7 6 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_9 (b9_8 G) (b8_0 G b0_8))
              · rcases e20 G with r2_4|b2_4
                · rcases e35 G with r3_11|b3_11
                  · exact Or.inl (fast9 57677225468160 2 3 11 10 8 6 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_6 G r6_8) r6_9 (r9_5 G r5_9) (r5_4 G) (r4_2 G r2_4))
                  · rcases e6 G with r0_8|b0_8
                    · rcases e11 G with r1_3|b1_3
                      · exact Or.inl (fast9 519831893025 0 1 3 2 4 5 9 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_4 (r4_5 G) r5_9 (r9_6 G r6_9) r6_8 (r8_0 G r0_8))
                      · rcases e12 G with r1_4|b1_4
                        · rcases e54 G with r7_10|b7_10
                          · exact Or.inl (fast9 9180329213985 0 1 4 5 9 6 7 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_9 (r9_6 G r6_9) (r6_7 G) r7_10 (r10_8 G r8_10) (r8_0 G r0_8))
                          · rcases e33 G with r3_9|b3_9
                            · exact Or.inl (fast9 76317274109985 0 1 4 11 10 9 3 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_11 (r11_10 G) (r10_9 G r9_10) (r9_3 G r3_9) (r3_2 G) r2_8 (r8_0 G r0_8))
                            · rcases e47 G with r5_11|b5_11
                              · exact Or.inl (fast9 95077829640225 0 1 4 5 11 10 9 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_11 (r11_10 G) (r10_9 G r9_10) (r9_6 G r6_9) r6_8 (r8_0 G r0_8))
                              · rcases e38 G with r4_8|b4_8
                                · rcases e52 G with r7_8|b7_8
                                  · exact Or.inl (fast9 76319539003425 0 1 4 11 10 9 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_11 (r11_10 G) (r10_9 G r9_10) (r9_6 G r6_9) (r6_7 G) r7_8 (r8_0 G r0_8))
                                  · exact Or.inr (fast10 167560693706785 0 1 6 7 8 9 3 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_8 (b8_9 G) (b9_3 G b3_9) b3_10 (b10_11 G) (b11_5 G b5_11) (b5_0 G b0_5))
                                · exact Or.inr (fast10 150932137848865 0 1 3 9 8 4 5 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_11 (b11_10 G) (b10_7 G b7_10) (b7_0 G b0_7))
                        · exact Or.inr (fast10 92360715874945 0 2 3 10 11 7 6 1 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_1 G b1_6) b1_4 (b4_5 G) (b5_0 G b0_5))
                    · rcases e39 G with r4_9|b4_9
                      · rcases e53 G with r7_9|b7_9
                        · rcases e33 G with r3_9|b3_9
                          · exact Or.inl (fast9 132187366498560 2 3 9 7 6 4 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_7 G r7_9) (r7_6 G) (r6_4 G r4_6) r4_11 (r11_10 G) (r10_8 G r8_10) (r8_2 G r2_8))
                          · rcases e26 G with r2_10|b2_10
                            · exact Or.inl (fast9 150986411147520 2 8 6 7 9 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_8 (r8_6 G r6_8) (r6_7 G) r7_9 (r9_5 G r5_9) (r5_4 G) r4_11 (r11_10 G) (r10_2 G r2_10))
                            · exact Or.inr (fast10 130404921148705 0 1 6 7 2 10 11 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_2 G b2_7) b2_10 (b10_11 G) (b11_3 G b3_11) b3_9 (b9_8 G) (b8_0 G b0_8))
                        · rcases e40 G with r4_10|b4_10
                          · rcases e47 G with r5_11|b5_11
                            · rcases e30 G with r3_6|b3_6
                              · exact Or.inl (fast9 113838164025600 2 3 6 4 5 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_4 G r4_6) (r4_5 G) r5_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_2 G r2_8))
                              · rcases e38 G with r4_8|b4_8
                                · rcases e26 G with r2_10|b2_10
                                  · rcases e11 G with r1_3|b1_3
                                    · exact Or.inl (fast9 113902538203920 1 3 2 4 5 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_4 (r4_5 G) r5_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_1 G r1_9))
                                    · rcases e43 G with r5_7|b5_7
                                      · exact Or.inl (fast9 113839237628160 2 4 6 7 5 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_4 r4_6 (r6_7 G) (r7_5 G r5_7) r5_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_2 G r2_8))
                                      · rcases e2 G with r0_4|b0_4
                                        · exact Or.inl (fast9 129970081431585 0 1 9 6 8 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) r6_8 r8_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) (r4_0 G r0_4))
                                        · rcases e22 G with r2_6|b2_6
                                          · rcases e18 G with r1_10|b1_10
                                            · exact Or.inl (fast9 150783508481040 1 9 8 2 6 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_9 (r9_8 G) (r8_2 G r2_8) r2_6 (r6_4 G r4_6) (r4_5 G) r5_11 (r11_10 G) (r10_1 G r1_10))
                                            · exact Or.inr (fast10 75868577346145 0 2 3 11 10 1 6 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_11 (b11_10 G) (b10_1 G b1_10) b1_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) (b4_0 G b0_4))
                                          · exact Or.inr (fast10 129744580006945 0 1 6 2 3 10 11 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_2 G b2_6) (b2_3 G) b3_10 (b10_11 G) (b11_7 G b7_11) (b7_5 G b5_7) (b5_4 G) (b4_0 G b0_4))
                                  · exact Or.inr (fast10 130405994874145 0 1 6 3 2 10 11 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_3 G b3_6) (b3_2 G) b2_10 (b10_11 G) (b11_7 G b7_11) b7_9 (b9_8 G) (b8_0 G b0_8))
                                · exact Or.inr (fast10 517068113185 0 1 6 3 2 7 9 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_3 G b3_6) (b3_2 G) b2_7 b7_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_0 G b0_5))
                            · rcases e38 G with r4_8|b4_8
                              · rcases e37 G with r4_7|b4_7
                                · rcases e57 G with r8_11|b8_11
                                  · rcases e2 G with r0_4|b0_4
                                    · exact Or.inl (fast9 92593170481185 0 1 9 10 11 8 6 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 r9_10 (r10_11 G) (r11_8 G r8_11) (r8_6 G r6_8) (r6_7 G) (r7_4 G r4_7) (r4_0 G r0_4))
                                    · exact Or.inr (fast10 148435203941665 0 1 6 7 2 3 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_0 G b0_4))
                                  · exact Or.inr (fast10 123515801999905 0 1 6 7 9 8 11 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_9 (b9_8 G) b8_11 (b11_5 G b5_11) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
                                · exact Or.inr (fast10 131942526065185 0 1 6 7 4 5 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
                              · exact Or.inr (fast10 123189385061665 0 1 6 7 2 3 11 5 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_11 (b11_5 G b5_11) (b5_4 G) b4_8 (b8_0 G b0_8))
                          · exact Or.inr (fast10 131942530508065 0 1 6 7 2 3 11 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) (b5_0 G b0_5))
                      · exact Or.inr (fast10 662556927265 0 1 6 7 2 3 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_5 (b5_4 G) b4_9 (b9_8 G) (b8_0 G b0_8))
                · exact Or.inr (fast10 94559135168545 0 1 6 7 11 10 3 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_4 (b4_5 G) (b5_0 G b0_5))
        · rcases e22 G with r2_6|b2_6
          · rcases e38 G with r4_8|b4_8
            · rcases e35 G with r3_11|b3_11
              · exact Or.inl (fast9 57745994031360 2 3 11 10 8 4 5 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_4 G r4_8) (r4_5 G) r5_9 (r9_6 G r6_9) (r6_2 G r2_6))
              · rcases e42 G with r5_6|b5_6
                · rcases e11 G with r1_3|b1_3
                  · exact Or.inl (fast9 113902600135440 1 3 2 6 4 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_6 (r6_4 G r4_6) r4_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_1 G r1_9))
                  · rcases e52 G with r7_8|b7_8
                    · rcases e9 G with r0_11|b0_11
                      · exact Or.inl (fast9 167362095808545 0 1 9 5 4 6 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_5 G r5_9) (r5_4 G) r4_6 r6_8 r8_10 (r10_11 G) (r11_0 G r0_11))
                      · rcases e8 G with r0_10|b0_10
                        · exact Or.inl (fast9 10138107052065 0 1 9 5 4 6 7 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_5 G r5_9) (r5_4 G) r4_6 (r6_7 G) r7_8 r8_10 (r10_0 G r0_10))
                        · rcases e20 G with r2_4|b2_4
                          · rcases e4 G with r0_6|b0_6
                            · exact Or.inl (fast9 238526203425 0 1 9 5 4 2 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_5 G r5_9) (r5_4 G) (r4_2 G r2_4) r2_8 (r8_7 G r7_8) (r7_6 G) (r6_0 G r0_6))
                            · rcases e32 G with r3_8|b3_8
                              · exact Or.inl (fast9 92921776185600 2 3 8 10 11 4 5 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 r8_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) r5_9 (r9_6 G r6_9) (r6_2 G r2_6))
                              · rcases e10 G with r1_2|b1_2
                                · exact Or.inl (fast9 113902587544080 1 2 6 5 4 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 r2_6 (r6_5 G r5_6) (r5_4 G) r4_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_1 G r1_9))
                                · exact Or.inr (fast10 148870445155105 0 1 2 3 8 9 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 (b8_9 G) b9_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                          · rcases e32 G with r3_8|b3_8
                            · exact Or.inl (fast9 92921776185600 2 3 8 10 11 4 5 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 r8_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) r5_9 (r9_6 G r6_9) (r6_2 G r2_6))
                            · exact Or.inr (fast10 167635260232705 0 5 4 2 3 8 9 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_8 (b8_9 G) b9_10 (b10_11 G) (b11_7 G b7_11) (b7_0 G b0_7))
                    · rcases e37 G with r4_7|b4_7
                      · rcases e14 G with r1_6|b1_6
                        · rcases e9 G with r0_11|b0_11
                          · exact Or.inl (fast9 158763524293665 0 1 6 2 8 9 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) r2_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_11 (r11_0 G r0_11))
                          · rcases e8 G with r0_10|b0_10
                            · exact Or.inl (fast9 151002515177505 0 1 6 5 9 8 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_5 G r5_6) r5_9 (r9_8 G) (r8_4 G r4_8) r4_11 (r11_10 G) (r10_0 G r0_10))
                            · rcases e28 G with r3_4|b3_4
                              · exact Or.inl (fast9 113902566589200 1 6 2 3 4 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 (r6_2 G r2_6) (r2_3 G) r3_4 r4_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_1 G r1_9))
                              · exact Or.inr (fast10 130103965745185 0 1 7 8 9 10 11 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_8 (b8_9 G) b9_10 (b10_11 G) (b11_3 G b3_11) b3_4 (b4_5 G) (b5_0 G b0_5))
                        · exact Or.inr (fast10 148868985559585 0 1 6 7 8 9 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_8 (b8_9 G) b9_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                      · exact Or.inr (fast10 76310842519585 0 1 3 11 10 9 8 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_7 G b7_8) (b7_4 G b4_7) (b4_5 G) (b5_0 G b0_5))
                · rcases e6 G with r0_8|b0_8
                  · rcases e32 G with r3_8|b3_8
                    · exact Or.inl (fast9 244918355745 0 1 9 5 4 6 2 3 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_5 G r5_9) (r5_4 G) r4_6 (r6_2 G r2_6) (r2_3 G) r3_8 (r8_0 G r0_8))
                    · exact Or.inr (fast10 130105458307585 0 2 3 8 9 10 11 7 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_8 (b8_9 G) b9_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_5 G b5_6) (b5_0 G b0_5))
                  · exact Or.inr (fast10 132603697979425 0 1 7 6 5 3 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_5 G b5_6) (b5_3 G b3_5) b3_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_0 G b0_8))
            · exact Or.inr (fast10 76309499256865 0 1 7 11 10 9 8 4 5 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_3 G b3_5) (b3_0 G b0_3))
          · rcases e38 G with r4_8|b4_8
            · rcases e6 G with r0_8|b0_8
              · rcases e12 G with r1_4|b1_4
                · rcases e54 G with r7_10|b7_10
                  · exact Or.inl (fast9 9180329213985 0 1 4 5 9 6 7 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_9 (r9_6 G r6_9) (r6_7 G) r7_10 (r10_8 G r8_10) (r8_0 G r0_8))
                  · rcases e51 G with r6_11|b6_11
                    · exact Or.inl (fast9 132323752476705 0 1 4 5 9 6 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_9 (r9_6 G r6_9) r6_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                    · rcases e28 G with r3_4|b3_4
                      · rcases e23 G with r2_7|b2_7
                        · exact Or.inl (fast9 590138787105 0 1 4 3 2 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) (r3_2 G) r2_7 (r7_6 G) r6_9 (r9_8 G) (r8_0 G r0_8))
                        · rcases e16 G with r1_8|b1_8
                          · rcases e31 G with r3_7|b3_7
                            · exact Or.inl (fast9 246830948385 0 1 9 5 4 3 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_5 G r5_9) (r5_4 G) (r4_3 G r3_4) r3_7 (r7_6 G) r6_8 (r8_0 G r0_8))
                            · rcases e44 G with r5_8|b5_8
                              · rcases e52 G with r7_8|b7_8
                                · rcases e8 G with r0_10|b0_10
                                  · exact Or.inl (fast9 10275545874465 0 1 4 5 9 6 7 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_9 (r9_6 G r6_9) (r6_7 G) r7_8 r8_10 (r10_0 G r0_10))
                                  · rcases e39 G with r4_9|b4_9
                                    · rcases e9 G with r0_11|b0_11
                                      · exact Or.inl (fast9 167499534630945 0 1 4 5 9 6 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_9 (r9_6 G r6_9) r6_8 r8_10 (r10_11 G) (r11_0 G r0_11))
                                      · rcases e19 G with r1_11|b1_11
                                        · exact Or.inl (fast9 53229800128545 0 1 11 4 5 9 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_4 G r4_11) (r4_5 G) r5_9 (r9_6 G r6_9) (r6_7 G) r7_8 (r8_0 G r0_8))
                                        · rcases e37 G with r4_7|b4_7
                                          · exact Or.inl (fast9 246222845985 0 1 9 6 7 4 3 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) (r6_7 G) (r7_4 G r4_7) (r4_3 G r3_4) (r3_2 G) r2_8 (r8_0 G r0_8))
                                          · exact Or.inr (fast10 169325735733025 0 1 7 4 5 3 2 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_4 G b4_7) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_6 b6_11 (b11_10 G) (b10_0 G b0_10))
                                    · exact Or.inr (fast10 11614471873825 0 1 7 6 2 3 5 4 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_5 (b5_4 G) b4_9 b9_10 (b10_0 G b0_10))
                                · exact Or.inr (fast10 130104088897825 0 1 7 8 9 10 11 6 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_8 (b8_9 G) b9_10 (b10_11 G) (b11_6 G b6_11) (b6_2 G b2_6) (b2_3 G) (b3_0 G b0_3))
                              · exact Or.inr (fast10 8285874840865 0 1 7 6 2 3 10 9 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_10 (b10_9 G b9_10) (b9_8 G) (b8_5 G b5_8) (b5_0 G b0_5))
                          · exact Or.inr (fast10 5787059525665 0 1 8 9 10 7 6 2 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_10 (b10_7 G b7_10) (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_5 (b5_0 G b0_5))
                      · exact Or.inr (fast10 92359893813025 0 1 7 10 11 6 2 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_10 (b10_11 G) (b11_6 G b6_11) (b6_2 G b2_6) (b2_3 G) b3_4 (b4_5 G) (b5_0 G b0_5))
                · exact Or.inr (fast10 129744674970145 0 1 4 5 3 10 11 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) b3_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_2 G b2_6) (b2_0 G b0_2))
              · exact Or.inr (fast10 132604516905985 0 5 3 2 6 7 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_3 G b3_5) (b3_2 G) b2_6 (b6_7 G) b7_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_0 G b0_8))
            · exact Or.inr (fast10 76309499256865 0 1 7 11 10 9 8 4 5 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_3 G b3_5) (b3_0 G b0_3))
    · rcases e14 G with r1_6|b1_6
      · rcases e7 G with r0_9|b0_9
        · exact Or.inl (fast9 111686388744225 0 1 6 8 10 11 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_8 r8_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) r5_9 (r9_0 G r0_9))
        · rcases e37 G with r4_7|b4_7
          · rcases e46 G with r5_10|b5_10
            · rcases e9 G with r0_11|b0_11
              · exact Or.inl (fast9 167568204890145 0 1 6 4 5 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) r5_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
              · rcases e51 G with r6_11|b6_11
                · rcases e8 G with r0_10|b0_10
                  · exact Or.inl (fast9 10412131418145 0 1 6 7 4 5 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_4 G r4_7) (r4_5 G) r5_9 (r9_8 G) r8_10 (r10_0 G r0_10))
                  · rcases e2 G with r0_4|b0_4
                    · exact Or.inl (fast9 148794904215585 0 1 6 8 9 5 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_8 (r8_9 G) (r9_5 G r5_9) r5_10 (r10_11 G) (r11_4 G r4_11) (r4_0 G r0_4))
                    · rcases e22 G with r2_6|b2_6
                      · rcases e58 G with r9_10|b9_10
                        · rcases e6 G with r0_8|b0_8
                          · exact Or.inl (fast9 95146468442145 0 1 6 4 11 10 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) r4_11 (r11_10 G) (r10_5 G r5_10) r5_9 (r9_8 G) (r8_0 G r0_8))
                          · rcases e1 G with r0_3|b0_3
                            · exact Or.inl (fast9 207891044385 0 1 9 5 4 7 6 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_5 G r5_9) (r5_4 G) r4_7 (r7_6 G) (r6_2 G r2_6) (r2_3 G) (r3_0 G r0_3))
                            · rcases e32 G with r3_8|b3_8
                              · exact Or.inl (fast9 130030291656960 2 3 8 9 5 10 11 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_9 G) (r9_5 G r5_9) r5_10 (r10_11 G) (r11_4 G r4_11) r4_6 (r6_2 G r2_6))
                              · rcases e28 G with r3_4|b3_4
                                · exact Or.inl (fast9 8349456614160 1 6 2 3 4 5 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 (r6_2 G r2_6) (r2_3 G) r3_4 (r4_5 G) r5_10 (r10_8 G r8_10) (r8_9 G) (r9_1 G r1_9))
                                · rcases e42 G with r5_6|b5_6
                                  · rcases e44 G with r5_8|b5_8
                                    · exact Or.inl (fast9 95211681480720 1 6 7 4 11 10 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 (r6_7 G) (r7_4 G r4_7) r4_11 (r11_10 G) (r10_5 G r5_10) r5_8 (r8_9 G) (r9_1 G r1_9))
                                    · exact Or.inr (fast10 75901477480225 0 1 7 11 10 3 2 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_8 (b8_5 G b5_8) (b5_4 G) (b4_0 G b0_4))
                                  · exact Or.inr (fast10 726727555105 0 1 7 6 5 4 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_8 (b8_9 G) (b9_0 G b0_9))
                        · exact Or.inr (fast10 76309499779105 0 1 7 11 10 9 8 2 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_5 (b5_0 G b0_5))
                      · rcases e19 G with r1_11|b1_11
                        · exact Or.inl (fast9 167568993419280 1 6 7 4 5 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 (r6_7 G) (r7_4 G r4_7) (r4_5 G) r5_9 (r9_8 G) r8_10 (r10_11 G) (r11_1 G r1_11))
                        · exact Or.inr (fast10 169326773683585 0 4 5 3 2 6 7 1 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_6 (b6_7 G) (b7_1 G b1_7) b1_11 (b11_10 G) (b10_0 G b0_10))
                · exact Or.inr (fast10 95284721907745 0 1 7 6 11 10 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_8 (b8_9 G) (b9_0 G b0_9))
            · exact Or.inr (fast10 76592963418145 0 1 7 11 10 5 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_11 (b11_10 G) (b10_5 G b5_10) (b5_3 G b3_5) (b3_2 G) b2_8 (b8_9 G) (b9_0 G b0_9))
          · exact Or.inr (fast10 95284925528065 0 5 4 7 11 10 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) b4_7 b7_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_8 (b8_9 G) (b9_0 G b0_9))
      · rcases e20 G with r2_4|b2_4
        · rcases e33 G with r3_9|b3_9
          · rcases e44 G with r5_8|b5_8
            · rcases e59 G with r9_11|b9_11
              · rcases e31 G with r3_7|b3_7
                · exact Or.inl (fast9 148804309950720 2 3 7 6 9 8 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) r6_9 (r9_8 G) r8_10 (r10_11 G) (r11_4 G r4_11) (r4_2 G r2_4))
                · rcases e54 G with r7_10|b7_10
                  · exact Or.inl (fast9 6834711240960 2 3 9 6 7 10 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_6 G r6_9) (r6_7 G) r7_10 (r10_8 G r8_10) (r8_5 G r5_8) (r5_4 G) (r4_2 G r2_4))
                  · rcases e7 G with r0_9|b0_9
                    · rcases e23 G with r2_7|b2_7
                      · exact Or.inl (fast9 111276563308800 2 3 9 8 10 11 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_8 G) r8_10 (r10_11 G) (r11_4 G r4_11) r4_6 (r6_7 G) (r7_2 G r2_7))
                      · rcases e19 G with r1_11|b1_11
                        · exact Or.inl (fast9 57814695739425 0 1 11 10 8 5 4 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_8 G r8_10) (r8_5 G r5_8) (r5_4 G) r4_6 r6_9 (r9_0 G r0_9))
                        · rcases e53 G with r7_9|b7_9
                          · exact Or.inl (fast9 148667156209920 2 3 9 7 6 8 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_7 G r7_9) (r7_6 G) r6_8 r8_10 (r10_11 G) (r11_4 G r4_11) (r4_2 G r2_4))
                          · exact Or.inr (fast10 57618338977825 0 1 11 10 7 9 8 2 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_7 G b7_10) b7_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_5 (b5_0 G b0_5))
                    · exact Or.inr (fast10 95284973565985 0 1 6 7 11 10 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_8 (b8_9 G) (b9_0 G b0_9))
              · exact Or.inr (fast10 88404446451745 0 1 6 7 11 9 8 2 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_9 G b9_11) (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_5 (b5_0 G b0_5))
            · exact Or.inr (fast10 94597789284385 0 1 6 7 11 10 3 2 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_8 (b8_5 G b5_8) (b5_0 G b0_5))
          · exact Or.inr (fast10 95147534613025 0 1 6 7 11 10 3 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_10 G) (b10_3 G b3_10) b3_9 (b9_8 G) (b8_2 G b2_8) (b2_0 G b0_2))
        · exact Or.inr (fast10 94559135168545 0 1 6 7 11 10 3 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_4 (b4_5 G) (b5_0 G b0_5))

theorem b910_430 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (r8_10 : G.red 8 10) (r5_9 : G.red 5 9) (b7_11 : G.blue 7 11) (b1_7 : G.blue 1 7) (b3_10 : G.blue 3 10) (r4_11 : G.red 4 11) (r6_8 : G.red 6 8) (r6_9 : G.red 6 9) (b0_7 : G.blue 0 7) (b3_5 : G.blue 3 5) (b1_9 : G.blue 1 9) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e22 G with r2_6|b2_6
  · rcases e38 G with r4_8|b4_8
    · rcases e35 G with r3_11|b3_11
      · exact Or.inl (fast9 57745994031360 2 3 11 10 8 4 5 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_4 G r4_8) (r4_5 G) r5_9 (r9_6 G r6_9) (r6_2 G r2_6))
      · rcases e24 G with r2_8|b2_8
        · rcases e42 G with r5_6|b5_6
          · rcases e11 G with r1_3|b1_3
            · rcases e9 G with r0_11|b0_11
              · exact Or.inl (fast9 167155916485665 0 1 3 2 6 4 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_6 (r6_4 G r4_6) r4_8 r8_10 (r10_11 G) (r11_0 G r0_11))
              · rcases e8 G with r0_10|b0_10
                · exact Or.inl (fast9 9930055037985 0 1 3 2 6 5 4 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_6 (r6_5 G r5_6) (r5_4 G) r4_8 r8_10 (r10_0 G r0_10))
                · rcases e18 G with r1_10|b1_10
                  · exact Or.inl (fast9 10411074462480 1 3 2 6 4 5 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_6 (r6_4 G r4_6) (r4_5 G) r5_9 (r9_8 G) r8_10 (r10_1 G r1_10))
                  · rcases e2 G with r0_4|b0_4
                    · exact Or.inl (fast9 515486856225 0 1 3 2 6 5 9 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_6 (r6_5 G r5_6) r5_9 (r9_8 G) (r8_4 G r4_8) (r4_0 G r0_4))
                    · rcases e52 G with r7_8|b7_8
                      · rcases e19 G with r1_11|b1_11
                        · exact Or.inl (fast9 167155904946960 1 3 2 6 5 4 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_6 (r6_5 G r5_6) (r5_4 G) r4_8 r8_10 (r10_11 G) (r11_1 G r1_11))
                        · rcases e3 G with r0_5|b0_5
                          · exact Or.inl (fast9 579914314785 0 1 3 2 6 4 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_6 (r6_4 G r4_6) r4_8 (r8_9 G) (r9_5 G r5_9) (r5_0 G r0_5))
                          · rcases e14 G with r1_6|b1_6
                            · exact Or.inl (fast9 111068014125840 1 3 2 8 10 11 4 5 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_8 r8_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) r5_6 (r6_1 G r1_6))
                            · rcases e23 G with r2_7|b2_7
                              · exact Or.inl (fast9 132255520784640 2 7 6 9 5 4 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_7 (r7_6 G) r6_9 (r9_5 G r5_9) (r5_4 G) r4_11 (r11_10 G) (r10_8 G r8_10) (r8_2 G r2_8))
                              · exact Or.inr (fast10 185819196441985 0 4 5 3 2 7 6 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_7 (b7_6 G) (b6_1 G b1_6) b1_10 (b10_11 G) (b11_0 G b0_11))
                      · exact Or.inr (fast10 113474388262945 0 1 9 8 7 11 10 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_7 G b7_8) b7_11 (b11_10 G) (b10_3 G b3_10) b3_5 (b5_4 G) (b4_0 G b0_4))
            · rcases e1 G with r0_3|b0_3
              · rcases e19 G with r1_11|b1_11
                · exact Or.inl (fast9 52806729111585 0 1 11 4 5 6 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_4 G r4_11) (r4_5 G) r5_6 r6_8 (r8_2 G r2_8) (r2_3 G) (r3_0 G r0_3))
                · rcases e18 G with r1_10|b1_10
                  · exact Or.inl (fast9 3315838851105 0 1 10 8 4 5 6 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_4 G r4_8) (r4_5 G) r5_6 (r6_2 G r2_6) (r2_3 G) (r3_0 G r0_3))
                  · rcases e12 G with r1_4|b1_4
                    · exact Or.inl (fast9 442469947425 0 1 4 5 6 9 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_6 r6_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) (r3_0 G r0_3))
                    · rcases e50 G with r6_10|b6_10
                      · rcases e13 G with r1_5|b1_5
                        · exact Or.inl (fast9 442468964385 0 1 5 4 6 9 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 r6_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) (r3_0 G r0_3))
                        · rcases e4 G with r0_6|b0_6
                          · exact Or.inl (fast9 111068014125825 0 3 2 8 10 11 4 5 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_8 r8_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) r5_6 (r6_0 G r0_6))
                          · exact Or.inr (fast10 148436657975905 0 2 3 5 4 1 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 (b5_4 G) (b4_1 G b1_4) b1_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                      · exact Or.inr (fast10 131944235217505 0 2 3 5 4 1 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 (b5_4 G) (b4_1 G b1_4) b1_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_0 G b0_7))
              · rcases e33 G with r3_9|b3_9
                · exact Or.inl (fast9 113490371354880 2 3 9 5 4 11 10 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_5 G r5_9) (r5_4 G) r4_11 (r11_10 G) (r10_8 G r8_10) (r8_6 G r6_8) (r6_2 G r2_6))
                · rcases e37 G with r4_7|b4_7
                  · rcases e31 G with r3_7|b3_7
                    · exact Or.inl (fast9 95138777145600 2 3 7 4 11 10 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_4 G r4_7) r4_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_6 G r6_9) (r6_2 G r2_6))
                    · rcases e46 G with r5_10|b5_10
                      · exact Or.inl (fast9 95147256971520 2 6 7 4 11 10 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_6 (r6_7 G) (r7_4 G r4_7) r4_11 (r11_10 G) (r10_5 G r5_10) r5_9 (r9_8 G) (r8_2 G r2_8))
                      · rcases e4 G with r0_6|b0_6
                        · rcases e10 G with r1_2|b1_2
                          · exact Or.inl (fast9 363082482465 0 1 2 8 9 5 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_7 (r7_6 G) (r6_0 G r0_6))
                          · rcases e12 G with r1_4|b1_4
                            · exact Or.inl (fast9 76373268037665 0 1 4 11 10 8 9 5 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_5 G r5_9) r5_6 (r6_0 G r0_6))
                            · rcases e53 G with r7_9|b7_9
                              · exact Or.inl (fast9 132255772442880 2 6 7 9 5 4 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_6 (r6_7 G) r7_9 (r9_5 G r5_9) (r5_4 G) r4_11 (r11_10 G) (r10_8 G r8_10) (r8_2 G r2_8))
                              · exact Or.inr (fast10 111602313697825 0 1 4 5 10 11 7 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_10 (b10_11 G) (b11_7 G b7_11) b7_9 (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                        · rcases e28 G with r3_4|b3_4
                          · exact Or.inl (fast9 76373268046080 2 3 4 11 10 8 9 5 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 r4_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_5 G r5_9) r5_6 (r6_2 G r2_6))
                          · exact Or.inr (fast10 148642818506785 0 1 9 3 4 5 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_3 G b3_9) b3_4 (b4_5 G) b5_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                  · rcases e58 G with r9_10|b9_10
                    · rcases e57 G with r8_11|b8_11
                      · rcases e31 G with r3_7|b3_7
                        · exact Or.inl (fast9 9316663107840 2 3 7 6 4 5 9 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_9 r9_10 (r10_8 G r8_10) (r8_2 G r2_8))
                        · rcases e44 G with r5_8|b5_8
                          · rcases e28 G with r3_4|b3_4
                            · exact Or.inl (fast9 148885129601280 2 3 4 5 6 9 10 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 (r4_5 G) r5_6 r6_9 r9_10 (r10_11 G) (r11_8 G r8_11) (r8_2 G r2_8))
                            · rcases e32 G with r3_8|b3_8
                              · exact Or.inl (fast9 113812493902080 2 3 8 5 4 11 10 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_5 G r5_8) (r5_4 G) r4_11 (r11_10 G) (r10_9 G r9_10) (r9_6 G r6_9) (r6_2 G r2_6))
                              · rcases e14 G with r1_6|b1_6
                                · rcases e8 G with r0_10|b0_10
                                  · exact Or.inl (fast9 150654624924705 0 1 6 2 8 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) r2_8 (r8_5 G r5_8) (r5_4 G) r4_11 (r11_10 G) (r10_0 G r0_10))
                                  · exact Or.inr (fast10 169550283231265 0 1 9 8 3 5 4 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_3 G b3_8) b3_5 (b5_4 G) b4_7 b7_11 (b11_10 G) (b10_0 G b0_10))
                                · rcases e8 G with r0_10|b0_10
                                  · rcases e10 G with r1_2|b1_2
                                    · exact Or.inl (fast9 10475498963745 0 1 2 6 4 5 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_6 (r6_4 G r4_6) (r4_5 G) r5_8 (r8_9 G) r9_10 (r10_0 G r0_10))
                                    · rcases e13 G with r1_5|b1_5
                                      · exact Or.inl (fast9 10475512530465 0 1 5 4 6 2 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_2 G r2_6) r2_8 (r8_9 G) r9_10 (r10_0 G r0_10))
                                      · rcases e4 G with r0_6|b0_6
                                        · exact Or.inl (fast9 150993910563585 0 6 2 8 9 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_2 G r2_6) r2_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_11 (r11_10 G) (r10_0 G r0_10))
                                        · exact Or.inr (fast10 363368821345 0 2 3 8 9 1 5 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_8 (b8_9 G) (b9_1 G b1_9) b1_5 (b5_4 G) b4_7 (b7_6 G) (b6_0 G b0_6))
                                  · exact Or.inr (fast10 169550283231265 0 1 9 8 3 5 4 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_3 G b3_8) b3_5 (b5_4 G) b4_7 b7_11 (b11_10 G) (b10_0 G b0_10))
                          · exact Or.inr (fast10 140962711378465 0 1 9 8 5 4 7 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_7 b7_11 (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                      · exact Or.inr (fast10 88185888021025 0 1 9 8 11 7 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_11 (b11_7 G b7_11) (b7_4 G b4_7) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
                    · exact Or.inr (fast10 92566754662945 0 1 9 10 11 7 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 b9_10 (b10_11 G) (b11_7 G b7_11) (b7_4 G b4_7) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
          · rcases e58 G with r9_10|b9_10
            · rcases e57 G with r8_11|b8_11
              · rcases e31 G with r3_7|b3_7
                · exact Or.inl (fast9 9316663107840 2 3 7 6 4 5 9 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_9 r9_10 (r10_8 G r8_10) (r8_2 G r2_8))
                · rcases e12 G with r1_4|b1_4
                  · rcases e1 G with r0_3|b0_3
                    · exact Or.inl (fast9 373767247905 0 1 4 5 9 6 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_9 (r9_6 G r6_9) r6_8 (r8_2 G r2_8) (r2_3 G) (r3_0 G r0_3))
                    · rcases e11 G with r1_3|b1_3
                      · exact Or.inl (fast9 148867929154320 1 3 2 6 8 9 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_6 r6_8 (r8_9 G) r9_10 (r10_11 G) (r11_4 G r4_11) (r4_1 G r1_4))
                      · rcases e20 G with r2_4|b2_4
                        · rcases e9 G with r0_11|b0_11
                          · exact Or.inl (fast9 167632657646625 0 1 4 2 6 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) r2_6 r6_8 (r8_9 G) r9_10 (r10_11 G) (r11_0 G r0_11))
                          · rcases e52 G with r7_8|b7_8
                            · exact Or.inl (fast9 111357918839040 2 4 5 9 10 11 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_4 (r4_5 G) r5_9 r9_10 (r10_11 G) (r11_8 G r8_11) (r8_7 G r7_8) (r7_6 G) (r6_2 G r2_6))
                            · exact Or.inr (fast10 186042253606945 0 1 9 8 7 6 5 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_5 G b5_6) (b5_3 G b3_5) b3_10 (b10_11 G) (b11_0 G b0_11))
                        · exact Or.inr (fast10 92360713779745 0 1 3 10 11 7 6 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_5 G b5_6) (b5_4 G) (b4_2 G b2_4) (b2_0 G b0_2))
                  · exact Or.inr (fast10 131943094262305 0 1 4 5 6 7 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 (b6_7 G) b7_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
              · exact Or.inr (fast10 88186005002785 0 1 9 8 11 7 6 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_11 (b11_7 G b7_11) (b7_6 G) (b6_5 G b5_6) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
            · exact Or.inr (fast10 92566871644705 0 1 9 10 11 7 6 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 b9_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_5 G b5_6) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
        · rcases e4 G with r0_6|b0_6
          · rcases e46 G with r5_10|b5_10
            · rcases e19 G with r1_11|b1_11
              · exact Or.inl (fast9 59953604984865 0 1 11 4 5 10 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_4 G r4_11) (r4_5 G) r5_10 (r10_8 G r8_10) (r8_9 G) (r9_6 G r6_9) (r6_0 G r0_6))
              · rcases e37 G with r4_7|b4_7
                · rcases e33 G with r3_9|b3_9
                  · exact Or.inl (fast9 113490371354880 2 3 9 5 4 11 10 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_5 G r5_9) (r5_4 G) r4_11 (r11_10 G) (r10_8 G r8_10) (r8_6 G r6_8) (r6_2 G r2_6))
                  · rcases e12 G with r1_4|b1_4
                    · exact Or.inl (fast9 76381855875105 0 1 4 11 10 5 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_11 (r11_10 G) (r10_5 G r5_10) r5_9 (r9_8 G) (r8_6 G r6_8) (r6_0 G r0_6))
                    · rcases e59 G with r9_11|b9_11
                      · rcases e18 G with r1_10|b1_10
                        · exact Or.inl (fast9 109367202742305 0 1 10 5 4 11 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_5 G r5_10) (r5_4 G) r4_11 (r11_9 G r9_11) (r9_8 G) (r8_6 G r6_8) (r6_0 G r0_6))
                        · rcases e30 G with r3_6|b3_6
                          · rcases e27 G with r2_11|b2_11
                            · exact Or.inl (fast9 167568204898560 2 3 6 4 5 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_4 G r4_6) (r4_5 G) r5_9 (r9_8 G) r8_10 (r10_11 G) (r11_2 G r2_11))
                            · rcases e2 G with r0_4|b0_4
                              · rcases e26 G with r2_10|b2_10
                                · exact Or.inl (fast9 6893576816385 0 4 5 9 8 10 2 3 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) r5_9 (r9_8 G) r8_10 (r10_2 G r2_10) (r2_3 G) r3_6 (r6_0 G r0_6))
                                · rcases e52 G with r7_8|b7_8
                                  · exact Or.inl (fast9 94865244422145 0 4 5 9 11 10 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) r5_9 r9_11 (r11_10 G) (r10_8 G r8_10) (r8_7 G r7_8) (r7_6 G) (r6_0 G r0_6))
                                  · exact Or.inr (fast10 130470372328720 1 4 5 3 2 10 11 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_10 (b10_11 G) (b11_7 G b7_11) b7_8 (b8_9 G) (b9_1 G b1_9))
                              · exact Or.inr (fast10 113473046086945 0 1 9 8 2 11 10 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_2 G b2_8) b2_11 (b11_10 G) (b10_3 G b3_10) b3_5 (b5_4 G) (b4_0 G b0_4))
                          · exact Or.inr (fast10 74257132452385 0 1 10 11 7 6 3 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_3 G b3_6) b3_9 (b9_8 G) (b8_2 G b2_8) (b2_0 G b0_2))
                      · exact Or.inr (fast10 158912183752225 0 1 4 5 3 2 8 9 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_8 (b8_9 G) b9_11 (b11_7 G b7_11) (b7_0 G b0_7))
                · rcases e13 G with r1_5|b1_5
                  · exact Or.inl (fast9 95137974976545 0 1 5 4 11 10 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_6 G r6_9) (r6_0 G r0_6))
                  · exact Or.inr (fast10 95284925528080 1 5 4 7 11 10 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_7 b7_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_8 (b8_9 G) (b9_1 G b1_9))
            · exact Or.inr (fast10 167351797441825 0 1 9 8 2 3 5 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_5 b5_10 (b10_11 G) (b11_7 G b7_11) (b7_0 G b0_7))
          · exact Or.inr (fast10 148659991766305 0 1 9 8 2 3 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
    · exact Or.inr (fast10 167351796723745 0 1 9 8 4 5 3 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_3 G b3_5) b3_10 (b10_11 G) (b11_7 G b7_11) (b7_0 G b0_7))
  · rcases e38 G with r4_8|b4_8
    · rcases e32 G with r3_8|b3_8
      · rcases e12 G with r1_4|b1_4
        · rcases e9 G with r0_11|b0_11
          · exact Or.inl (fast9 167499534630945 0 1 4 5 9 6 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_9 (r9_6 G r6_9) r6_8 r8_10 (r10_11 G) (r11_0 G r0_11))
          · rcases e20 G with r2_4|b2_4
            · rcases e52 G with r7_8|b7_8
              · rcases e57 G with r8_11|b8_11
                · rcases e8 G with r0_10|b0_10
                  · exact Or.inl (fast9 10275545874465 0 1 4 5 9 6 7 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_9 (r9_6 G r6_9) (r6_7 G) r7_8 r8_10 (r10_0 G r0_10))
                  · rcases e40 G with r4_10|b4_10
                    · rcases e31 G with r3_7|b3_7
                      · exact Or.inl (fast9 148804309950720 2 3 7 6 9 8 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) r6_9 (r9_8 G) r8_10 (r10_11 G) (r11_4 G r4_11) (r4_2 G r2_4))
                      · rcases e4 G with r0_6|b0_6
                        · rcases e10 G with r1_2|b1_2
                          · exact Or.inl (fast9 571389395745 0 1 2 3 8 4 5 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_8 (r8_4 G r4_8) (r4_5 G) r5_9 (r9_6 G r6_9) (r6_0 G r0_6))
                          · rcases e19 G with r1_11|b1_11
                            · exact Or.inl (fast9 52808921670945 0 1 11 4 2 3 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_4 G r4_11) (r4_2 G r2_4) (r2_3 G) r3_8 (r8_7 G r7_8) (r7_6 G) (r6_0 G r0_6))
                            · rcases e18 G with r1_10|b1_10
                              · exact Or.inl (fast9 3330898421025 0 1 10 4 2 3 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_4 G r4_10) (r4_2 G r2_4) (r2_3 G) r3_8 (r8_7 G r7_8) (r7_6 G) (r6_0 G r0_6))
                              · rcases e35 G with r3_11|b3_11
                                · exact Or.inl (fast9 105585479734305 0 1 4 2 3 11 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) (r2_3 G) r3_11 (r11_8 G r8_11) (r8_7 G r7_8) (r7_6 G) (r6_0 G r0_6))
                                · rcases e42 G with r5_6|b5_6
                                  · exact Or.inl (fast9 506965742625 0 1 4 2 3 8 9 5 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) (r2_3 G) r3_8 (r8_9 G) (r9_5 G r5_9) r5_6 (r6_0 G r0_6))
                                  · rcases e58 G with r9_10|b9_10
                                    · exact Or.inl (fast9 6973034790945 0 1 4 5 9 10 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_9 r9_10 (r10_8 G r8_10) (r8_7 G r7_8) (r7_6 G) (r6_0 G r0_6))
                                    · exact Or.inr (fast10 92566871644705 0 1 9 10 11 7 6 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 b9_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_5 G b5_6) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
                        · rcases e23 G with r2_7|b2_7
                          · exact Or.inl (fast9 4894524514560 2 3 8 10 4 5 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 r8_10 (r10_4 G r4_10) (r4_5 G) r5_9 (r9_6 G r6_9) (r6_7 G) (r7_2 G r2_7))
                          · rcases e58 G with r9_10|b9_10
                            · exact Or.inl (fast9 148860429738240 2 3 8 7 6 9 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_7 G r7_8) (r7_6 G) r6_9 r9_10 (r10_11 G) (r11_4 G r4_11) (r4_2 G r2_4))
                            · rcases e47 G with r5_11|b5_11
                              · rcases e44 G with r5_8|b5_8
                                · rcases e3 G with r0_5|b0_5
                                  · exact Or.inl (fast9 148459849208865 0 1 4 2 3 8 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) (r2_3 G) r3_8 r8_10 (r10_11 G) (r11_5 G r5_11) (r5_0 G r0_5))
                                  · exact Or.inr (fast10 92566873741345 0 1 9 10 11 7 6 2 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 b9_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_5 (b5_0 G b0_5))
                                · exact Or.inr (fast10 186398097298465 0 1 7 2 3 5 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_2 G b2_7) (b2_3 G) b3_5 b5_8 (b8_9 G) b9_10 (b10_11 G) (b11_0 G b0_11))
                              · exact Or.inr (fast10 92567976835105 0 1 9 10 11 5 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 b9_10 (b10_11 G) (b11_5 G b5_11) (b5_3 G b3_5) (b3_2 G) b2_6 (b6_7 G) (b7_0 G b0_7))
                    · exact Or.inr (fast10 185818345399585 0 1 7 6 2 3 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_5 (b5_4 G) b4_10 (b10_11 G) (b11_0 G b0_11))
                · exact Or.inr (fast10 94784173668385 0 1 9 8 11 10 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_6 (b6_7 G) (b7_0 G b0_7))
              · exact Or.inr (fast10 186042246268705 0 1 9 8 7 6 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_10 (b10_11 G) (b11_0 G b0_11))
            · exact Or.inr (fast10 185818345276705 0 1 7 6 2 4 5 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_2 G b2_6) b2_4 (b4_5 G) (b5_3 G b3_5) b3_10 (b10_11 G) (b11_0 G b0_11))
        · exact Or.inr (fast10 129744674970145 0 1 4 5 3 10 11 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) b3_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_2 G b2_6) (b2_0 G b0_2))
      · exact Or.inr (fast10 129968008878625 0 1 9 8 3 10 11 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_3 G b3_8) b3_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_2 G b2_6) (b2_0 G b0_2))
    · exact Or.inr (fast10 226180298785 0 1 9 8 4 5 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_6 (b6_7 G) (b7_0 G b0_7))

theorem b910_431 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (r8_10 : G.red 8 10) (r5_9 : G.red 5 9) (b7_11 : G.blue 7 11) (b1_7 : G.blue 1 7) (b3_10 : G.blue 3 10) (r4_11 : G.red 4 11) (r6_8 : G.red 6 8) (b6_9 : G.blue 6 9) (r1_8 : G.red 1 8) (r0_5 : G.red 0 5) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e57 G with r8_11|b8_11
  · rcases e54 G with r7_10|b7_10
    · exact Or.inl (fast9 129756676227105 0 1 8 6 7 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_6 G r6_8) (r6_7 G) r7_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) (r5_0 G r0_5))
    · rcases e5 G with r0_7|b0_7
      · exact Or.inl (fast9 111276565397505 0 5 9 8 10 11 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 r5_9 (r9_8 G) r8_10 (r10_11 G) (r11_4 G r4_11) r4_6 (r6_7 G) (r7_0 G r0_7))
      · rcases e11 G with r1_3|b1_3
        · rcases e26 G with r2_10|b2_10
          · exact Or.inl (fast9 5523455357985 0 1 3 2 10 8 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_10 (r10_8 G r8_10) (r8_6 G r6_8) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
          · rcases e23 G with r2_7|b2_7
            · exact Or.inl (fast9 581272876065 0 1 3 2 7 6 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_7 (r7_6 G) r6_8 (r8_9 G) (r9_5 G r5_9) (r5_0 G r0_5))
            · rcases e27 G with r2_11|b2_11
              · exact Or.inl (fast9 87986827441185 0 1 3 2 11 8 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_11 (r11_8 G r8_11) (r8_6 G r6_8) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
              · rcases e32 G with r3_8|b3_8
                · rcases e25 G with r2_9|b2_9
                  · exact Or.inl (fast9 369494602785 0 1 3 2 9 8 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_9 (r9_8 G) (r8_6 G r6_8) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                  · rcases e2 G with r0_4|b0_4
                    · rcases e22 G with r2_6|b2_6
                      · exact Or.inl (fast9 506899018785 0 1 3 2 6 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_6 r6_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
                      · rcases e46 G with r5_10|b5_10
                        · exact Or.inl (fast9 148794853896225 0 1 3 8 9 5 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_8 (r8_9 G) (r9_5 G r5_9) r5_10 (r10_11 G) (r11_4 G r4_11) (r4_0 G r0_4))
                        · rcases e38 G with r4_8|b4_8
                          · rcases e31 G with r3_7|b3_7
                            · exact Or.inl (fast9 580988055585 0 1 3 7 6 4 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_7 (r7_6 G) (r6_4 G r4_6) r4_8 (r8_9 G) (r9_5 G r5_9) (r5_0 G r0_5))
                            · rcases e12 G with r1_4|b1_4
                              · rcases e28 G with r3_4|b3_4
                                · exact Or.inl (fast9 95137830285345 0 1 3 4 11 10 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_4 r4_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_5 G r5_9) (r5_0 G r0_5))
                                · rcases e9 G with r0_11|b0_11
                                  · rcases e17 G with r1_9|b1_9
                                    · exact Or.inl (fast9 167362095808545 0 1 9 5 4 6 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_5 G r5_9) (r5_4 G) r4_6 r6_8 r8_10 (r10_11 G) (r11_0 G r0_11))
                                    · exact Or.inr (fast10 167334617961505 0 1 9 2 3 4 5 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_2 G b2_9) (b2_3 G) b3_4 (b4_5 G) b5_10 (b10_11 G) (b11_7 G b7_11) (b7_0 G b0_7))
                                  · exact Or.inr (fast10 185818346382625 0 1 7 6 2 3 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_4 (b4_5 G) b5_10 (b10_11 G) (b11_0 G b0_11))
                              · exact Or.inr (fast10 6050153719585 0 1 4 5 10 3 2 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_10 (b10_3 G b3_10) (b3_2 G) b2_9 (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
                          · exact Or.inr (fast10 10265853102625 0 1 7 6 9 8 4 5 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_10 (b10_2 G b2_10) (b2_0 G b0_2))
                    · rcases e44 G with r5_8|b5_8
                      · rcases e46 G with r5_10|b5_10
                        · rcases e22 G with r2_6|b2_6
                          · exact Or.inl (fast9 131941489062945 0 1 3 2 6 4 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_6 (r6_4 G r4_6) r4_11 (r11_10 G) (r10_5 G r5_10) (r5_0 G r0_5))
                          · rcases e31 G with r3_7|b3_7
                            · exact Or.inl (fast9 131942562803745 0 1 3 7 6 4 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_7 (r7_6 G) (r6_4 G r4_6) r4_11 (r11_10 G) (r10_5 G r5_10) (r5_0 G r0_5))
                            · rcases e19 G with r1_11|b1_11
                              · rcases e20 G with r2_4|b2_4
                                · exact Or.inl (fast9 579931026465 0 1 3 2 4 6 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_4 r4_6 r6_8 (r8_9 G) (r9_5 G r5_9) (r5_0 G r0_5))
                                · rcases e17 G with r1_9|b1_9
                                  · exact Or.inl (fast9 132164827349025 0 1 9 8 6 4 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_6 G r6_8) (r6_4 G r4_6) r4_11 (r11_10 G) (r10_5 G r5_10) (r5_0 G r0_5))
                                  · exact Or.inr (fast10 113457266067745 0 1 9 6 7 11 10 3 2 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_6 G b6_9) (b6_7 G) b7_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_4 (b4_0 G b0_4))
                              · rcases e38 G with r4_8|b4_8
                                · rcases e24 G with r2_8|b2_8
                                  · exact Or.inl (fast9 131962880013345 0 1 3 2 8 4 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_8 (r8_4 G r4_8) r4_11 (r11_10 G) (r10_5 G r5_10) (r5_0 G r0_5))
                                  · exact Or.inr (fast10 57757260600865 0 1 11 10 3 2 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
                                · exact Or.inr (fast10 76455518824225 0 1 7 11 10 3 2 9 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_9 (b9_8 G) (b8_4 G b4_8) (b4_0 G b0_4))
                        · exact Or.inr (fast10 9140572943905 0 1 7 6 9 2 3 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_9 (b9_2 G b2_9) (b2_3 G) b3_10 (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
                      · exact Or.inr (fast10 4914258007585 0 1 7 10 3 2 9 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_10 (b10_3 G b3_10) (b3_2 G) b2_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) (b4_0 G b0_4))
                · exact Or.inr (fast10 167496007055905 0 1 7 6 9 8 3 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_9 (b9_8 G) (b8_3 G b3_8) b3_10 (b10_11 G) (b11_2 G b2_11) (b2_0 G b0_2))
        · rcases e24 G with r2_8|b2_8
          · rcases e31 G with r3_7|b3_7
            · exact Or.inl (fast9 14622938145 0 1 8 2 3 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
            · rcases e18 G with r1_10|b1_10
              · exact Or.inl (fast9 74247210074145 0 1 10 11 4 6 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_4 G r4_11) r4_6 r6_8 (r8_9 G) (r9_5 G r5_9) (r5_0 G r0_5))
              · rcases e20 G with r2_4|b2_4
                · rcases e32 G with r3_8|b3_8
                  · rcases e23 G with r2_7|b2_7
                    · exact Or.inl (fast9 14622934305 0 1 8 3 2 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_3 G r3_8) (r3_2 G) r2_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                    · rcases e47 G with r5_11|b5_11
                      · rcases e1 G with r0_3|b0_3
                        · exact Or.inl (fast9 105840884815905 0 1 8 9 5 11 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_5 G r5_9) r5_11 (r11_4 G r4_11) (r4_2 G r2_4) (r2_3 G) (r3_0 G r0_3))
                        · rcases e53 G with r7_9|b7_9
                          · exact Or.inl (fast9 141026703900705 0 1 8 9 7 6 4 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_4 G r4_6) r4_11 (r11_5 G r5_11) (r5_0 G r0_5))
                          · rcases e46 G with r5_10|b5_10
                            · exact Or.inl (fast9 131954290083105 0 1 8 3 2 4 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_3 G r3_8) (r3_2 G) r2_4 r4_11 (r11_10 G) (r10_5 G r5_10) (r5_0 G r0_5))
                            · rcases e38 G with r4_8|b4_8
                              · rcases e12 G with r1_4|b1_4
                                · exact Or.inl (fast9 148459849208865 0 1 4 2 3 8 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) (r2_3 G) r3_8 r8_10 (r10_11 G) (r11_5 G r5_11) (r5_0 G r0_5))
                                · rcases e33 G with r3_9|b3_9
                                  · exact Or.inl (fast9 141025261082145 0 1 8 9 3 2 4 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_4 r4_11 (r11_5 G r5_11) (r5_0 G r0_5))
                                  · exact Or.inr (fast10 6049046436385 0 1 4 5 10 7 6 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_10 (b10_7 G b7_10) (b7_6 G) b6_9 (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                              · exact Or.inr (fast10 4980708093985 0 1 3 10 5 4 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_10 (b10_5 G b5_10) (b5_4 G) b4_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
                      · rcases e7 G with r0_9|b0_9
                        · rcases e10 G with r1_2|b1_2
                          · exact Or.inl (fast9 640059654945 0 1 2 3 8 6 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_8 (r8_6 G r6_8) (r6_4 G r4_6) (r4_5 G) r5_9 (r9_0 G r0_9))
                          · rcases e28 G with r3_4|b3_4
                            · rcases e19 G with r1_11|b1_11
                              · exact Or.inl (fast9 53356388443425 0 1 11 4 2 3 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_4 G r4_11) (r4_2 G r2_4) (r2_3 G) r3_8 (r8_9 G) (r9_5 G r5_9) (r5_0 G r0_5))
                              · rcases e53 G with r7_9|b7_9
                                · exact Or.inl (fast9 633625531425 0 1 8 2 3 4 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) (r2_3 G) r3_4 r4_6 (r6_7 G) r7_9 (r9_0 G r0_9))
                                · rcases e38 G with r4_8|b4_8
                                  · rcases e44 G with r5_8|b5_8
                                    · rcases e14 G with r1_6|b1_6
                                      · exact Or.inl (fast9 579880641825 0 1 6 4 2 3 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_2 G r2_4) (r2_3 G) r3_8 (r8_9 G) (r9_5 G r5_9) (r5_0 G r0_5))
                                      · rcases e39 G with r4_9|b4_9
                                        · rcases e26 G with r2_10|b2_10
                                          · exact Or.inl (fast9 111682043446305 0 1 8 2 10 11 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) r2_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) r5_9 (r9_0 G r0_9))
                                          · rcases e12 G with r1_4|b1_4
                                            · rcases e35 G with r3_11|b3_11
                                              · exact Or.inl (fast9 106132946506785 0 1 4 2 3 11 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) (r2_3 G) r3_11 (r11_8 G r8_11) (r8_9 G) (r9_5 G r5_9) (r5_0 G r0_5))
                                              · rcases e6 G with r0_8|b0_8
                                                · rcases e27 G with r2_11|b2_11
                                                  · exact Or.inl (fast9 95137830208545 0 1 4 2 11 10 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) r2_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_5 G r5_9) (r5_0 G r0_5))
                                                  · rcases e43 G with r5_7|b5_7
                                                    · exact Or.inl (fast9 28044383265 0 1 4 2 3 8 6 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) (r2_3 G) r3_8 (r8_6 G r6_8) (r6_7 G) (r7_5 G r5_7) (r5_0 G r0_5))
                                                    · rcases e2 G with r0_4|b0_4
                                                      · rcases e52 G with r7_8|b7_8
                                                        · rcases e22 G with r2_6|b2_6
                                                          · exact Or.inl (fast9 581524718625 0 1 4 2 6 7 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) r2_6 (r6_7 G) r7_8 (r8_9 G) (r9_5 G r5_9) (r5_0 G r0_5))
                                                          · rcases e37 G with r4_7|b4_7
                                                            · rcases e30 G with r3_6|b3_6
                                                              · exact Or.inl (fast9 36349105185 0 1 4 2 3 6 7 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) (r2_3 G) r3_6 (r6_7 G) r7_8 (r8_5 G r5_8) (r5_0 G r0_5))
                                                              · rcases e40 G with r4_10|b4_10
                                                                · rcases e51 G with r6_11|b6_11
                                                                  · exact Or.inl (fast9 95137897316385 0 1 4 6 11 10 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 r6_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_5 G r5_9) (r5_0 G r0_5))
                                                                  · rcases e50 G with r6_10|b6_10
                                                                    · exact Or.inl (fast9 111630571733025 0 1 4 6 10 11 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 r6_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_5 G r5_9) (r5_0 G r0_5))
                                                                    · rcases e33 G with r3_9|b3_9
                                                                      · exact Or.inl (fast9 645654611745 0 1 4 6 7 8 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) r7_8 (r8_2 G r2_8) (r2_3 G) r3_9 (r9_0 G r0_9))
                                                                      · exact Or.inr (fast10 74218768210465 0 1 10 11 5 7 6 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_5 G b5_11) b5_7 (b7_6 G) b6_9 (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                                                                · exact Or.inr (fast10 167127183473185 0 1 3 6 7 5 4 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_10 (b10_11 G) (b11_2 G b2_11) (b2_0 G b0_2))
                                                            · exact Or.inr (fast10 92361281976865 0 1 3 10 11 5 4 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_7 (b7_6 G) (b6_2 G b2_6) (b2_0 G b0_2))
                                                        · exact Or.inr (fast10 148732083477025 0 1 6 9 8 7 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_9 (b9_8 G) (b8_7 G b7_8) b7_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                                                      · exact Or.inr (fast10 148435203941665 0 1 6 7 2 3 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_0 G b0_4))
                                                · exact Or.inr (fast10 111714112652065 0 1 2 3 10 11 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) b6_9 (b9_8 G) (b8_0 G b0_8))
                                            · exact Or.inr (fast10 92361818845825 0 2 3 10 11 5 4 1 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_1 G b1_4) b1_6 (b6_7 G) (b7_0 G b0_7))
                                        · exact Or.inr (fast10 111671841932065 0 1 2 3 10 11 5 4 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_9 (b9_7 G b7_9) (b7_0 G b0_7))
                                    · exact Or.inr (fast10 111706201146145 0 1 2 3 10 11 5 8 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_10 (b10_11 G) (b11_5 G b5_11) b5_8 (b8_9 G) (b9_7 G b7_9) (b7_0 G b0_7))
                                  · exact Or.inr (fast10 93014502879265 0 1 3 10 11 5 4 8 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_8 (b8_9 G) (b9_7 G b7_9) (b7_0 G b0_7))
                            · rcases e50 G with r6_10|b6_10
                              · exact Or.inl (fast9 111682110554145 0 1 8 6 10 11 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_6 G r6_8) r6_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) r5_9 (r9_0 G r0_9))
                              · exact Or.inr (fast10 131944237318945 0 1 2 3 4 5 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 (b4_5 G) b5_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_0 G b0_7))
                        · rcases e38 G with r4_8|b4_8
                          · rcases e37 G with r4_7|b4_7
                            · rcases e28 G with r3_4|b3_4
                              · rcases e21 G with r2_5|b2_5
                                · exact Or.inl (fast9 14304049185 0 1 8 6 7 4 3 2 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_6 G r6_8) (r6_7 G) (r7_4 G r4_7) (r4_3 G r3_4) (r3_2 G) r2_5 (r5_0 G r0_5))
                                · exact Or.inr (fast10 113939196163105 0 1 3 2 5 11 10 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_5 b5_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) b6_9 (b9_0 G b0_9))
                              · exact Or.inr (fast10 113939196424225 0 1 3 4 5 11 10 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_4 (b4_5 G) b5_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) b6_9 (b9_0 G b0_9))
                            · exact Or.inr (fast10 93048476741665 0 1 3 10 11 5 4 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_7 (b7_6 G) b6_9 (b9_0 G b0_9))
                          · exact Or.inr (fast10 106280315794465 0 1 3 2 7 11 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_7 b7_11 (b11_5 G b5_11) (b5_4 G) b4_8 (b8_9 G) (b9_0 G b0_9))
                  · exact Or.inr (fast10 74184118016545 0 1 10 11 7 6 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) b6_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                · rcases e44 G with r5_8|b5_8
                  · rcases e59 G with r9_11|b9_11
                    · rcases e46 G with r5_10|b5_10
                      · rcases e23 G with r2_7|b2_7
                        · exact Or.inl (fast9 132392959607040 2 7 6 4 5 9 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_9 r9_11 (r11_10 G) (r10_8 G r8_10) (r8_2 G r2_8))
                        · rcases e30 G with r3_6|b3_6
                          · exact Or.inl (fast9 132392422744320 2 3 6 4 5 9 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_4 G r4_6) (r4_5 G) r5_9 r9_11 (r11_10 G) (r10_8 G r8_10) (r8_2 G r2_8))
                          · rcases e29 G with r3_5|b3_5
                            · rcases e53 G with r7_9|b7_9
                              · exact Or.inl (fast9 123571923320865 0 1 8 6 7 9 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_6 G r6_8) (r6_7 G) r7_9 r9_11 (r11_4 G r4_11) (r4_5 G) (r5_0 G r0_5))
                              · rcases e7 G with r0_9|b0_9
                                · exact Or.inl (fast9 141368855319585 0 1 8 2 3 5 4 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) (r2_3 G) r3_5 (r5_4 G) r4_11 (r11_9 G r9_11) (r9_0 G r0_9))
                                · rcases e38 G with r4_8|b4_8
                                  · rcases e43 G with r5_7|b5_7
                                    · exact Or.inl (fast9 88250967785505 0 1 8 9 11 4 6 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) r9_11 (r11_4 G r4_11) r4_6 (r6_7 G) (r7_5 G r5_7) (r5_0 G r0_5))
                                    · exact Or.inr (fast10 3988035880225 0 1 10 3 2 4 5 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_3 G b3_10) (b3_2 G) b2_4 (b4_5 G) b5_7 (b7_6 G) b6_9 (b9_0 G b0_9))
                                  · exact Or.inr (fast10 76592957646625 0 1 7 11 10 3 2 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_4 b4_8 (b8_9 G) (b9_0 G b0_9))
                            · exact Or.inr (fast10 73668730911265 0 1 10 11 7 6 3 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_3 G b3_6) b3_5 (b5_4 G) (b4_2 G b2_4) (b2_0 G b0_2))
                      · rcases e17 G with r1_9|b1_9
                        · exact Or.inl (fast9 76098357952545 0 1 9 11 10 8 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 r9_11 (r11_10 G) (r10_8 G r8_10) (r8_6 G r6_8) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                        · exact Or.inr (fast10 113457274358305 0 1 9 6 7 11 10 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_6 G b6_9) (b6_7 G) b7_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_2 G b2_4) (b2_0 G b0_2))
                    · rcases e43 G with r5_7|b5_7
                      · exact Or.inl (fast9 92374136389665 0 1 8 10 11 4 6 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_10 (r10_11 G) (r11_4 G r4_11) r4_6 (r6_7 G) (r7_5 G r5_7) (r5_0 G r0_5))
                      · exact Or.inr (fast10 74012865137185 0 1 10 11 9 6 7 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_9 G b9_11) (b9_6 G b6_9) (b6_7 G) (b7_5 G b5_7) (b5_4 G) (b4_2 G b2_4) (b2_0 G b0_2))
                  · exact Or.inr (fast10 582662566945 0 1 3 2 4 5 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_4 (b4_5 G) b5_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
          · exact Or.inr (fast10 92949115320865 0 1 3 10 11 7 6 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) b6_9 (b9_8 G) (b8_2 G b2_8) (b2_0 G b0_2))
  · exact Or.inr (fast10 132311634975265 0 1 7 6 9 8 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_9 (b9_8 G) b8_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))

theorem b910_432 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (r8_10 : G.red 8 10) (r5_9 : G.red 5 9) (b7_11 : G.blue 7 11) (b1_7 : G.blue 1 7) (b3_10 : G.blue 3 10) (r4_11 : G.red 4 11) (r6_8 : G.red 6 8) (b6_9 : G.blue 6 9) (r1_8 : G.red 1 8) (b0_5 : G.blue 0 5) (r2_4 : G.red 2 4) (b0_3 : G.blue 0 3) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e32 G with r3_8|b3_8
  · rcases e5 G with r0_7|b0_7
    · rcases e44 G with r5_8|b5_8
      · rcases e11 G with r1_3|b1_3
        · exact Or.inl (fast9 32621540385 0 1 3 2 4 5 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_4 (r4_5 G) r5_8 (r8_6 G r6_8) (r6_7 G) (r7_0 G r0_7))
        · rcases e24 G with r2_8|b2_8
          · rcases e10 G with r1_2|b1_2
            · exact Or.inl (fast9 24031740705 0 1 2 3 8 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_8 (r8_5 G r5_8) (r5_4 G) r4_6 (r6_7 G) (r7_0 G r0_7))
            · rcases e18 G with r1_10|b1_10
              · exact Or.inl (fast9 3318265370145 0 1 10 8 3 2 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_3 G r3_8) (r3_2 G) r2_4 r4_6 (r6_7 G) (r7_0 G r0_7))
              · rcases e13 G with r1_5|b1_5
                · exact Or.inl (fast9 32618341665 0 1 5 4 2 3 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_8 (r8_6 G r6_8) (r6_7 G) (r7_0 G r0_7))
                · rcases e39 G with r4_9|b4_9
                  · rcases e31 G with r3_7|b3_7
                    · exact Or.inl (fast9 290184398625 0 1 8 9 5 4 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_7 (r7_0 G r0_7))
                    · rcases e38 G with r4_8|b4_8
                      · rcases e40 G with r4_10|b4_10
                        · rcases e19 G with r1_11|b1_11
                          · exact Or.inl (fast9 52809173329185 0 1 11 4 2 3 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_4 G r4_11) (r4_2 G r2_4) (r2_3 G) r3_8 (r8_6 G r6_8) (r6_7 G) (r7_0 G r0_7))
                          · rcases e9 G with r0_11|b0_11
                            · exact Or.inl (fast9 167156419683585 0 7 6 4 2 3 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_6 G) (r6_4 G r4_6) (r4_2 G r2_4) (r2_3 G) r3_8 r8_10 (r10_11 G) (r11_0 G r0_11))
                            · rcases e6 G with r0_8|b0_8
                              · rcases e51 G with r6_11|b6_11
                                · exact Or.inl (fast9 129757807445025 0 1 8 2 4 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) r2_4 r4_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_0 G r0_7))
                                · rcases e37 G with r4_7|b4_7
                                  · rcases e35 G with r3_11|b3_11
                                    · exact Or.inl (fast9 105568551785505 0 1 8 2 3 11 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) (r2_3 G) r3_11 (r11_4 G r4_11) r4_6 (r6_7 G) (r7_0 G r0_7))
                                    · rcases e17 G with r1_9|b1_9
                                      · exact Or.inl (fast9 238773626145 0 1 9 4 2 3 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_4 G r4_9) (r4_2 G r2_4) (r2_3 G) r3_8 (r8_6 G r6_8) (r6_7 G) (r7_0 G r0_7))
                                      · rcases e21 G with r2_5|b2_5
                                        · exact Or.inl (fast9 15441806625 0 1 8 3 2 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_3 G r3_8) (r3_2 G) r2_5 (r5_4 G) r4_6 (r6_7 G) (r7_0 G r0_7))
                                        · exact Or.inr (fast10 113457275898145 0 1 9 6 7 11 10 3 2 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_6 G b6_9) (b6_7 G) b7_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_5 (b5_0 G b0_5))
                                  · exact Or.inr (fast10 111052950422305 0 1 2 3 10 11 6 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_4 G b4_7) (b4_5 G) (b5_0 G b0_5))
                              · exact Or.inr (fast10 111714112652065 0 1 2 3 10 11 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) b6_9 (b9_8 G) (b8_0 G b0_8))
                        · rcases e25 G with r2_9|b2_9
                          · exact Or.inl (fast9 359039173665 0 1 8 2 9 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) r2_9 (r9_5 G r5_9) (r5_4 G) r4_6 (r6_7 G) (r7_0 G r0_7))
                          · exact Or.inr (fast10 132217978815265 0 1 2 9 6 7 11 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_9 (b9_6 G b6_9) (b6_7 G) b7_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) (b5_0 G b0_5))
                      · exact Or.inr (fast10 516850008865 0 1 2 3 7 6 9 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 (b7_6 G) b6_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_0 G b0_5))
                  · exact Or.inr (fast10 92910471688225 0 1 3 10 11 7 6 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) b6_9 (b9_4 G b4_9) (b4_5 G) (b5_0 G b0_5))
          · exact Or.inr (fast10 92949115320865 0 1 3 10 11 7 6 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) b6_9 (b9_8 G) (b8_2 G b2_8) (b2_0 G b0_2))
      · exact Or.inr (fast10 92949125804545 0 2 3 10 11 7 6 9 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) b6_9 (b9_8 G) (b8_5 G b5_8) (b5_0 G b0_5))
    · rcases e46 G with r5_10|b5_10
      · rcases e23 G with r2_7|b2_7
        · exact Or.inl (fast9 57619541786880 2 4 11 10 5 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_4 r4_11 (r11_10 G) (r10_5 G r5_10) r5_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_2 G r2_7))
        · rcases e9 G with r0_11|b0_11
          · exact Or.inl (fast9 167138660074785 0 1 8 3 2 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_3 G r3_8) (r3_2 G) r2_4 (r4_5 G) r5_10 (r10_11 G) (r11_0 G r0_11))
          · rcases e11 G with r1_3|b1_3
            · exact Or.inl (fast9 95146418119440 1 3 2 4 11 10 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_4 r4_11 (r11_10 G) (r10_5 G r5_10) r5_9 (r9_8 G) (r8_1 G r1_8))
            · rcases e38 G with r4_8|b4_8
              · rcases e44 G with r5_8|b5_8
                · rcases e31 G with r3_7|b3_7
                  · exact Or.inl (fast9 148456423891200 2 3 7 6 8 5 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) r6_8 (r8_5 G r5_8) r5_10 (r10_11 G) (r11_4 G r4_11) (r4_2 G r2_4))
                  · rcases e39 G with r4_9|b4_9
                    · rcases e4 G with r0_6|b0_6
                      · exact Or.inl (fast9 130030291648545 0 1 8 9 5 10 11 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_5 G r5_9) r5_10 (r10_11 G) (r11_4 G r4_11) r4_6 (r6_0 G r0_6))
                      · rcases e24 G with r2_8|b2_8
                        · rcases e54 G with r7_10|b7_10
                          · exact Or.inl (fast9 6886851682560 2 3 8 9 5 10 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_9 G) (r9_5 G r5_9) r5_10 (r10_7 G r7_10) (r7_6 G) (r6_4 G r4_6) (r4_2 G r2_4))
                          · rcases e57 G with r8_11|b8_11
                            · rcases e53 G with r7_9|b7_9
                              · rcases e30 G with r3_6|b3_6
                                · exact Or.inl (fast9 95146468450560 2 3 6 4 11 10 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_4 G r4_6) r4_11 (r11_10 G) (r10_5 G r5_10) r5_9 (r9_8 G) (r8_2 G r2_8))
                                · rcases e22 G with r2_6|b2_6
                                  · exact Or.inl (fast9 130030291656960 2 3 8 9 5 10 11 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_9 G) (r9_5 G r5_9) r5_10 (r10_11 G) (r11_4 G r4_11) r4_6 (r6_2 G r2_6))
                                  · rcases e35 G with r3_11|b3_11
                                    · exact Or.inl (fast9 53229548478720 2 3 11 4 5 9 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_4 G r4_11) (r4_5 G) r5_9 (r9_7 G r7_9) (r7_6 G) r6_8 (r8_2 G r2_8))
                                    · rcases e6 G with r0_8|b0_8
                                      · rcases e12 G with r1_4|b1_4
                                        · rcases e14 G with r1_6|b1_6
                                          · exact Or.inl (fast9 95146468442145 0 1 6 4 11 10 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) r4_11 (r11_10 G) (r10_5 G r5_10) r5_9 (r9_8 G) (r8_0 G r0_8))
                                          · rcases e40 G with r4_10|b4_10
                                            · rcases e51 G with r6_11|b6_11
                                              · exact Or.inl (fast9 141121472888865 0 1 4 5 9 7 6 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_9 (r9_7 G r7_9) (r7_6 G) r6_11 (r11_8 G r8_11) (r8_0 G r0_8))
                                              · rcases e28 G with r3_4|b3_4
                                                · rcases e27 G with r2_11|b2_11
                                                  · exact Or.inl (fast9 95146418045985 0 1 4 2 11 10 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) r2_11 (r11_10 G) (r10_5 G r5_10) r5_9 (r9_8 G) (r8_0 G r0_8))
                                                  · rcases e50 G with r6_10|b6_10
                                                    · exact Or.inl (fast9 9180077555745 0 1 4 5 9 7 6 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_9 (r9_7 G r7_9) (r7_6 G) r6_10 (r10_8 G r8_10) (r8_0 G r0_8))
                                                    · rcases e52 G with r7_8|b7_8
                                                      · rcases e19 G with r1_11|b1_11
                                                        · exact Or.inl (fast9 53229548470305 0 1 11 4 5 9 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_4 G r4_11) (r4_5 G) r5_9 (r9_7 G r7_9) (r7_6 G) r6_8 (r8_0 G r0_8))
                                                        · rcases e37 G with r4_7|b4_7
                                                          · rcases e8 G with r0_10|b0_10
                                                            · exact Or.inl (fast9 10402419397665 0 1 4 2 3 8 9 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) (r2_3 G) r3_8 (r8_9 G) (r9_5 G r5_9) r5_10 (r10_0 G r0_10))
                                                            · rcases e2 G with r0_4|b0_4
                                                              · rcases e10 G with r1_2|b1_2
                                                                · exact Or.inl (fast9 521845162785 0 1 2 3 4 5 9 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_4 (r4_5 G) r5_9 (r9_7 G r7_9) r7_8 (r8_0 G r0_8))
                                                                · rcases e26 G with r2_10|b2_10
                                                                  · exact Or.inl (fast9 7185487840545 0 1 4 3 2 10 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) (r3_2 G) r2_10 (r10_5 G r5_10) r5_9 (r9_8 G) (r8_0 G r0_8))
                                                                  · rcases e59 G with r9_11|b9_11
                                                                    · exact Or.inl (fast9 111572517322785 0 1 4 5 10 11 9 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_10 (r10_11 G) (r11_9 G r9_11) (r9_7 G r7_9) r7_8 (r8_0 G r0_8))
                                                                    · rcases e21 G with r2_5|b2_5
                                                                      · exact Or.inl (fast9 148472730961185 0 1 4 3 2 5 10 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) (r3_2 G) r2_5 r5_10 (r10_11 G) (r11_8 G r8_11) (r8_0 G r0_8))
                                                                      · exact Or.inr (fast10 113594177980705 0 1 7 6 9 11 10 3 2 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_9 b9_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_5 (b5_0 G b0_5))
                                                              · rcases e21 G with r2_5|b2_5
                                                                · exact Or.inl (fast9 148472730961185 0 1 4 3 2 5 10 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) (r3_2 G) r2_5 r5_10 (r10_11 G) (r11_8 G r8_11) (r8_0 G r0_8))
                                                                · exact Or.inr (fast10 129743791470625 0 1 3 6 7 10 11 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_6 (b6_7 G) b7_10 (b10_11 G) (b11_2 G b2_11) b2_5 (b5_4 G) (b4_0 G b0_4))
                                                          · exact Or.inr (fast10 129744614536225 0 1 3 2 6 10 11 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_6 b6_10 (b10_11 G) (b11_7 G b7_11) (b7_4 G b4_7) (b4_5 G) (b5_0 G b0_5))
                                                      · exact Or.inr (fast10 186262078108705 0 1 3 2 6 9 8 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_6 b6_9 (b9_8 G) (b8_7 G b7_8) b7_10 (b10_11 G) (b11_0 G b0_11))
                                                · exact Or.inr (fast10 75867974371105 0 1 6 11 10 7 2 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_11 (b11_10 G) (b10_7 G b7_10) (b7_2 G b2_7) (b2_3 G) b3_4 (b4_5 G) (b5_0 G b0_5))
                                            · exact Or.inr (fast10 131943100920865 0 1 3 2 6 7 11 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_6 (b6_7 G) b7_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) (b5_0 G b0_5))
                                        · exact Or.inr (fast10 185819732334145 0 5 4 1 3 2 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) (b4_1 G b1_4) b1_3 (b3_2 G) b2_6 (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
                                      · exact Or.inr (fast10 93021341247265 0 1 7 10 11 3 2 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_6 b6_9 (b9_8 G) (b8_0 G b0_8))
                              · rcases e43 G with r5_7|b5_7
                                · exact Or.inl (fast9 148448370827520 2 3 8 6 7 5 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_6 G r6_8) (r6_7 G) (r7_5 G r5_7) r5_10 (r10_11 G) (r11_4 G r4_11) (r4_2 G r2_4))
                                · rcases e59 G with r9_11|b9_11
                                  · rcases e6 G with r0_8|b0_8
                                    · rcases e10 G with r1_2|b1_2
                                      · exact Or.inl (fast9 132392372405025 0 1 2 4 5 9 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_4 (r4_5 G) r5_9 r9_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                                      · rcases e12 G with r1_4|b1_4
                                        · rcases e8 G with r0_10|b0_10
                                          · exact Or.inl (fast9 10402419397665 0 1 4 2 3 8 9 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) (r2_3 G) r3_8 (r8_9 G) (r9_5 G r5_9) r5_10 (r10_0 G r0_10))
                                          · rcases e30 G with r3_6|b3_6
                                            · exact Or.inl (fast9 132392422744320 2 3 6 4 5 9 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_4 G r4_6) (r4_5 G) r5_9 r9_11 (r11_10 G) (r10_8 G r8_10) (r8_2 G r2_8))
                                            · rcases e52 G with r7_8|b7_8
                                              · rcases e35 G with r3_11|b3_11
                                                · exact Or.inl (fast9 113288360973345 0 1 4 2 3 11 10 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) (r2_3 G) r3_11 (r11_10 G) (r10_5 G r5_10) r5_8 (r8_0 G r0_8))
                                                · rcases e28 G with r3_4|b3_4
                                                  · rcases e22 G with r2_6|b2_6
                                                    · exact Or.inl (fast9 105929081299200 2 3 4 5 9 11 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 (r4_5 G) r5_9 r9_11 (r11_8 G r8_11) (r8_7 G r7_8) (r7_6 G) (r6_2 G r2_6))
                                                    · rcases e40 G with r4_10|b4_10
                                                      · rcases e7 G with r0_9|b0_9
                                                        · exact Or.inl (fast9 149078315062305 0 1 4 2 3 8 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) (r2_3 G) r3_8 r8_10 (r10_11 G) (r11_9 G r9_11) (r9_0 G r0_9))
                                                        · rcases e37 G with r4_7|b4_7
                                                          · rcases e50 G with r6_10|b6_10
                                                            · exact Or.inl (fast9 113632088358945 0 1 4 5 9 11 10 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_9 r9_11 (r11_10 G) (r10_6 G r6_10) r6_8 (r8_0 G r0_8))
                                                            · rcases e2 G with r0_4|b0_4
                                                              · rcases e14 G with r1_6|b1_6
                                                                · exact Or.inl (fast9 132392422735905 0 1 6 4 5 9 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) r5_9 r9_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                                                                · rcases e51 G with r6_11|b6_11
                                                                  · exact Or.inl (fast9 105937637670945 0 1 4 5 9 11 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_9 r9_11 (r11_6 G r6_11) (r6_7 G) r7_8 (r8_0 G r0_8))
                                                                  · rcases e18 G with r1_10|b1_10
                                                                    · exact Or.inl (fast9 3667906889505 0 1 10 5 9 8 2 3 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_5 G r5_10) r5_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) r3_4 (r4_0 G r0_4))
                                                                    · rcases e21 G with r2_5|b2_5
                                                                      · exact Or.inl (fast9 130330788037665 0 1 4 2 5 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) r2_5 r5_10 (r10_11 G) (r11_9 G r9_11) (r9_8 G) (r8_0 G r0_8))
                                                                      · exact Or.inr (fast10 74356779669025 0 1 10 11 3 2 5 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_5 b5_7 (b7_6 G) b6_9 (b9_0 G b0_9))
                                                              · exact Or.inr (fast10 129744613557025 0 1 2 3 6 10 11 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_6 b6_10 (b10_11 G) (b11_7 G b7_11) (b7_5 G b5_7) (b5_4 G) (b4_0 G b0_4))
                                                          · rcases e13 G with r1_5|b1_5
                                                            · exact Or.inl (fast9 92397635012385 0 1 5 10 11 4 2 3 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_10 (r10_11 G) (r11_4 G r4_11) (r4_2 G r2_4) (r2_3 G) r3_8 (r8_0 G r0_8))
                                                            · exact Or.inr (fast10 185818911377185 0 1 5 4 7 6 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_10 (b10_11 G) (b11_0 G b0_11))
                                                      · exact Or.inr (fast10 185819167474465 0 1 2 3 6 7 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_10 (b10_11 G) (b11_0 G b0_11))
                                                  · rcases e42 G with r5_6|b5_6
                                                    · exact Or.inl (fast9 130330855145505 0 1 4 6 5 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_5 G r5_6) r5_10 (r10_11 G) (r11_9 G r9_11) (r9_8 G) (r8_0 G r0_8))
                                                    · exact Or.inr (fast10 185819736654625 0 1 2 3 4 5 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 (b4_5 G) b5_6 (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
                                              · exact Or.inr (fast10 186262078112545 0 1 2 3 6 9 8 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_6 b6_9 (b9_8 G) (b8_7 G b7_8) b7_10 (b10_11 G) (b11_0 G b0_11))
                                        · exact Or.inr (fast10 148436655760705 0 5 4 1 2 3 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) (b4_1 G b1_4) b1_2 (b2_3 G) b3_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                                    · rcases e10 G with r1_2|b1_2
                                      · rcases e8 G with r0_10|b0_10
                                        · exact Or.inl (fast9 151135604589345 0 1 2 3 8 4 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_8 (r8_4 G r4_8) r4_9 r9_11 (r11_10 G) (r10_0 G r0_10))
                                        · rcases e28 G with r3_4|b3_4
                                          · exact Or.inl (fast9 132392372417040 1 2 3 4 5 9 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_4 (r4_5 G) r5_9 r9_11 (r11_10 G) (r10_8 G r8_10) (r8_1 G r1_8))
                                          · exact Or.inr (fast10 111714114945025 0 5 4 3 10 11 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) (b4_3 G b3_4) b3_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) b6_9 (b9_8 G) (b8_0 G b0_8))
                                      · exact Or.inr (fast10 111714112652065 0 1 2 3 10 11 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) b6_9 (b9_8 G) (b8_0 G b0_8))
                                  · rcases e2 G with r0_4|b0_4
                                    · rcases e10 G with r1_2|b1_2
                                      · exact Or.inl (fast9 148455551484705 0 1 2 3 8 5 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_8 (r8_5 G r5_8) r5_10 (r10_11 G) (r11_4 G r4_11) (r4_0 G r0_4))
                                      · exact Or.inr (fast10 111534271382305 0 1 2 3 10 11 9 6 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_10 (b10_11 G) (b11_9 G b9_11) (b9_6 G b6_9) (b6_7 G) (b7_5 G b5_7) (b5_0 G b0_5))
                                    · exact Or.inr (fast10 92773568622625 0 1 3 10 11 9 6 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_10 (b10_11 G) (b11_9 G b9_11) (b9_6 G b6_9) (b6_7 G) (b7_5 G b5_7) (b5_4 G) (b4_0 G b0_4))
                            · exact Or.inr (fast10 130396717069345 0 1 3 2 7 10 11 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_7 b7_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_6 G b6_9) (b6_0 G b0_6))
                        · exact Or.inr (fast10 92949115320865 0 1 3 10 11 7 6 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) b6_9 (b9_8 G) (b8_2 G b2_8) (b2_0 G b0_2))
                    · exact Or.inr (fast10 92910471688225 0 1 3 10 11 7 6 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) b6_9 (b9_4 G b4_9) (b4_5 G) (b5_0 G b0_5))
                · exact Or.inr (fast10 92949125804065 0 1 3 10 11 7 6 9 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) b6_9 (b9_8 G) (b8_5 G b5_8) (b5_0 G b0_5))
              · exact Or.inr (fast10 516850005025 0 1 3 2 7 6 9 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_7 (b7_6 G) b6_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_0 G b0_5))
      · rcases e25 G with r2_9|b2_9
        · rcases e12 G with r1_4|b1_4
          · rcases e35 G with r3_11|b3_11
            · exact Or.inl (fast9 132254931248400 1 4 5 9 2 3 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) r5_9 (r9_2 G r2_9) (r2_3 G) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_1 G r1_8))
            · rcases e38 G with r4_8|b4_8
              · rcases e31 G with r3_7|b3_7
                · exact Or.inl (fast9 315549181200 1 4 5 9 2 3 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) r5_9 (r9_2 G r2_9) (r2_3 G) r3_7 (r7_6 G) r6_8 (r8_1 G r1_8))
                · rcases e54 G with r7_10|b7_10
                  · exact Or.inl (fast9 5030858400000 2 3 8 10 7 6 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 r8_10 (r10_7 G r7_10) (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_9 (r9_2 G r2_9))
                  · rcases e39 G with r4_9|b4_9
                    · rcases e44 G with r5_8|b5_8
                      · rcases e8 G with r0_10|b0_10
                        · exact Or.inl (fast9 10273566193185 0 1 4 5 9 2 3 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_9 (r9_2 G r2_9) (r2_3 G) r3_8 r8_10 (r10_0 G r0_10))
                        · rcases e4 G with r0_6|b0_6
                          · exact Or.inl (fast9 378112538145 0 1 4 5 9 2 3 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_9 (r9_2 G r2_9) (r2_3 G) r3_8 (r8_6 G r6_8) (r6_0 G r0_6))
                          · rcases e24 G with r2_8|b2_8
                            · rcases e9 G with r0_11|b0_11
                              · exact Or.inl (fast9 167499433969185 0 1 4 5 9 2 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_9 (r9_2 G r2_9) r2_8 r8_10 (r10_11 G) (r11_0 G r0_11))
                              · rcases e6 G with r0_8|b0_8
                                · rcases e23 G with r2_7|b2_7
                                  · exact Or.inl (fast9 384269747745 0 1 4 5 9 2 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_9 (r9_2 G r2_9) r2_7 (r7_6 G) r6_8 (r8_0 G r0_8))
                                  · rcases e17 G with r1_9|b1_9
                                    · rcases e30 G with r3_6|b3_6
                                      · exact Or.inl (fast9 382390728225 0 1 4 5 9 2 3 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_9 (r9_2 G r2_9) (r2_3 G) r3_6 r6_8 (r8_0 G r0_8))
                                      · rcases e57 G with r8_11|b8_11
                                        · rcases e11 G with r1_3|b1_3
                                          · exact Or.inl (fast9 132323647829025 0 1 3 2 9 4 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_9 (r9_4 G r4_9) r4_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                                          · rcases e40 G with r4_10|b4_10
                                            · rcases e53 G with r7_9|b7_9
                                              · exact Or.inl (fast9 452381083425 0 1 4 6 7 9 2 3 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) r7_9 (r9_2 G r2_9) (r2_3 G) r3_8 (r8_0 G r0_8))
                                              · rcases e59 G with r9_11|b9_11
                                                · exact Or.inl (fast9 92809948530465 0 1 4 10 11 9 2 3 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_10 (r10_11 G) (r11_9 G r9_11) (r9_2 G r2_9) (r2_3 G) r3_8 (r8_0 G r0_8))
                                                · exact Or.inr (fast10 151115582682145 0 1 3 2 7 6 9 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_7 (b7_6 G) b6_9 b9_11 (b11_10 G) (b10_5 G b5_10) (b5_0 G b0_5))
                                            · rcases e13 G with r1_5|b1_5
                                              · exact Or.inl (fast9 76510549735440 1 5 4 11 10 8 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_11 (r11_10 G) (r10_8 G r8_10) (r8_3 G r3_8) (r3_2 G) r2_9 (r9_1 G r1_9))
                                              · exact Or.inr (fast10 111053261535265 0 1 5 4 10 11 3 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_7 (b7_6 G) (b6_0 G b0_6))
                                        · exact Or.inr (fast10 169841092744225 0 1 7 2 3 6 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_2 G b2_7) (b2_3 G) b3_6 b6_9 (b9_8 G) b8_11 (b11_10 G) (b10_0 G b0_10))
                                    · exact Or.inr (fast10 150840671237665 0 1 9 6 7 2 3 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_6 G b6_9) (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_11 (b11_10 G) (b10_5 G b5_10) (b5_0 G b0_5))
                                · rcases e10 G with r1_2|b1_2
                                  · rcases e37 G with r4_7|b4_7
                                    · rcases e7 G with r0_9|b0_9
                                      · exact Or.inl (fast9 640059654945 0 1 2 3 8 6 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_8 (r8_6 G r6_8) (r6_4 G r4_6) (r4_5 G) r5_9 (r9_0 G r0_9))
                                      · rcases e22 G with r2_6|b2_6
                                        · rcases e18 G with r1_10|b1_10
                                          · exact Or.inl (fast9 150651967844880 1 2 3 8 6 7 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_8 (r8_6 G r6_8) (r6_7 G) (r7_4 G r4_7) r4_11 (r11_10 G) (r10_1 G r1_10))
                                          · exact Or.inr (fast10 76529740558945 0 2 3 11 10 1 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_11 (b11_10 G) (b10_1 G b1_10) b1_7 (b7_6 G) b6_9 (b9_8 G) (b8_0 G b0_8))
                                        · exact Or.inr (fast10 93021341247265 0 1 7 10 11 3 2 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_6 b6_9 (b9_8 G) (b8_0 G b0_8))
                                    · exact Or.inr (fast10 5061490389505 0 2 3 10 5 4 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_10 (b10_5 G b5_10) (b5_4 G) b4_7 (b7_6 G) b6_9 (b9_8 G) (b8_0 G b0_8))
                                  · exact Or.inr (fast10 111714112652065 0 1 2 3 10 11 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) b6_9 (b9_8 G) (b8_0 G b0_8))
                            · exact Or.inr (fast10 10265854773025 0 1 7 6 9 8 2 3 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_10 (b10_5 G b5_10) (b5_0 G b0_5))
                      · exact Or.inr (fast10 9166340004385 0 1 7 6 9 8 5 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_9 (b9_8 G) (b8_5 G b5_8) b5_10 (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
                    · exact Or.inr (fast10 9140570593825 0 1 7 6 9 4 5 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_9 (b9_4 G b4_9) (b4_5 G) b5_10 (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
              · exact Or.inr (fast10 10265853141025 0 1 7 6 9 8 4 5 10 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_10 (b10_3 G b3_10) (b3_0 G b0_3))
          · rcases e51 G with r6_11|b6_11
            · exact Or.inl (fast9 92990446444800 2 3 8 10 11 6 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 r8_10 (r10_11 G) (r11_6 G r6_11) (r6_4 G r4_6) (r4_5 G) r5_9 (r9_2 G r2_9))
            · exact Or.inr (fast10 92360967533185 0 2 3 10 11 6 7 1 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_1 G b1_7) b1_4 (b4_5 G) (b5_0 G b0_5))
        · rcases e38 G with r4_8|b4_8
          · rcases e13 G with r1_5|b1_5
            · rcases e2 G with r0_4|b0_4
              · rcases e35 G with r3_11|b3_11
                · rcases e24 G with r2_8|b2_8
                  · exact Or.inl (fast9 141033844864545 0 1 5 9 8 2 3 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) r3_11 (r11_4 G r4_11) (r4_0 G r0_4))
                  · exact Or.inr (fast10 10265854773025 0 1 7 6 9 8 2 3 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_10 (b10_5 G b5_10) (b5_0 G b0_5))
                · exact Or.inr (fast10 150977573320225 0 1 7 6 9 2 3 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_9 (b9_2 G b2_9) (b2_3 G) b3_11 (b11_10 G) (b10_5 G b5_10) (b5_0 G b0_5))
              · exact Or.inr (fast10 9140572943905 0 1 7 6 9 2 3 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_9 (b9_2 G b2_9) (b2_3 G) b3_10 (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
            · exact Or.inr (fast10 92910463789345 0 1 5 10 11 7 6 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) b6_9 (b9_2 G b2_9) (b2_3 G) (b3_0 G b0_3))
          · exact Or.inr (fast10 10265853141025 0 1 7 6 9 8 4 5 10 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_10 (b10_3 G b3_10) (b3_0 G b0_3))
  · rcases e27 G with r2_11|b2_11
    · rcases e46 G with r5_10|b5_10
      · rcases e11 G with r1_3|b1_3
        · exact Or.inl (fast9 95146418119440 1 3 2 4 11 10 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_4 r4_11 (r11_10 G) (r10_5 G r5_10) r5_9 (r9_8 G) (r8_1 G r1_8))
        · rcases e39 G with r4_9|b4_9
          · rcases e31 G with r3_7|b3_7
            · exact Or.inl (fast9 167538964373760 2 3 7 6 4 9 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) r4_9 (r9_5 G r5_9) r5_10 (r10_11 G) (r11_2 G r2_11))
            · rcases e23 G with r2_7|b2_7
              · exact Or.inl (fast9 57619541786880 2 4 11 10 5 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_4 r4_11 (r11_10 G) (r10_5 G r5_10) r5_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_2 G r2_7))
              · rcases e18 G with r1_10|b1_10
                · rcases e5 G with r0_7|b0_7
                  · exact Or.inl (fast9 92374412232225 0 1 8 10 11 2 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_10 (r10_11 G) (r11_2 G r2_11) r2_4 r4_6 (r6_7 G) (r7_0 G r0_7))
                  · rcases e30 G with r3_6|b3_6
                    · exact Or.inl (fast9 150847925544720 1 8 9 4 6 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_8 (r8_9 G) (r9_4 G r4_9) r4_6 (r6_3 G r3_6) (r3_2 G) r2_11 (r11_10 G) (r10_1 G r1_10))
                    · rcases e19 G with r1_11|b1_11
                      · rcases e4 G with r0_6|b0_6
                        · exact Or.inl (fast9 130030291648545 0 1 8 9 5 10 11 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_5 G r5_9) r5_10 (r10_11 G) (r11_4 G r4_11) r4_6 (r6_0 G r0_6))
                        · rcases e43 G with r5_7|b5_7
                          · exact Or.inl (fast9 150642812651280 1 8 6 7 5 4 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_8 (r8_6 G r6_8) (r6_7 G) (r7_5 G r5_7) (r5_4 G) (r4_2 G r2_4) r2_11 (r11_10 G) (r10_1 G r1_10))
                          · rcases e38 G with r4_8|b4_8
                            · rcases e2 G with r0_4|b0_4
                              · exact Or.inl (fast9 130030140721185 0 1 8 9 5 10 11 2 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_5 G r5_9) r5_10 (r10_11 G) (r11_2 G r2_11) r2_4 (r4_0 G r0_4))
                              · rcases e10 G with r1_2|b1_2
                                · rcases e33 G with r3_9|b3_9
                                  · exact Or.inl (fast9 167430715748880 1 2 3 9 5 4 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_9 (r9_5 G r5_9) (r5_4 G) r4_8 r8_10 (r10_11 G) (r11_1 G r1_11))
                                  · rcases e17 G with r1_9|b1_9
                                    · exact Or.inl (fast9 57827562750480 1 2 11 10 5 4 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 r2_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) r4_6 r6_8 (r8_9 G) (r9_1 G r1_9))
                                    · exact Or.inr (fast10 129967867973665 0 1 9 8 3 10 11 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_3 G b3_8) b3_10 (b10_11 G) (b11_7 G b7_11) (b7_5 G b5_7) (b5_4 G) (b4_0 G b0_4))
                                · exact Or.inr (fast10 436066730785 0 1 2 3 8 9 6 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_5 G b5_7) (b5_4 G) (b4_0 G b0_4))
                            · exact Or.inr (fast10 654351741985 0 1 3 2 7 5 4 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_7 (b7_5 G b5_7) (b5_4 G) b4_8 (b8_9 G) (b9_6 G b6_9) (b6_0 G b0_6))
                      · exact Or.inr (fast10 57683960945185 0 1 11 10 3 8 9 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_3 G b3_10) b3_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_2 G b2_7) (b2_0 G b0_2))
                · exact Or.inr (fast10 74184118016545 0 1 10 11 7 6 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) b6_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
          · exact Or.inr (fast10 92910471688225 0 1 3 10 11 7 6 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) b6_9 (b9_4 G b4_9) (b4_5 G) (b5_0 G b0_5))
      · exact Or.inr (fast10 150995860468225 0 2 3 8 9 6 7 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) b7_11 (b11_10 G) (b10_5 G b5_10) (b5_0 G b0_5))
    · exact Or.inr (fast10 167496007055905 0 1 7 6 9 8 3 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_9 (b9_8 G) (b8_3 G b3_8) b3_10 (b10_11 G) (b11_2 G b2_11) (b2_0 G b0_2))

theorem b910_433 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (r8_10 : G.red 8 10) (r5_9 : G.red 5 9) (b7_11 : G.blue 7 11) (b1_7 : G.blue 1 7) (b3_10 : G.blue 3 10) (r4_11 : G.red 4 11) (b6_8 : G.blue 6 8) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e17 G with r1_9|b1_9
  · rcases e25 G with r2_9|b2_9
    · rcases e5 G with r0_7|b0_7
      · exact Or.inl (fast9 111276563300385 0 1 9 8 10 11 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_11 G) (r11_4 G r4_11) r4_6 (r6_7 G) (r7_0 G r0_7))
      · rcases e29 G with r3_5|b3_5
        · rcases e59 G with r9_11|b9_11
          · rcases e54 G with r7_10|b7_10
            · exact Or.inl (fast9 8351114338560 2 3 5 4 6 7 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_6 (r6_7 G) r7_10 (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9))
            · rcases e31 G with r3_7|b3_7
              · exact Or.inl (fast9 113903405441280 2 3 7 6 4 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) r4_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9))
              · rcases e12 G with r1_4|b1_4
                · rcases e1 G with r0_3|b0_3
                  · exact Or.inl (fast9 76373108693025 0 1 4 11 10 8 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9) (r2_3 G) (r3_0 G r0_3))
                  · rcases e8 G with r0_10|b0_10
                    · exact Or.inl (fast9 10411005138465 0 1 4 5 3 2 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_9 (r9_8 G) r8_10 (r10_0 G r0_10))
                    · rcases e13 G with r1_5|b1_5
                      · exact Or.inl (fast9 57608405944080 1 4 11 10 8 9 2 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 r4_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_5 (r5_1 G r1_5))
                      · rcases e24 G with r2_8|b2_8
                        · exact Or.inl (fast9 149078318138640 1 4 5 3 2 8 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_8 r8_10 (r10_11 G) (r11_9 G r9_11) (r9_1 G r1_9))
                        · rcases e39 G with r4_9|b4_9
                          · rcases e51 G with r6_11|b6_11
                            · exact Or.inl (fast9 113902619992320 2 3 5 4 6 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_6 r6_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9))
                            · rcases e38 G with r4_8|b4_8
                              · rcases e53 G with r7_9|b7_9
                                · rcases e40 G with r4_10|b4_10
                                  · rcases e47 G with r5_11|b5_11
                                    · exact Or.inl (fast9 76487046078720 2 3 5 11 10 4 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 r5_11 (r11_10 G) (r10_4 G r4_10) r4_6 (r6_7 G) r7_9 (r9_2 G r2_9))
                                    · exact Or.inr (fast10 75903500576545 0 1 5 11 10 3 2 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_8 (b8_6 G b6_8) (b6_7 G) (b7_0 G b0_7))
                                  · exact Or.inr (fast10 5534756661025 0 1 5 4 10 3 2 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_3 G b3_10) (b3_2 G) b2_8 (b8_6 G b6_8) (b6_7 G) (b7_0 G b0_7))
                                · exact Or.inr (fast10 132238654085665 0 1 7 9 8 6 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_9 (b9_8 G) (b8_6 G b6_8) b6_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
                              · exact Or.inr (fast10 169348416435745 0 1 5 4 8 2 3 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_2 G b2_8) (b2_3 G) b3_7 b7_11 (b11_10 G) (b10_0 G b0_10))
                          · exact Or.inr (fast10 11366902826785 0 1 5 4 9 8 2 3 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_7 b7_10 (b10_0 G b0_10))
                · rcases e42 G with r5_6|b5_6
                  · exact Or.inl (fast9 113902603280640 2 3 5 6 4 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 r5_6 (r6_4 G r4_6) r4_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9))
                  · exact Or.inr (fast10 131943094262305 0 1 4 5 6 7 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 (b6_7 G) b7_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
          · exact Or.inr (fast10 132376059484705 0 1 7 6 8 9 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_8 (b8_9 G) b9_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
        · rcases e2 G with r0_4|b0_4
          · rcases e46 G with r5_10|b5_10
            · rcases e11 G with r1_3|b1_3
              · exact Or.inl (fast9 148777674028065 0 1 3 2 9 5 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_9 (r9_5 G r5_9) r5_10 (r10_11 G) (r11_4 G r4_11) (r4_0 G r0_4))
              · rcases e59 G with r9_11|b9_11
                · rcases e31 G with r3_7|b3_7
                  · exact Or.inl (fast9 8350295466240 2 3 7 6 4 5 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_10 (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9))
                  · rcases e19 G with r1_11|b1_11
                    · rcases e52 G with r7_8|b7_8
                      · exact Or.inl (fast9 76100244406305 0 1 9 11 10 8 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 r9_11 (r11_10 G) (r10_8 G r8_10) (r8_7 G r7_8) (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
                      · rcases e1 G with r0_3|b0_3
                        · exact Or.inl (fast9 113524584555345 0 3 2 9 1 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_9 (r9_1 G r1_9) r1_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) (r4_0 G r0_4))
                        · rcases e4 G with r0_6|b0_6
                          · exact Or.inl (fast9 59670139502625 0 1 11 9 8 10 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_9 G r9_11) (r9_8 G) r8_10 (r10_5 G r5_10) (r5_4 G) r4_6 (r6_0 G r0_6))
                          · rcases e21 G with r2_5|b2_5
                            · exact Or.inl (fast9 57608405321505 0 1 11 10 8 9 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9) r2_5 (r5_4 G) (r4_0 G r0_4))
                            · rcases e39 G with r4_9|b4_9
                              · rcases e44 G with r5_8|b5_8
                                · rcases e10 G with r1_2|b1_2
                                  · exact Or.inl (fast9 148730429375265 0 1 2 9 8 5 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_9 (r9_8 G) (r8_5 G r5_8) r5_10 (r10_11 G) (r11_4 G r4_11) (r4_0 G r0_4))
                                  · rcases e53 G with r7_9|b7_9
                                    · exact Or.inl (fast9 57588940603425 0 1 11 10 5 9 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_5 G r5_10) r5_9 (r9_7 G r7_9) (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
                                    · exact Or.inr (fast10 111641131762465 0 1 2 3 10 11 7 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_10 (b10_11 G) (b11_7 G b7_11) b7_9 (b9_8 G) (b8_6 G b6_8) (b6_0 G b0_6))
                                · rcases e58 G with r9_10|b9_10
                                  · rcases e53 G with r7_9|b7_9
                                    · exact Or.inl (fast9 57588940603425 0 1 11 10 5 9 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_5 G r5_10) r5_9 (r9_7 G r7_9) (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
                                    · rcases e51 G with r6_11|b6_11
                                      · rcases e8 G with r0_10|b0_10
                                        · exact Or.inl (fast9 63187632586785 0 1 11 6 4 5 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_6 G r6_11) (r6_4 G r4_6) (r4_5 G) r5_9 (r9_8 G) r8_10 (r10_0 G r0_10))
                                        · exact Or.inr (fast10 169352830661665 0 1 3 2 5 8 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_5 b5_8 (b8_6 G b6_8) (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
                                      · exact Or.inr (fast10 132238654085665 0 1 7 9 8 6 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_9 (b9_8 G) (b8_6 G b6_8) b6_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
                                  · exact Or.inr (fast10 167635263173665 0 1 3 2 5 8 9 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_5 b5_8 (b8_9 G) b9_10 (b10_11 G) (b11_7 G b7_11) (b7_0 G b0_7))
                              · exact Or.inr (fast10 518237074465 0 1 3 2 5 4 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_5 (b5_4 G) b4_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_0 G b0_7))
                    · rcases e44 G with r5_8|b5_8
                      · rcases e1 G with r0_3|b0_3
                        · exact Or.inl (fast9 148730429383425 0 3 2 9 8 5 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_9 (r9_8 G) (r8_5 G r5_8) r5_10 (r10_11 G) (r11_4 G r4_11) (r4_0 G r0_4))
                        · rcases e39 G with r4_9|b4_9
                          · rcases e10 G with r1_2|b1_2
                            · exact Or.inl (fast9 148730429375265 0 1 2 9 8 5 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_9 (r9_8 G) (r8_5 G r5_8) r5_10 (r10_11 G) (r11_4 G r4_11) (r4_0 G r0_4))
                            · rcases e4 G with r0_6|b0_6
                              · exact Or.inl (fast9 129965867139105 0 1 9 8 5 10 11 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_5 G r5_8) r5_10 (r10_11 G) (r11_4 G r4_11) r4_6 (r6_0 G r0_6))
                              · rcases e53 G with r7_9|b7_9
                                · rcases e20 G with r2_4|b2_4
                                  · rcases e35 G with r3_11|b3_11
                                    · exact Or.inl (fast9 113455865091105 0 1 9 2 3 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) (r2_3 G) r3_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) (r4_0 G r0_4))
                                    · rcases e30 G with r3_6|b3_6
                                      · exact Or.inl (fast9 149078370689280 2 3 6 4 5 8 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_4 G r4_6) (r4_5 G) r5_8 r8_10 (r10_11 G) (r11_9 G r9_11) (r9_2 G r2_9))
                                      · rcases e58 G with r9_10|b9_10
                                        · rcases e14 G with r1_6|b1_6
                                          · exact Or.inl (fast9 148778798088225 0 1 6 7 9 5 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_9 (r9_5 G r5_9) r5_10 (r10_11 G) (r11_4 G r4_11) (r4_0 G r0_4))
                                          · rcases e32 G with r3_8|b3_8
                                            · exact Or.inl (fast9 7928518628385 0 1 9 2 3 8 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) (r2_3 G) r3_8 r8_10 (r10_5 G r5_10) (r5_4 G) (r4_0 G r0_4))
                                            · rcases e40 G with r4_10|b4_10
                                              · rcases e26 G with r2_10|b2_10
                                                · rcases e47 G with r5_11|b5_11
                                                  · exact Or.inl (fast9 113473041795105 0 1 9 8 5 11 10 2 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_5 G r5_8) r5_11 (r11_10 G) (r10_2 G r2_10) r2_4 (r4_0 G r0_4))
                                                  · rcases e38 G with r4_8|b4_8
                                                    · rcases e33 G with r3_9|b3_9
                                                      · exact Or.inl (fast9 6833301964065 0 1 9 3 2 10 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) (r3_2 G) r2_10 (r10_8 G r8_10) (r8_5 G r5_8) (r5_4 G) (r4_0 G r0_4))
                                                      · rcases e8 G with r0_10|b0_10
                                                        · exact Or.inl (fast9 10137288179745 0 1 9 7 6 4 5 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_7 G r7_9) (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_8 r8_10 (r10_0 G r0_10))
                                                        · exact Or.inr (fast10 169696422806305 0 1 2 3 9 8 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
                                                    · exact Or.inr (fast10 140761554633505 0 1 2 3 8 4 5 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 (b8_4 G b4_8) (b4_5 G) b5_11 (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                                                · rcases e33 G with r3_9|b3_9
                                                  · rcases e7 G with r0_9|b0_9
                                                    · rcases e13 G with r1_5|b1_5
                                                      · exact Or.inl (fast9 4831841974305 0 1 5 10 8 9 3 2 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_10 (r10_8 G r8_10) (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_4 (r4_0 G r0_4))
                                                      · rcases e38 G with r4_8|b4_8
                                                        · rcases e37 G with r4_7|b4_7
                                                          · rcases e51 G with r6_11|b6_11
                                                            · exact Or.inl (fast9 111259102543905 0 1 9 5 10 11 6 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_5 G r5_9) r5_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_4 G r4_7) (r4_0 G r0_4))
                                                            · rcases e28 G with r3_4|b3_4
                                                              · rcases e22 G with r2_6|b2_6
                                                                · exact Or.inl (fast9 7101883818240 2 3 4 5 8 10 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 (r4_5 G) r5_8 r8_10 (r10_9 G r9_10) (r9_7 G r7_9) (r7_6 G) (r6_2 G r2_6))
                                                                · rcases e27 G with r2_11|b2_11
                                                                  · exact Or.inl (fast9 94794232169505 0 1 9 2 11 10 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) r2_11 (r11_10 G) (r10_8 G r8_10) (r8_5 G r5_8) (r5_4 G) (r4_0 G r0_4))
                                                                  · rcases e49 G with r6_9|b6_9
                                                                    · rcases e23 G with r2_7|b2_7
                                                                      · exact Or.inl (fast9 7102135476480 2 3 4 5 8 10 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 (r4_5 G) r5_8 r8_10 (r10_9 G r9_10) (r9_6 G r6_9) (r6_7 G) (r7_2 G r2_7))
                                                                      · rcases e12 G with r1_4|b1_4
                                                                        · rcases e9 G with r0_11|b0_11
                                                                          · exact Or.inl (fast9 167538091840545 0 1 4 2 3 9 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) (r2_3 G) r3_9 (r9_5 G r5_9) r5_10 (r10_11 G) (r11_0 G r0_11))
                                                                          · rcases e6 G with r0_8|b0_8
                                                                            · exact Or.inl (fast9 132392367117345 0 1 4 2 3 9 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) (r2_3 G) r3_9 r9_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                                                                            · exact Or.inr (fast10 129787623392545 0 1 5 3 2 10 11 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_3 G b3_5) (b3_2 G) b2_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) b6_8 (b8_0 G b0_8))
                                                                        · exact Or.inr (fast10 148436909512225 0 1 4 5 3 2 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
                                                                    · exact Or.inr (fast10 92941632693025 0 1 2 10 11 3 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_10 (b10_11 G) (b11_3 G b3_11) b3_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
                                                              · exact Or.inr (fast10 148436908529185 0 1 5 4 3 2 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
                                                          · exact Or.inr (fast10 92361568314145 0 1 2 10 11 3 5 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_10 (b10_11 G) (b11_3 G b3_11) b3_5 (b5_4 G) b4_7 (b7_6 G) (b6_0 G b0_6))
                                                        · exact Or.inr (fast10 167149930047265 0 1 5 4 8 3 2 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_3 G b3_8) (b3_2 G) b2_10 (b10_11 G) (b11_7 G b7_11) (b7_0 G b0_7))
                                                    · exact Or.inr (fast10 111778537161505 0 1 2 3 10 11 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) b6_8 (b8_9 G) (b9_0 G b0_9))
                                                  · exact Or.inr (fast10 92877208183585 0 1 2 10 11 3 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_10 (b10_11 G) (b11_3 G b3_11) b3_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_0 G b0_7))
                                              · exact Or.inr (fast10 148436659094305 0 1 2 3 5 4 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 (b5_4 G) b4_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                                        · exact Or.inr (fast10 167635341820705 0 1 2 3 6 8 9 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_6 b6_8 (b8_9 G) b9_10 (b10_11 G) (b11_7 G b7_11) (b7_0 G b0_7))
                                  · exact Or.inr (fast10 148436658971425 0 1 2 4 5 3 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_4 (b4_5 G) (b5_3 G b3_5) b3_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                                · exact Or.inr (fast10 111641131762465 0 1 2 3 10 11 7 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_10 (b10_11 G) (b11_7 G b7_11) b7_9 (b9_8 G) (b8_6 G b6_8) (b6_0 G b0_6))
                          · exact Or.inr (fast10 434672998945 0 1 7 6 8 9 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
                      · rcases e28 G with r3_4|b3_4
                        · rcases e21 G with r2_5|b2_5
                          · exact Or.inl (fast9 5720903354145 0 1 9 8 10 5 2 3 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_5 G r5_10) (r5_2 G r2_5) (r2_3 G) r3_4 (r4_0 G r0_4))
                          · exact Or.inr (fast10 57211807094305 0 1 11 10 3 2 5 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_5 b5_8 (b8_6 G b6_8) (b6_7 G) (b7_0 G b0_7))
                        · exact Or.inr (fast10 52803493468705 0 1 11 7 6 8 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_7 G b7_11) (b7_6 G) b6_8 (b8_5 G b5_8) (b5_4 G) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
                · exact Or.inr (fast10 132376059484705 0 1 7 6 8 9 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_8 (b8_9 G) b9_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
            · rcases e16 G with r1_8|b1_8
              · rcases e59 G with r9_11|b9_11
                · rcases e31 G with r3_7|b3_7
                  · exact Or.inl (fast9 289776690465 0 1 8 9 2 3 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
                  · rcases e19 G with r1_11|b1_11
                    · rcases e54 G with r7_10|b7_10
                      · exact Or.inl (fast9 94847776653345 0 1 8 9 11 10 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) r9_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
                      · rcases e33 G with r3_9|b3_9
                        · rcases e23 G with r2_7|b2_7
                          · exact Or.inl (fast9 289776686625 0 1 8 9 3 2 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_7 (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
                          · rcases e21 G with r2_5|b2_5
                            · exact Or.inl (fast9 92784187475745 0 1 8 10 11 9 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_10 (r10_11 G) (r11_9 G r9_11) (r9_2 G r2_9) r2_5 (r5_4 G) (r4_0 G r0_4))
                            · rcases e39 G with r4_9|b4_9
                              · rcases e38 G with r4_8|b4_8
                                · rcases e1 G with r0_3|b0_3
                                  · exact Or.inl (fast9 92921625219105 0 1 8 10 11 4 5 9 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) r5_9 (r9_3 G r3_9) (r3_0 G r0_3))
                                  · rcases e7 G with r0_9|b0_9
                                    · rcases e26 G with r2_10|b2_10
                                      · exact Or.inl (fast9 95189360477985 0 1 8 4 11 10 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_4 G r4_8) r4_11 (r11_10 G) (r10_2 G r2_10) (r2_3 G) r3_9 (r9_0 G r0_9))
                                      · rcases e51 G with r6_11|b6_11
                                        · exact Or.inl (fast9 92990446436385 0 1 8 10 11 6 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_10 (r10_11 G) (r11_6 G r6_11) (r6_4 G r4_6) (r4_5 G) r5_9 (r9_0 G r0_9))
                                        · rcases e20 G with r2_4|b2_4
                                          · exact Or.inl (fast9 92990337353505 0 1 8 10 11 4 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_10 (r10_11 G) (r11_4 G r4_11) (r4_2 G r2_4) (r2_3 G) r3_9 (r9_0 G r0_9))
                                          · exact Or.inr (fast10 94558882408225 0 1 7 6 11 10 2 4 5 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_11 (b11_10 G) (b10_2 G b2_10) b2_4 (b4_5 G) (b5_3 G b3_5) (b3_0 G b0_3))
                                    · exact Or.inr (fast10 111778541351425 0 2 3 5 10 11 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 b5_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) b6_8 (b8_9 G) (b9_0 G b0_9))
                                · exact Or.inr (fast10 8818448046625 0 1 7 6 8 4 5 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_8 (b8_4 G b4_8) (b4_5 G) b5_10 (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
                              · exact Or.inr (fast10 434672998945 0 1 7 6 8 9 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
                        · rcases e27 G with r2_11|b2_11
                          · exact Or.inl (fast9 92852906952225 0 1 8 10 11 2 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_10 (r10_11 G) (r11_2 G r2_11) r2_9 (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
                          · exact Or.inr (fast10 167560431565345 0 1 7 6 8 9 3 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_8 (b8_9 G) (b9_3 G b3_9) b3_10 (b10_11 G) (b11_2 G b2_11) (b2_0 G b0_2))
                    · rcases e39 G with r4_9|b4_9
                      · rcases e24 G with r2_8|b2_8
                        · rcases e33 G with r3_9|b3_9
                          · exact Or.inl (fast9 148665998591265 0 1 9 3 2 8 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) (r3_2 G) r2_8 r8_10 (r10_11 G) (r11_4 G r4_11) (r4_0 G r0_4))
                          · exact Or.inr (fast10 57692841336865 0 1 11 10 5 3 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_5 G b5_10) (b5_3 G b3_5) b3_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_0 G b0_7))
                        · exact Or.inr (fast10 57211805001505 0 1 11 10 5 3 2 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_5 G b5_10) (b5_3 G b3_5) (b3_2 G) b2_8 (b8_6 G b6_8) (b6_7 G) (b7_0 G b0_7))
                      · exact Or.inr (fast10 434672998945 0 1 7 6 8 9 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
                · exact Or.inr (fast10 132376059484705 0 1 7 6 8 9 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_8 (b8_9 G) b9_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
              · exact Or.inr (fast10 113264000277025 0 1 8 6 7 11 10 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_6 G b6_8) (b6_7 G) b7_11 (b11_10 G) (b10_5 G b5_10) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
          · rcases e10 G with r1_2|b1_2
            · rcases e46 G with r5_10|b5_10
              · rcases e57 G with r8_11|b8_11
                · rcases e31 G with r3_7|b3_7
                  · exact Or.inl (fast9 123799295373840 1 2 3 7 6 4 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) r4_11 (r11_8 G r8_11) (r8_9 G) (r9_1 G r1_9))
                  · rcases e7 G with r0_9|b0_9
                    · rcases e30 G with r3_6|b3_6
                      · exact Or.inl (fast9 123798221636385 0 1 2 3 6 4 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_6 (r6_4 G r4_6) r4_11 (r11_8 G r8_11) (r8_9 G) (r9_0 G r0_9))
                      · rcases e23 G with r2_7|b2_7
                        · exact Or.inl (fast9 123799295361825 0 1 2 7 6 4 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_7 (r7_6 G) (r6_4 G r4_6) r4_11 (r11_8 G r8_11) (r8_9 G) (r9_0 G r0_9))
                        · rcases e14 G with r1_6|b1_6
                          · exact Or.inl (fast9 130395262943265 0 1 6 4 5 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) r5_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_0 G r0_9))
                          · rcases e21 G with r2_5|b2_5
                            · exact Or.inl (fast9 113902537212705 0 1 2 5 4 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_5 (r5_4 G) r4_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                            · exact Or.inr (fast10 94559134185505 0 1 6 7 11 10 3 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_5 (b5_4 G) (b4_0 G b0_4))
                    · exact Or.inr (fast10 111778540437505 0 4 5 3 10 11 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) (b5_3 G b3_5) b3_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) b6_8 (b8_9 G) (b9_0 G b0_9))
                · exact Or.inr (fast10 113272055037985 0 1 7 6 8 11 10 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_8 b8_11 (b11_10 G) (b10_3 G b3_10) b3_5 (b5_4 G) (b4_0 G b0_4))
              · rcases e32 G with r3_8|b3_8
                · exact Or.inl (fast9 111686338425360 1 2 3 8 10 11 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_8 r8_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) r5_9 (r9_1 G r1_9))
                · exact Or.inr (fast10 131960279806465 0 2 3 8 6 7 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_8 (b8_6 G b6_8) (b6_7 G) b7_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
            · rcases e39 G with r4_9|b4_9
              · rcases e59 G with r9_11|b9_11
                · rcases e44 G with r5_8|b5_8
                  · rcases e42 G with r5_6|b5_6
                    · rcases e7 G with r0_9|b0_9
                      · rcases e31 G with r3_7|b3_7
                        · exact Or.inl (fast9 113903405441280 2 3 7 6 4 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) r4_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9))
                        · rcases e14 G with r1_6|b1_6
                          · exact Or.inl (fast9 149078370680865 0 1 6 4 5 8 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) r5_8 r8_10 (r10_11 G) (r11_9 G r9_11) (r9_0 G r0_9))
                          · rcases e53 G with r7_9|b7_9
                            · rcases e47 G with r5_11|b5_11
                              · rcases e8 G with r0_10|b0_10
                                · exact Or.inl (fast9 10137288179745 0 1 9 7 6 4 5 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_7 G r7_9) (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_8 r8_10 (r10_0 G r0_10))
                                · exact Or.inr (fast10 169327058896225 0 4 5 3 2 1 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_1 G b1_2) b1_6 (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
                              · exact Or.inr (fast10 75869140969345 0 4 5 11 10 3 2 1 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) b5_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_1 G b1_2) b1_6 (b6_7 G) (b7_0 G b0_7))
                            · exact Or.inr (fast10 132303833569825 0 1 6 8 9 7 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_8 (b8_9 G) (b9_7 G b7_9) b7_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
                      · exact Or.inr (fast10 111778537161505 0 1 2 3 10 11 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) b6_8 (b8_9 G) (b9_0 G b0_9))
                    · exact Or.inr (fast10 111052697781025 0 1 2 3 10 11 7 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_5 G b5_6) (b5_4 G) (b4_0 G b0_4))
                  · exact Or.inr (fast10 92395074630145 0 2 3 10 11 7 6 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) b6_8 (b8_5 G b5_8) (b5_4 G) (b4_0 G b0_4))
                · exact Or.inr (fast10 111568905847585 0 1 2 3 10 11 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_0 G b0_7))
              · exact Or.inr (fast10 518237078305 0 1 2 3 5 4 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 (b5_4 G) b4_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_0 G b0_7))
    · rcases e9 G with r0_11|b0_11
      · rcases e11 G with r1_3|b1_3
        · rcases e21 G with r2_5|b2_5
          · exact Or.inl (fast9 167568154309665 0 1 3 2 5 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_5 r5_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
          · rcases e28 G with r3_4|b3_4
            · exact Or.inl (fast9 167568154570785 0 1 3 4 5 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_4 (r4_5 G) r5_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
            · exact Or.inr (fast10 111778539454720 2 5 4 3 10 11 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b2_5 (b5_4 G) (b4_3 G b3_4) b3_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) b6_8 (b8_9 G) (b9_2 G b2_9))
        · exact Or.inr (fast10 93013539830305 0 1 3 10 11 7 6 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) b6_8 (b8_9 G) (b9_2 G b2_9) (b2_0 G b0_2))
      · exact Or.inr (fast10 186252129240865 0 1 7 6 8 9 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_10 (b10_11 G) (b11_0 G b0_11))
  · exact Or.inr (fast10 132166428170785 0 1 9 8 6 7 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) b7_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))

theorem b910_434 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (r8_10 : G.red 8 10) (r5_9 : G.red 5 9) (b7_11 : G.blue 7 11) (b1_7 : G.blue 1 7) (b3_10 : G.blue 3 10) (b4_11 : G.blue 4 11) (r5_6 : G.red 5 6) (r1_6 : G.red 1 6) (r4_9 : G.red 4 9) (b0_11 : G.blue 0 11) (r2_5 : G.red 2 5) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e35 G with r3_11|b3_11
  · exact Or.inl (fast9 57608540463360 2 3 11 10 8 9 4 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_4 G r4_9) r4_6 (r6_5 G r5_6) (r5_2 G r2_5))
  · rcases e48 G with r6_8|b6_8
    · rcases e1 G with r0_3|b0_3
      · exact Or.inl (fast9 360835356705 0 1 6 8 9 4 5 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) (r5_2 G r2_5) (r2_3 G) (r3_0 G r0_3))
      · rcases e27 G with r2_11|b2_11
        · rcases e11 G with r1_3|b1_3
          · exact Or.inl (fast9 76373259985680 1 3 2 11 10 8 9 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_4 G r4_9) r4_6 (r6_1 G r1_6))
          · rcases e31 G with r3_7|b3_7
            · exact Or.inl (fast9 167569021804800 2 3 7 6 4 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) r4_9 (r9_8 G) r8_10 (r10_11 G) (r11_2 G r2_11))
            · rcases e53 G with r7_9|b7_9
              · exact Or.inl (fast9 167569560633600 2 5 4 6 7 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_5 (r5_4 G) r4_6 (r6_7 G) r7_9 (r9_8 G) r8_10 (r10_11 G) (r11_2 G r2_11))
              · rcases e44 G with r5_8|b5_8
                · rcases e3 G with r0_5|b0_5
                  · rcases e54 G with r7_10|b7_10
                    · exact Or.inl (fast9 6005498314785 0 1 6 7 10 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_10 (r10_8 G r8_10) (r8_9 G) (r9_4 G r4_9) (r4_5 G) (r5_0 G r0_5))
                    · rcases e29 G with r3_5|b3_5
                      · exact Or.inl (fast9 111067914077985 0 1 6 8 10 11 2 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_8 r8_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) r3_5 (r5_0 G r0_5))
                      · rcases e6 G with r0_8|b0_8
                        · exact Or.inl (fast9 131980105877025 0 1 6 4 5 2 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5) r2_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                        · exact Or.inr (fast10 113913274642465 0 1 3 5 4 11 10 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_5 (b5_4 G) b4_11 (b11_10 G) (b10_7 G b7_10) b7_9 (b9_8 G) (b8_0 G b0_8))
                  · rcases e32 G with r3_8|b3_8
                    · rcases e50 G with r6_10|b6_10
                      · exact Or.inl (fast9 167413654298880 2 3 8 9 4 5 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) r5_6 r6_10 (r10_11 G) (r11_2 G r2_11))
                      · exact Or.inr (fast10 148435523678785 0 2 3 1 7 6 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) (b3_1 G b1_3) b1_7 (b7_6 G) b6_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
                    · exact Or.inr (fast10 148731238899745 0 1 7 9 8 3 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_9 (b9_8 G) (b8_3 G b3_8) b3_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
                · exact Or.inr (fast10 141034653194785 0 1 7 9 8 5 4 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_11 (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
        · rcases e53 G with r7_9|b7_9
          · rcases e11 G with r1_3|b1_3
            · rcases e6 G with r0_8|b0_8
              · exact Or.inl (fast9 588516897825 0 1 3 2 5 6 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_5 r5_6 (r6_4 G r4_6) r4_9 (r9_8 G) (r8_0 G r0_8))
              · rcases e19 G with r1_11|b1_11
                · exact Or.inl (fast9 167155937387280 1 3 2 5 4 6 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_5 (r5_4 G) r4_6 r6_8 r8_10 (r10_11 G) (r11_1 G r1_11))
                · rcases e50 G with r6_10|b6_10
                  · exact Or.inl (fast9 9238630179600 1 3 2 5 4 9 8 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_5 (r5_4 G) r4_9 (r9_8 G) r8_10 (r10_6 G r6_10) (r6_1 G r1_6))
                  · rcases e46 G with r5_10|b5_10
                    · exact Or.inl (fast9 6006666961680 1 3 2 5 10 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_5 r5_10 (r10_8 G r8_10) (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_1 G r1_6))
                    · exact Or.inr (fast10 146235925702945 0 1 7 6 10 5 4 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_10 (b10_5 G b5_10) (b5_4 G) b4_11 (b11_2 G b2_11) (b2_3 G) (b3_0 G b0_3))
            · rcases e3 G with r0_5|b0_5
              · rcases e19 G with r1_11|b1_11
                · exact Or.inl (fast9 57747824443425 0 1 11 10 8 6 7 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_8 G r8_10) (r8_6 G r6_8) (r6_7 G) r7_9 (r9_5 G r5_9) (r5_0 G r0_5))
                · rcases e32 G with r3_8|b3_8
                  · exact Or.inl (fast9 369427249185 0 1 6 4 9 8 3 2 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) r4_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) r2_5 (r5_0 G r0_5))
                  · rcases e18 G with r1_10|b1_10
                    · exact Or.inl (fast9 3798455549985 0 1 10 8 6 7 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_6 G r6_8) (r6_7 G) r7_9 (r9_4 G r4_9) (r4_5 G) (r5_0 G r0_5))
                    · rcases e49 G with r6_9|b6_9
                      · rcases e46 G with r5_10|b5_10
                        · rcases e31 G with r3_7|b3_7
                          · exact Or.inl (fast9 362447665185 0 1 6 8 9 7 3 2 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_8 (r8_9 G) (r9_7 G r7_9) (r7_3 G r3_7) (r3_2 G) r2_5 (r5_0 G r0_5))
                          · rcases e7 G with r0_9|b0_9
                            · rcases e28 G with r3_4|b3_4
                              · exact Or.inl (fast9 344731318305 0 1 6 7 9 4 3 2 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_9 (r9_4 G r4_9) (r4_3 G r3_4) (r3_2 G) r2_5 (r5_0 G r0_5))
                              · rcases e47 G with r5_11|b5_11
                                · exact Or.inl (fast9 113902588526625 0 1 6 4 5 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) r5_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                                · rcases e52 G with r7_8|b7_8
                                  · exact Or.inl (fast9 7238151831585 0 1 6 7 8 10 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_8 r8_10 (r10_5 G r5_10) (r5_4 G) r4_9 (r9_0 G r0_9))
                                  · rcases e59 G with r9_11|b9_11
                                    · exact Or.inl (fast9 111548950904865 0 1 6 8 10 11 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_8 r8_10 (r10_11 G) (r11_9 G r9_11) (r9_4 G r4_9) (r4_5 G) (r5_0 G r0_5))
                                    · exact Or.inr (fast10 105914706729505 0 1 7 8 9 11 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_8 (b8_9 G) b9_11 (b11_5 G b5_11) (b5_4 G) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
                            · rcases e44 G with r5_8|b5_8
                              · rcases e22 G with r2_6|b2_6
                                · rcases e28 G with r3_4|b3_4
                                  · exact Or.inl (fast9 515456259105 0 1 6 2 3 4 9 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) (r2_3 G) r3_4 r4_9 (r9_8 G) (r8_5 G r5_8) (r5_0 G r0_5))
                                  · rcases e51 G with r6_11|b6_11
                                    · exact Or.inl (fast9 76373168750625 0 1 6 11 10 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_4 G r4_9) (r4_5 G) (r5_0 G r0_5))
                                    · rcases e47 G with r5_11|b5_11
                                      · exact Or.inl (fast9 148803496968225 0 1 6 4 9 8 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) r4_9 (r9_8 G) r8_10 (r10_11 G) (r11_5 G r5_11) (r5_0 G r0_5))
                                      · exact Or.inr (fast10 88687658893345 0 1 7 6 11 5 4 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_11 (b11_5 G b5_11) (b5_4 G) (b4_3 G b3_4) b3_8 (b8_9 G) (b9_0 G b0_9))
                                · exact Or.inr (fast10 113976419583265 0 1 7 6 2 11 10 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_2 G b2_6) b2_11 (b11_10 G) (b10_3 G b3_10) b3_8 (b8_9 G) (b9_0 G b0_9))
                              · exact Or.inr (fast10 106279779910945 0 1 7 3 2 11 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_3 G b3_7) (b3_2 G) b2_11 (b11_4 G b4_11) (b4_5 G) b5_8 (b8_9 G) (b9_0 G b0_9))
                        · rcases e30 G with r3_6|b3_6
                          · rcases e59 G with r9_11|b9_11
                            · exact Or.inl (fast9 111548950904865 0 1 6 8 10 11 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_8 r8_10 (r10_11 G) (r11_9 G r9_11) (r9_4 G r4_9) (r4_5 G) (r5_0 G r0_5))
                            · exact Or.inr (fast10 109367051786785 0 1 10 5 4 11 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_5 G b5_10) (b5_4 G) b4_11 (b11_9 G b9_11) (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                          · exact Or.inr (fast10 108853668977185 0 1 10 5 4 11 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_5 G b5_10) (b5_4 G) b4_11 (b11_7 G b7_11) (b7_6 G) (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
                      · exact Or.inr (fast10 167496007055905 0 1 7 6 9 8 3 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_9 (b9_8 G) (b8_3 G b3_8) b3_10 (b10_11 G) (b11_2 G b2_11) (b2_0 G b0_2))
              · rcases e50 G with r6_10|b6_10
                · rcases e32 G with r3_8|b3_8
                  · exact Or.inl (fast9 4893672218880 2 3 8 10 6 7 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 r8_10 (r10_6 G r6_10) (r6_7 G) r7_9 (r9_4 G r4_9) (r4_5 G) (r5_2 G r2_5))
                  · rcases e49 G with r6_9|b6_9
                    · rcases e30 G with r3_6|b3_6
                      · rcases e38 G with r4_8|b4_8
                        · rcases e19 G with r1_11|b1_11
                          · exact Or.inl (fast9 167155871396880 1 6 3 2 5 4 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 (r6_3 G r3_6) (r3_2 G) r2_5 (r5_4 G) r4_8 r8_10 (r10_11 G) (r11_1 G r1_11))
                          · rcases e58 G with r9_10|b9_10
                            · exact Or.inl (fast9 6971865964800 2 3 6 7 9 10 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_7 G) r7_9 r9_10 (r10_8 G r8_10) (r8_4 G r4_8) (r4_5 G) (r5_2 G r2_5))
                            · rcases e37 G with r4_7|b4_7
                              · exact Or.inl (fast9 4833777557760 2 3 6 10 8 9 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 r6_10 (r10_8 G r8_10) (r8_9 G) (r9_7 G r7_9) (r7_4 G r4_7) (r4_5 G) (r5_2 G r2_5))
                              · exact Or.inr (fast10 130105307901985 0 1 3 8 9 10 11 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_8 (b8_9 G) b9_10 (b10_11 G) (b11_7 G b7_11) (b7_4 G b4_7) (b4_5 G) (b5_0 G b0_5))
                        · rcases e51 G with r6_11|b6_11
                          · exact Or.inl (fast9 76373168759040 2 3 6 11 10 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 r6_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_4 G r4_9) (r4_5 G) (r5_2 G r2_5))
                          · exact Or.inr (fast10 87996173481505 0 1 7 6 11 2 3 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_11 (b11_2 G b2_11) (b2_3 G) b3_8 (b8_4 G b4_8) (b4_5 G) (b5_0 G b0_5))
                      · rcases e26 G with r2_10|b2_10
                        · rcases e59 G with r9_11|b9_11
                          · rcases e31 G with r3_7|b3_7
                            · exact Or.inl (fast9 10411879768320 2 3 7 6 4 5 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_9 (r9_8 G) r8_10 (r10_2 G r2_10))
                            · rcases e38 G with r4_8|b4_8
                              · exact Or.inl (fast9 151133006004480 2 5 4 8 6 7 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_5 (r5_4 G) r4_8 (r8_6 G r6_8) (r6_7 G) r7_9 r9_11 (r11_10 G) (r10_2 G r2_10))
                              · rcases e7 G with r0_9|b0_9
                                · exact Or.inl (fast9 8349472261665 0 1 6 4 5 2 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5) r2_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                                · exact Or.inr (fast10 123872024745505 0 1 7 6 3 2 11 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_11 (b11_4 G b4_11) b4_8 (b8_9 G) (b9_0 G b0_9))
                          · exact Or.inr (fast10 141245178007585 0 1 7 6 3 8 9 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_3 G b3_6) b3_8 (b8_9 G) b9_11 (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
                        · exact Or.inr (fast10 148434953262625 0 1 7 6 3 2 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
                    · exact Or.inr (fast10 141100256407585 0 1 3 8 9 6 7 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) b7_11 (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
                · exact Or.inr (fast10 146235930011425 0 1 7 6 10 3 2 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_10 (b10_3 G b3_10) (b3_2 G) b2_11 (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
          · rcases e44 G with r5_8|b5_8
            · rcases e3 G with r0_5|b0_5
              · rcases e16 G with r1_8|b1_8
                · rcases e31 G with r3_7|b3_7
                  · exact Or.inl (fast9 589256148240 1 6 7 3 2 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_5 (r5_4 G) r4_9 (r9_8 G) (r8_1 G r1_8))
                  · rcases e54 G with r7_10|b7_10
                    · exact Or.inl (fast9 6005498314785 0 1 6 7 10 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_10 (r10_8 G r8_10) (r8_9 G) (r9_4 G r4_9) (r4_5 G) (r5_0 G r0_5))
                    · rcases e38 G with r4_8|b4_8
                      · rcases e23 G with r2_7|b2_7
                        · exact Or.inl (fast9 289752287265 0 1 8 9 4 6 7 2 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_4 G r4_9) r4_6 (r6_7 G) (r7_2 G r2_7) r2_5 (r5_0 G r0_5))
                        · rcases e51 G with r6_11|b6_11
                          · exact Or.inl (fast9 76373168750625 0 1 6 11 10 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_4 G r4_9) (r4_5 G) (r5_0 G r0_5))
                          · rcases e32 G with r3_8|b3_8
                            · exact Or.inl (fast9 369427249185 0 1 6 4 9 8 3 2 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) r4_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) r2_5 (r5_0 G r0_5))
                            · rcases e13 G with r1_5|b1_5
                              · rcases e18 G with r1_10|b1_10
                                · rcases e59 G with r9_11|b9_11
                                  · exact Or.inl (fast9 111548950904865 0 1 6 8 10 11 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_8 r8_10 (r10_11 G) (r11_9 G r9_11) (r9_4 G r4_9) (r4_5 G) (r5_0 G r0_5))
                                  · rcases e43 G with r5_7|b5_7
                                    · exact Or.inl (fast9 3661586890785 0 1 10 8 9 4 6 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_9 G) (r9_4 G r4_9) r4_6 (r6_7 G) (r7_5 G r5_7) (r5_0 G r0_5))
                                    · exact Or.inr (fast10 106069322209825 0 1 7 5 4 11 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_5 G b5_7) (b5_4 G) b4_11 (b11_9 G b9_11) (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                                · exact Or.inr (fast10 74184369674785 0 1 10 11 6 7 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) b7_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                              · exact Or.inr (fast10 88551323901985 0 1 5 4 11 6 7 9 8 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_6 G b6_11) (b6_7 G) b7_9 (b9_8 G) (b8_3 G b3_8) (b3_0 G b0_3))
                      · exact Or.inr (fast10 132238553815585 0 1 7 9 8 4 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_9 (b9_8 G) (b8_4 G b4_8) b4_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
                · rcases e30 G with r3_6|b3_6
                  · rcases e50 G with r6_10|b6_10
                    · rcases e19 G with r1_11|b1_11
                      · exact Or.inl (fast9 57690094436385 0 1 11 10 6 4 9 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_6 G r6_10) (r6_4 G r4_6) r4_9 (r9_8 G) (r8_5 G r5_8) (r5_0 G r0_5))
                      · rcases e37 G with r4_7|b4_7
                        · rcases e10 G with r1_2|b1_2
                          · exact Or.inl (fast9 515489809185 0 1 2 3 6 4 9 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_6 (r6_4 G r4_6) r4_9 (r9_8 G) (r8_5 G r5_8) (r5_0 G r0_5))
                          · rcases e11 G with r1_3|b1_3
                            · exact Or.inl (fast9 516815204385 0 1 3 6 7 4 9 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_6 (r6_7 G) (r7_4 G r4_7) r4_9 (r9_8 G) (r8_5 G r5_8) (r5_0 G r0_5))
                            · rcases e51 G with r6_11|b6_11
                              · exact Or.inl (fast9 76373168750625 0 1 6 11 10 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_4 G r4_9) (r4_5 G) (r5_0 G r0_5))
                              · exact Or.inr (fast10 132230601021985 0 1 8 9 7 6 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) b6_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
                        · exact Or.inr (fast10 132230500751905 0 1 8 9 7 4 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_7 G b7_9) (b7_4 G b4_7) b4_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
                    · exact Or.inr (fast10 183907647523105 0 1 8 9 7 6 10 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) b6_10 (b10_3 G b3_10) (b3_2 G) b2_11 (b11_0 G b0_11))
                  · exact Or.inr (fast10 167414973102625 0 1 8 9 7 6 3 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_3 G b3_6) b3_10 (b10_11 G) (b11_2 G b2_11) (b2_0 G b0_2))
              · rcases e32 G with r3_8|b3_8
                · rcases e50 G with r6_10|b6_10
                  · rcases e22 G with r2_6|b2_6
                    · rcases e59 G with r9_11|b9_11
                      · exact Or.inl (fast9 132366752620800 2 3 8 5 4 9 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_5 G r5_8) (r5_4 G) r4_9 r9_11 (r11_10 G) (r10_6 G r6_10) (r6_2 G r2_6))
                      · rcases e19 G with r1_11|b1_11
                        · exact Or.inl (fast9 167568187130640 1 6 2 5 4 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 (r6_2 G r2_6) r2_5 (r5_4 G) r4_9 (r9_8 G) r8_10 (r10_11 G) (r11_1 G r1_11))
                        · rcases e38 G with r4_8|b4_8
                          · rcases e20 G with r2_4|b2_4
                            · rcases e8 G with r0_10|b0_10
                              · exact Or.inl (fast9 10411057677345 0 1 6 2 4 5 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) r2_4 (r4_5 G) r5_9 (r9_8 G) r8_10 (r10_0 G r0_10))
                              · rcases e7 G with r0_9|b0_9
                                · exact Or.inl (fast9 644304294945 0 1 6 2 3 8 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) (r2_3 G) r3_8 (r8_4 G r4_8) (r4_5 G) r5_9 (r9_0 G r0_9))
                                · rcases e43 G with r5_7|b5_7
                                  · rcases e5 G with r0_7|b0_7
                                    · exact Or.inl (fast9 28244923425 0 1 6 2 3 8 4 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) (r2_3 G) r3_8 (r8_4 G r4_8) (r4_5 G) r5_7 (r7_0 G r0_7))
                                    · rcases e2 G with r0_4|b0_4
                                      · exact Or.inl (fast9 506865472545 0 1 6 2 3 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) (r2_3 G) r3_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
                                      · rcases e29 G with r3_5|b3_5
                                        · exact Or.inl (fast9 7178051723520 2 3 5 7 6 10 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 r5_7 (r7_6 G) r6_10 (r10_8 G r8_10) (r8_9 G) (r9_4 G r4_9) (r4_2 G r2_4))
                                        · rcases e57 G with r8_11|b8_11
                                          · exact Or.inl (fast9 75881175916800 2 3 8 11 10 6 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 r8_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_5 G r5_7) (r5_4 G) (r4_2 G r2_4))
                                          · exact Or.inr (fast10 105850284443425 0 1 7 9 8 11 2 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_9 (b9_8 G) b8_11 (b11_2 G b2_11) (b2_3 G) b3_5 (b5_4 G) (b4_0 G b0_4))
                                  · rcases e24 G with r2_8|b2_8
                                    · rcases e6 G with r0_8|b0_8
                                      · rcases e11 G with r1_3|b1_3
                                        · exact Or.inl (fast9 8834871800865 0 1 3 2 4 5 6 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_4 (r4_5 G) r5_6 r6_10 (r10_8 G r8_10) (r8_0 G r0_8))
                                        · rcases e25 G with r2_9|b2_9
                                          · exact Or.inl (fast9 451027437345 0 1 6 4 5 9 2 3 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) r5_9 (r9_2 G r2_9) (r2_3 G) r3_8 (r8_0 G r0_8))
                                          · exact Or.inr (fast10 169670006551585 0 1 3 2 9 7 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_9 (b9_7 G b7_9) (b7_5 G b5_7) (b5_4 G) b4_11 (b11_10 G) (b10_0 G b0_10))
                                      · exact Or.inr (fast10 93022556926465 0 2 3 10 11 4 5 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_7 b7_9 (b9_8 G) (b8_0 G b0_8))
                                    · exact Or.inr (fast10 106279775598625 0 1 7 5 4 11 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_5 G b5_7) (b5_4 G) b4_11 (b11_3 G b3_11) (b3_2 G) b2_8 (b8_9 G) (b9_0 G b0_9))
                            · exact Or.inr (fast10 94833694308385 0 1 7 9 11 10 3 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_9 b9_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_4 (b4_5 G) (b5_0 G b0_5))
                          · exact Or.inr (fast10 132238553815585 0 1 7 9 8 4 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_9 (b9_8 G) (b8_4 G b4_8) b4_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
                    · exact Or.inr (fast10 148434953266465 0 1 7 6 2 3 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
                  · exact Or.inr (fast10 146235930011425 0 1 7 6 10 3 2 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_10 (b10_3 G b3_10) (b3_2 G) b2_11 (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
                · exact Or.inr (fast10 141034657507105 0 1 7 9 8 3 2 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_11 (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
            · exact Or.inr (fast10 141034653198625 0 1 7 9 8 5 4 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_11 (b11_2 G b2_11) (b2_3 G) (b3_0 G b0_3))
    · rcases e33 G with r3_9|b3_9
      · rcases e38 G with r4_8|b4_8
        · rcases e17 G with r1_9|b1_9
          · rcases e1 G with r0_3|b0_3
            · exact Or.inl (fast9 433849669665 0 1 6 4 8 9 5 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) r4_8 (r8_9 G) (r9_5 G r5_9) (r5_2 G r2_5) (r2_3 G) (r3_0 G r0_3))
            · rcases e27 G with r2_11|b2_11
              · exact Or.inl (fast9 113902570636560 1 6 4 5 2 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5) r2_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_1 G r1_9))
              · rcases e58 G with r9_10|b9_10
                · rcases e8 G with r0_10|b0_10
                  · exact Or.inl (fast9 10445416330785 0 1 6 4 5 2 3 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_9 r9_10 (r10_0 G r0_10))
                  · rcases e59 G with r9_11|b9_11
                    · rcases e44 G with r5_8|b5_8
                      · rcases e5 G with r0_7|b0_7
                        · exact Or.inl (fast9 208715334945 0 1 9 3 2 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) (r3_2 G) r2_5 (r5_4 G) r4_6 (r6_7 G) (r7_0 G r0_7))
                        · rcases e25 G with r2_9|b2_9
                          · rcases e31 G with r3_7|b3_7
                            · exact Or.inl (fast9 653680657680 1 6 7 3 2 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_5 (r5_4 G) r4_8 (r8_9 G) (r9_1 G r1_9))
                            · rcases e23 G with r2_7|b2_7
                              · exact Or.inl (fast9 4628237656320 2 3 9 10 8 4 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 r9_10 (r10_8 G r8_10) (r8_4 G r4_8) (r4_5 G) r5_6 (r6_7 G) (r7_2 G r2_7))
                              · rcases e7 G with r0_9|b0_9
                                · exact Or.inl (fast9 149078370680865 0 1 6 4 5 8 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) r5_8 r8_10 (r10_11 G) (r11_9 G r9_11) (r9_0 G r0_9))
                                · rcases e18 G with r1_10|b1_10
                                  · exact Or.inl (fast9 10411038696720 1 6 4 5 2 3 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_9 (r9_8 G) r8_10 (r10_1 G r1_10))
                                  · exact Or.inr (fast10 109579513906465 0 1 10 3 2 11 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_3 G b3_10) (b3_2 G) b2_11 (b11_7 G b7_11) (b7_6 G) b6_8 (b8_9 G) (b9_0 G b0_9))
                          · exact Or.inr (fast10 186252129240865 0 1 7 6 8 9 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_10 (b10_11 G) (b11_0 G b0_11))
                      · exact Or.inr (fast10 140759842400545 0 1 7 6 8 5 4 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_8 (b8_5 G b5_8) (b5_4 G) b4_11 (b11_2 G b2_11) (b2_3 G) (b3_0 G b0_3))
                    · exact Or.inr (fast10 134575082739745 0 1 7 6 8 9 11 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_8 (b8_9 G) b9_11 (b11_2 G b2_11) (b2_3 G) b3_10 (b10_0 G b0_10))
                · exact Or.inr (fast10 184053105985825 0 1 7 6 8 9 10 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_8 (b8_9 G) b9_10 (b10_3 G b3_10) (b3_2 G) b2_11 (b11_0 G b0_11))
          · exact Or.inr (fast10 132166428170785 0 1 9 8 6 7 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) b7_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
        · exact Or.inr (fast10 131963743017505 0 1 7 6 8 4 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_8 (b8_4 G b4_8) b4_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
      · rcases e26 G with r2_10|b2_10
        · rcases e3 G with r0_5|b0_5
          · rcases e18 G with r1_10|b1_10
            · rcases e43 G with r5_7|b5_7
              · exact Or.inl (fast9 3661586890785 0 1 10 8 9 4 6 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_9 G) (r9_4 G r4_9) r4_6 (r6_7 G) (r7_5 G r5_7) (r5_0 G r0_5))
              · exact Or.inr (fast10 176220201890305 0 2 3 9 8 6 7 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_11 (b11_0 G b0_11))
            · exact Or.inr (fast10 74248542525985 0 1 10 11 7 6 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) b6_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
          · exact Or.inr (fast10 141172163571745 0 1 7 6 8 9 3 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_8 (b8_9 G) (b9_3 G b3_9) b3_11 (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
        · exact Or.inr (fast10 186252129237025 0 1 7 6 8 9 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_10 (b10_11 G) (b11_0 G b0_11))

theorem b910_435 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (r8_10 : G.red 8 10) (r5_9 : G.red 5 9) (b7_11 : G.blue 7 11) (b1_7 : G.blue 1 7) (b3_10 : G.blue 3 10) (b4_11 : G.blue 4 11) (r5_6 : G.red 5 6) (r1_6 : G.red 1 6) (r4_9 : G.red 4 9) (b0_11 : G.blue 0 11) (b2_5 : G.blue 2 5) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e30 G with r3_6|b3_6
  · rcases e27 G with r2_11|b2_11
    · exact Or.inl (fast9 167568204898560 2 3 6 4 5 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_4 G r4_6) (r4_5 G) r5_9 (r9_8 G) r8_10 (r10_11 G) (r11_2 G r2_11))
    · rcases e32 G with r3_8|b3_8
      · rcases e50 G with r6_10|b6_10
        · rcases e10 G with r1_2|b1_2
          · rcases e19 G with r1_11|b1_11
            · exact Or.inl (fast9 167568216502800 1 2 3 6 4 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_6 (r6_4 G r4_6) r4_9 (r9_8 G) r8_10 (r10_11 G) (r11_1 G r1_11))
            · rcases e2 G with r0_4|b0_4
              · exact Or.inl (fast9 7176974844705 0 1 2 3 6 10 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_6 r6_10 (r10_8 G r8_10) (r8_9 G) (r9_4 G r4_9) (r4_0 G r0_4))
              · rcases e33 G with r3_9|b3_9
                · rcases e8 G with r0_10|b0_10
                  · exact Or.inl (fast9 10411085021985 0 1 2 3 6 4 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_6 (r6_4 G r4_6) r4_9 (r9_8 G) r8_10 (r10_0 G r0_10))
                  · rcases e51 G with r6_11|b6_11
                    · rcases e3 G with r0_5|b0_5
                      · exact Or.inl (fast9 7176983692065 0 1 2 3 6 10 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_6 r6_10 (r10_8 G r8_10) (r8_9 G) (r9_5 G r5_9) (r5_0 G r0_5))
                      · rcases e38 G with r4_8|b4_8
                        · rcases e18 G with r1_10|b1_10
                          · exact Or.inl (fast9 10411074466320 1 2 3 6 4 5 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_6 (r6_4 G r4_6) (r4_5 G) r5_9 (r9_8 G) r8_10 (r10_1 G r1_10))
                          · rcases e4 G with r0_6|b0_6
                            · exact Or.inl (fast9 433951556385 0 1 2 3 8 9 4 5 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) r5_6 (r6_0 G r0_6))
                            · exact Or.inr (fast10 144038613697825 0 1 10 3 2 5 4 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_3 G b3_10) (b3_2 G) b2_5 (b5_4 G) b4_11 (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                        · rcases e25 G with r2_9|b2_9
                          · exact Or.inl (fast9 92990446444800 2 3 8 10 11 6 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 r8_10 (r10_11 G) (r11_6 G r6_11) (r6_4 G r4_6) (r4_5 G) r5_9 (r9_2 G r2_9))
                          · exact Or.inr (fast10 76455518824225 0 1 7 11 10 3 2 9 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_9 (b9_8 G) (b8_4 G b4_8) (b4_0 G b0_4))
                    · exact Or.inr (fast10 98956926687265 0 1 7 6 11 4 5 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_11 (b11_4 G b4_11) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_10 (b10_0 G b0_10))
                · rcases e6 G with r0_8|b0_8
                  · exact Or.inl (fast9 588502156065 0 1 2 3 6 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_6 (r6_4 G r4_6) (r4_5 G) r5_9 (r9_8 G) (r8_0 G r0_8))
                  · exact Or.inr (fast10 71030981101345 0 1 7 11 4 5 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_11 (b11_4 G b4_11) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_9 (b9_8 G) (b8_0 G b0_8))
          · rcases e6 G with r0_8|b0_8
            · rcases e19 G with r1_11|b1_11
              · exact Or.inl (fast9 57763106783265 0 1 11 10 6 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_6 G r6_10) (r6_4 G r4_6) (r4_5 G) r5_9 (r9_8 G) (r8_0 G r0_8))
              · rcases e25 G with r2_9|b2_9
                · exact Or.inl (fast9 451027437345 0 1 6 4 5 9 2 3 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) r5_9 (r9_2 G r2_9) (r2_3 G) r3_8 (r8_0 G r0_8))
                · rcases e43 G with r5_7|b5_7
                  · rcases e35 G with r3_11|b3_11
                    · exact Or.inl (fast9 167568992440320 3 6 7 5 4 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_6 (r6_7 G) (r7_5 G r5_7) (r5_4 G) r4_9 (r9_8 G) r8_10 (r10_11 G) (r11_3 G r3_11))
                    · rcases e59 G with r9_11|b9_11
                      · exact Or.inl (fast9 132392422735905 0 1 6 4 5 9 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) r5_9 r9_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                      · rcases e2 G with r0_4|b0_4
                        · rcases e26 G with r2_10|b2_10
                          · exact Or.inl (fast9 7176941290785 0 1 6 3 2 10 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_3 G r3_6) (r3_2 G) r2_10 (r10_8 G r8_10) (r8_9 G) (r9_4 G r4_9) (r4_0 G r0_4))
                          · rcases e11 G with r1_3|b1_3
                            · exact Or.inl (fast9 589826568225 0 1 3 6 7 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_6 (r6_7 G) (r7_5 G r5_7) (r5_4 G) r4_9 (r9_8 G) (r8_0 G r0_8))
                            · rcases e48 G with r6_8|b6_8
                              · rcases e23 G with r2_7|b2_7
                                · exact Or.inl (fast9 590078821665 0 1 6 3 2 7 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_3 G r3_6) (r3_2 G) r2_7 (r7_5 G r5_7) r5_9 (r9_8 G) (r8_0 G r0_8))
                                · rcases e53 G with r7_9|b7_9
                                  · exact Or.inl (fast9 435730071585 0 1 6 3 8 9 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_3 G r3_6) r3_8 (r8_9 G) (r9_7 G r7_9) (r7_5 G r5_7) (r5_4 G) (r4_0 G r0_4))
                                  · rcases e38 G with r4_8|b4_8
                                    · rcases e44 G with r5_8|b5_8
                                      · rcases e57 G with r8_11|b8_11
                                        · exact Or.inl (fast9 92865842184225 0 1 6 10 11 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
                                        · rcases e13 G with r1_5|b1_5
                                          · exact Or.inl (fast9 580981973025 0 1 5 7 6 3 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_7 (r7_6 G) (r6_3 G r3_6) r3_8 (r8_9 G) (r9_4 G r4_9) (r4_0 G r0_4))
                                          · rcases e4 G with r0_6|b0_6
                                            · rcases e22 G with r2_6|b2_6
                                              · exact Or.inl (fast9 506865472545 0 1 6 2 3 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) (r2_3 G) r3_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
                                              · exact Or.inr (fast10 92868081367585 0 1 3 10 11 8 9 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_2 G b2_6) (b2_0 G b0_2))
                                            · exact Or.inr (fast10 111633078698785 0 1 2 3 10 11 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_0 G b0_6))
                                      · exact Or.inr (fast10 176365593244705 0 1 3 2 7 9 8 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_7 b7_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_11 (b11_0 G b0_11))
                                    · exact Or.inr (fast10 176504102597665 0 1 3 2 5 4 8 9 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_5 (b5_4 G) b4_8 (b8_9 G) (b9_7 G b7_9) b7_11 (b11_0 G b0_11))
                              · exact Or.inr (fast10 93013539830305 0 1 3 10 11 7 6 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) b6_8 (b8_9 G) (b9_2 G b2_9) (b2_0 G b0_2))
                        · rcases e48 G with r6_8|b6_8
                          · rcases e53 G with r7_9|b7_9
                            · rcases e26 G with r2_10|b2_10
                              · exact Or.inl (fast9 10412667183360 2 3 6 4 5 7 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_4 G r4_6) (r4_5 G) r5_7 r7_9 (r9_8 G) r8_10 (r10_2 G r2_10))
                              · rcases e29 G with r3_5|b3_5
                                · exact Or.inl (fast9 383383928865 0 1 6 7 9 4 5 3 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_9 (r9_4 G r4_9) (r4_5 G) (r5_3 G r3_5) r3_8 (r8_0 G r0_8))
                                · rcases e22 G with r2_6|b2_6
                                  · rcases e51 G with r6_11|b6_11
                                    · rcases e16 G with r1_8|b1_8
                                      · rcases e20 G with r2_4|b2_4
                                        · exact Or.inl (fast9 590346519585 0 1 6 2 4 5 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) r2_4 (r4_5 G) r5_7 r7_9 (r9_8 G) (r8_0 G r0_8))
                                        · rcases e12 G with r1_4|b1_4
                                          · exact Or.inl (fast9 40101971745 0 1 4 5 7 6 2 3 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_7 (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_8 (r8_0 G r0_8))
                                          · rcases e7 G with r0_9|b0_9
                                            · exact Or.inl (fast9 631469720865 0 1 8 3 2 6 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_3 G r3_8) (r3_2 G) r2_6 (r6_4 G r4_6) (r4_5 G) r5_9 (r9_0 G r0_9))
                                            · rcases e54 G with r7_10|b7_10
                                              · exact Or.inl (fast9 4987856289825 0 1 6 10 7 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_10 (r10_7 G r7_10) (r7_5 G r5_7) (r5_4 G) r4_9 (r9_8 G) (r8_0 G r0_8))
                                              · exact Or.inr (fast10 93046984575265 0 1 7 10 11 4 5 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_9 (b9_0 G b0_9))
                                      · exact Or.inr (fast10 130030145013025 0 1 8 9 2 10 11 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_2 G b2_9) b2_10 (b10_11 G) (b11_3 G b3_11) b3_5 (b5_4 G) (b4_0 G b0_4))
                                    · exact Or.inr (fast10 88374129624865 0 1 7 6 11 9 2 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_11 (b11_9 G b9_11) (b9_2 G b2_9) (b2_3 G) b3_5 (b5_4 G) (b4_0 G b0_4))
                                  · exact Or.inr (fast10 113251117073185 0 1 2 6 7 11 10 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_6 (b6_7 G) b7_11 (b11_10 G) (b10_3 G b3_10) b3_5 (b5_4 G) (b4_0 G b0_4))
                            · exact Or.inr (fast10 94833693325345 0 1 7 9 11 10 3 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_9 b9_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_5 (b5_4 G) (b4_0 G b0_4))
                          · exact Or.inr (fast10 186252129240865 0 1 7 6 8 9 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_10 (b10_11 G) (b11_0 G b0_11))
                  · rcases e48 G with r6_8|b6_8
                    · rcases e7 G with r0_9|b0_9
                      · rcases e16 G with r1_8|b1_8
                        · rcases e20 G with r2_4|b2_4
                          · exact Or.inl (fast9 588468602145 0 1 6 3 2 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_3 G r3_6) (r3_2 G) r2_4 (r4_5 G) r5_9 (r9_8 G) (r8_0 G r0_8))
                          · rcases e47 G with r5_11|b5_11
                            · exact Or.inl (fast9 113902588526625 0 1 6 4 5 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) r5_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                            · rcases e38 G with r4_8|b4_8
                              · rcases e23 G with r2_7|b2_7
                                · exact Or.inl (fast9 649664685345 0 1 6 7 2 3 8 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_8 (r8_4 G r4_8) r4_9 (r9_0 G r0_9))
                                · rcases e57 G with r8_11|b8_11
                                  · exact Or.inl (fast9 93003281006625 0 1 6 10 11 8 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_10 (r10_11 G) (r11_8 G r8_11) (r8_4 G r4_8) (r4_5 G) r5_9 (r9_0 G r0_9))
                                  · rcases e40 G with r4_10|b4_10
                                    · rcases e35 G with r3_11|b3_11
                                      · exact Or.inl (fast9 95176534474785 0 1 6 3 11 10 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_3 G r3_6) r3_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) r5_9 (r9_0 G r0_9))
                                      · rcases e26 G with r2_10|b2_10
                                        · exact Or.inl (fast9 7215604253985 0 1 6 3 2 10 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_3 G r3_6) (r3_2 G) r2_10 (r10_4 G r4_10) (r4_5 G) r5_9 (r9_0 G r0_9))
                                        · rcases e53 G with r7_9|b7_9
                                          · exact Or.inl (fast9 9179475935265 0 1 6 7 9 5 4 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_9 (r9_5 G r5_9) (r5_4 G) r4_10 (r10_8 G r8_10) (r8_0 G r0_8))
                                          · rcases e1 G with r0_3|b0_3
                                            · exact Or.inl (fast9 4913499574305 0 1 6 10 4 5 9 8 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_10 (r10_4 G r4_10) (r4_5 G) r5_9 (r9_8 G) (r8_3 G r3_8) (r3_0 G r0_3))
                                            · exact Or.inr (fast10 106133746723105 0 1 7 5 4 11 8 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_5 G b5_7) (b5_4 G) b4_11 (b11_8 G b8_11) (b8_9 G) (b9_2 G b2_9) (b2_3 G) (b3_0 G b0_3))
                                    · exact Or.inr (fast10 130396016937505 0 1 7 5 4 10 11 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_5 G b5_7) (b5_4 G) b4_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_2 G b2_9) (b2_0 G b0_2))
                              · exact Or.inr (fast10 186251797104400 1 7 5 4 8 9 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_5 G b5_7) (b5_4 G) b4_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_10 (b10_11 G) (b11_1 G b1_11))
                        · exact Or.inr (fast10 95219965261840 1 7 5 4 11 10 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_5 G b5_7) (b5_4 G) b4_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_9 (b9_8 G) (b8_1 G b1_8))
                      · exact Or.inr (fast10 113937702291745 0 1 7 5 4 11 10 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_5 G b5_7) (b5_4 G) b4_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_9 (b9_0 G b0_9))
                    · exact Or.inr (fast10 176220201878305 0 1 2 9 8 6 7 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_11 (b11_0 G b0_11))
            · rcases e37 G with r4_7|b4_7
              · rcases e33 G with r3_9|b3_9
                · rcases e19 G with r1_11|b1_11
                  · exact Or.inl (fast9 167568993419280 1 6 7 4 5 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 (r6_7 G) (r7_4 G r4_7) (r4_5 G) r5_9 (r9_8 G) r8_10 (r10_11 G) (r11_1 G r1_11))
                  · rcases e23 G with r2_7|b2_7
                    · exact Or.inl (fast9 4834312331520 2 3 6 10 8 9 5 4 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 r6_10 (r10_8 G r8_10) (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_7 (r7_2 G r2_7))
                    · rcases e49 G with r6_9|b6_9
                      · rcases e44 G with r5_8|b5_8
                        · rcases e26 G with r2_10|b2_10
                          · exact Or.inl (fast9 10412131426560 2 3 6 7 4 5 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_7 G) (r7_4 G r4_7) (r4_5 G) r5_9 (r9_8 G) r8_10 (r10_2 G r2_10))
                          · rcases e35 G with r3_11|b3_11
                            · exact Or.inl (fast9 167568993423360 3 6 7 4 5 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_6 (r6_7 G) (r7_4 G r4_7) (r4_5 G) r5_9 (r9_8 G) r8_10 (r10_11 G) (r11_3 G r3_11))
                            · rcases e59 G with r9_11|b9_11
                              · exact Or.inl (fast9 149079159214080 3 6 7 4 5 8 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_6 (r6_7 G) (r7_4 G r4_7) (r4_5 G) r5_8 r8_10 (r10_11 G) (r11_9 G r9_11) (r9_3 G r3_9))
                              · rcases e22 G with r2_6|b2_6
                                · rcases e58 G with r9_10|b9_10
                                  · exact Or.inl (fast9 4756834033920 2 3 8 10 9 5 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 r8_10 (r10_9 G r9_10) (r9_5 G r5_9) (r5_4 G) r4_7 (r7_6 G) (r6_2 G r2_6))
                                  · exact Or.inr (fast10 132603631240225 0 1 7 2 5 4 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_2 G b2_7) b2_5 (b5_4 G) b4_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_0 G b0_8))
                                · exact Or.inr (fast10 149096367154465 0 1 7 6 2 3 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_0 G b0_8))
                        · exact Or.inr (fast10 129786137039905 0 1 7 2 3 10 11 4 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_2 G b2_7) (b2_3 G) b3_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_8 (b8_0 G b0_8))
                      · exact Or.inr (fast10 111714112652065 0 1 2 3 10 11 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) b6_9 (b9_8 G) (b8_0 G b0_8))
                · exact Or.inr (fast10 113911127180065 0 1 2 5 4 11 10 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_5 (b5_4 G) b4_11 (b11_10 G) (b10_3 G b3_10) b3_9 (b9_8 G) (b8_0 G b0_8))
              · rcases e59 G with r9_11|b9_11
                · rcases e25 G with r2_9|b2_9
                  · rcases e44 G with r5_8|b5_8
                    · exact Or.inl (fast9 149078370689280 2 3 6 4 5 8 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_4 G r4_6) (r4_5 G) r5_8 r8_10 (r10_11 G) (r11_9 G r9_11) (r9_2 G r2_9))
                    · exact Or.inr (fast10 111095513105185 0 1 2 3 10 11 7 4 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_10 (b10_11 G) (b11_7 G b7_11) (b7_4 G b4_7) (b4_5 G) b5_8 (b8_0 G b0_8))
                  · exact Or.inr (fast10 95220230551585 0 1 7 4 11 10 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_4 G b4_7) b4_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_9 (b9_8 G) (b8_0 G b0_8))
                · rcases e11 G with r1_3|b1_3
                  · rcases e43 G with r5_7|b5_7
                    · rcases e4 G with r0_6|b0_6
                      · exact Or.inl (fast9 363083477025 0 1 3 8 9 4 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) r5_7 (r7_6 G) (r6_0 G r0_6))
                      · exact Or.inr (fast10 149096333600065 0 6 7 1 2 3 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_6 (b6_7 G) (b7_1 G b1_7) b1_2 (b2_3 G) b3_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_0 G b0_8))
                    · exact Or.inr (fast10 149096304239905 0 1 7 5 2 3 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_5 G b5_7) (b5_2 G b2_5) (b2_3 G) b3_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_0 G b0_8))
                  · exact Or.inr (fast10 141400798016545 0 1 3 2 5 4 7 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_5 (b5_4 G) b4_7 b7_11 (b11_9 G b9_11) (b9_8 G) (b8_0 G b0_8))
        · exact Or.inr (fast10 181420300003105 0 1 7 6 10 3 2 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_10 (b10_3 G b3_10) (b3_2 G) b2_5 (b5_4 G) b4_11 (b11_0 G b0_11))
      · rcases e7 G with r0_9|b0_9
        · rcases e12 G with r1_4|b1_4
          · rcases e53 G with r7_9|b7_9
            · rcases e26 G with r2_10|b2_10
              · exact Or.inl (fast9 8349483750945 0 1 4 6 3 2 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_3 G r3_6) (r3_2 G) r2_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
              · rcases e50 G with r6_10|b6_10
                · rcases e35 G with r3_11|b3_11
                  · exact Or.inl (fast9 113902600015905 0 1 4 6 3 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_3 G r3_6) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                  · rcases e44 G with r5_8|b5_8
                    · exact Or.inl (fast9 7239289208865 0 1 4 5 8 10 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_8 r8_10 (r10_6 G r6_10) (r6_7 G) r7_9 (r9_0 G r0_9))
                    · rcases e37 G with r4_7|b4_7
                      · rcases e19 G with r1_11|b1_11
                        · exact Or.inl (fast9 57795318054945 0 1 11 10 6 5 4 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_6 G r6_10) (r6_5 G r5_6) (r5_4 G) r4_7 r7_9 (r9_0 G r0_9))
                        · rcases e49 G with r6_9|b6_9
                          · rcases e47 G with r5_11|b5_11
                            · exact Or.inl (fast9 95178744594465 0 1 4 5 11 10 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) r7_9 (r9_0 G r0_9))
                            · rcases e51 G with r6_11|b6_11
                              · exact Or.inl (fast9 113902620966945 0 1 4 5 6 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_6 r6_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                              · exact Or.inr (fast10 87996170148385 0 1 7 6 11 4 5 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_11 (b11_4 G b4_11) (b4_5 G) b5_8 (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                          · exact Or.inr (fast10 186187704727585 0 1 7 6 9 8 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_10 (b10_11 G) (b11_0 G b0_11))
                      · exact Or.inr (fast10 185844045740065 0 1 7 4 5 8 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_4 G b4_7) (b4_5 G) b5_8 (b8_3 G b3_8) (b3_2 G) b2_10 (b10_11 G) (b11_0 G b0_11))
                · exact Or.inr (fast10 181420300003105 0 1 7 6 10 3 2 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_10 (b10_3 G b3_10) (b3_2 G) b2_5 (b5_4 G) b4_11 (b11_0 G b0_11))
            · exact Or.inr (fast10 176219027498785 0 1 7 9 8 3 2 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_5 (b5_4 G) b4_11 (b11_0 G b0_11))
          · rcases e49 G with r6_9|b6_9
            · rcases e52 G with r7_8|b7_8
              · rcases e58 G with r9_10|b9_10
                · rcases e19 G with r1_11|b1_11
                  · exact Or.inl (fast9 57816283349025 0 1 11 10 8 7 6 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_8 G r8_10) (r8_7 G r7_8) (r7_6 G) (r6_4 G r4_6) r4_9 (r9_0 G r0_9))
                  · rcases e44 G with r5_8|b5_8
                    · rcases e35 G with r3_11|b3_11
                      · exact Or.inl (fast9 167624828129280 3 6 7 8 5 4 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_6 (r6_7 G) r7_8 (r8_5 G r5_8) (r5_4 G) r4_9 r9_10 (r10_11 G) (r11_3 G r3_11))
                      · rcases e47 G with r5_11|b5_11
                        · exact Or.inl (fast9 113902588526625 0 1 6 4 5 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) r5_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                        · rcases e25 G with r2_9|b2_9
                          · rcases e2 G with r0_4|b0_4
                            · exact Or.inl (fast9 442440959265 0 1 6 3 2 9 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_3 G r3_6) (r3_2 G) r2_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) (r4_0 G r0_4))
                            · rcases e59 G with r9_11|b9_11
                              · exact Or.inl (fast9 149078370680865 0 1 6 4 5 8 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) r5_8 r8_10 (r10_11 G) (r11_9 G r9_11) (r9_0 G r0_9))
                              · exact Or.inr (fast10 70738926794785 0 1 7 11 9 8 3 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_11 (b11_9 G b9_11) (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_5 (b5_4 G) (b4_0 G b0_4))
                          · exact Or.inr (fast10 186259851150625 0 1 4 5 2 9 8 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_2 G b2_5) b2_9 (b9_8 G) (b8_3 G b3_8) b3_10 (b10_11 G) (b11_0 G b0_11))
                    · rcases e40 G with r4_10|b4_10
                      · exact Or.inl (fast9 7238152814625 0 1 6 7 8 10 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_8 r8_10 (r10_4 G r4_10) (r4_5 G) r5_9 (r9_0 G r0_9))
                      · exact Or.inr (fast10 75901475133985 0 1 7 11 10 4 5 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_8 (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                · exact Or.inr (fast10 186397290095905 0 1 4 5 2 3 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_8 (b8_9 G) b9_10 (b10_11 G) (b11_0 G b0_11))
              · rcases e8 G with r0_10|b0_10
                · rcases e59 G with r9_11|b9_11
                  · rcases e44 G with r5_8|b5_8
                    · exact Or.inl (fast9 151139954982945 0 1 6 4 5 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) r5_8 (r8_9 G) r9_11 (r11_10 G) (r10_0 G r0_10))
                    · exact Or.inr (fast10 131964485212705 0 1 4 5 8 7 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 (b8_7 G b7_8) b7_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
                  · exact Or.inr (fast10 130333470250000 1 4 5 2 3 10 11 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_7 G b7_8) (b7_1 G b1_7))
                · exact Or.inr (fast10 169357007349025 0 1 4 5 2 3 8 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_8 (b8_7 G b7_8) b7_11 (b11_10 G) (b10_0 G b0_10))
            · exact Or.inr (fast10 70885583329825 0 1 4 11 7 6 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_11 (b11_7 G b7_11) (b7_6 G) b6_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
        · exact Or.inr (fast10 71095405610785 0 1 7 11 4 5 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_11 (b11_4 G b4_11) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_8 (b8_9 G) (b9_0 G b0_9))
  · exact Or.inr (fast10 129743254477345 0 1 7 6 3 10 11 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_3 G b3_6) b3_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_2 G b2_5) (b2_0 G b0_2))
end WildCycles.Offset
