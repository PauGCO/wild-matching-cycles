import OffsetRules
set_option autoImplicit false
set_option maxHeartbeats 80000000
set_option maxRecDepth 8192
namespace WildCycles.Offset
variable (G : Game 12)

theorem b910_664 (b0_2 : G.blue 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (r1_5 : G.red 1 5) (r3_9 : G.red 3 9) (b0_11 : G.blue 0 11) (b3_5 : G.blue 3 5) (r1_7 : G.red 1 7) (r7_10 : G.red 7 10) (b2_4 : G.blue 2 4) (r1_8 : G.red 1 8) (b9_10 : G.blue 9 10) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e48 G with r6_8|b6_8
  · rcases e53 G with r7_9|b7_9
    · rcases e28 G with r3_4|b3_4
      · rcases e47 G with r5_11|b5_11
        · exact Or.inl (fast9 74256232116240 1 7 10 11 5 4 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_7 r7_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) (r4_3 G r3_4) r3_9 (r9_8 G) (r8_1 G r1_8))
        · rcases e35 G with r3_11|b3_11
          · exact Or.inl (fast9 94598670270480 1 5 4 3 11 10 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) (r4_3 G r3_4) r3_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) r6_8 (r8_1 G r1_8))
          · rcases e5 G with r0_7|b0_7
            · exact Or.inl (fast9 444935196705 0 1 5 4 3 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_3 G r3_4) r3_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_0 G r0_7))
            · rcases e6 G with r0_8|b0_8
              · exact Or.inl (fast9 452988260385 0 1 5 4 3 9 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_3 G r3_4) r3_9 (r9_7 G r7_9) (r7_6 G) r6_8 (r8_0 G r0_8))
              · exact Or.inr (fast10 132603407787265 0 7 6 4 2 3 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 (b7_6 G) (b6_4 G b4_6) (b4_2 G b2_4) (b2_3 G) b3_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_0 G b0_8))
      · rcases e10 G with r1_2|b1_2
        · rcases e41 G with r4_11|b4_11
          · exact Or.inl (fast9 130018602136080 1 2 3 9 7 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_9 (r9_7 G r7_9) r7_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) (r5_1 G r1_5))
          · rcases e51 G with r6_11|b6_11
            · exact Or.inl (fast9 132256370799120 1 2 3 9 7 6 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_9 (r9_7 G r7_9) (r7_6 G) r6_11 (r11_10 G) (r10_8 G r8_10) (r8_1 G r1_8))
            · rcases e6 G with r0_8|b0_8
              · rcases e37 G with r4_7|b4_7
                · exact Or.inl (fast9 298342429200 1 2 3 9 8 6 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_4 G r4_7) (r4_5 G) (r5_1 G r1_5))
                · rcases e44 G with r5_8|b5_8
                  · rcases e35 G with r3_11|b3_11
                    · exact Or.inl (fast9 94598667977505 0 1 2 3 11 10 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) r6_8 (r8_0 G r0_8))
                    · rcases e27 G with r2_11|b2_11
                      · exact Or.inl (fast9 132255733274145 0 1 7 9 3 2 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_9 (r9_3 G r3_9) (r3_2 G) r2_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                      · rcases e4 G with r0_6|b0_6
                        · exact Or.inl (fast9 8068247077665 0 1 2 3 9 8 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_9 (r9_8 G) r8_10 (r10_7 G r7_10) (r7_6 G) (r6_0 G r0_6))
                        · rcases e38 G with r4_8|b4_8
                          · exact Or.inl (fast9 306395492880 1 2 3 9 7 6 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_9 (r9_7 G r7_9) (r7_6 G) r6_8 (r8_4 G r4_8) (r4_5 G) (r5_1 G r1_5))
                          · exact Or.inr (fast10 167632745869825 0 2 3 5 4 8 9 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 (b5_4 G) b4_8 (b8_9 G) b9_10 (b10_11 G) (b11_6 G b6_11) (b6_0 G b0_6))
                  · exact Or.inr (fast10 130105703276800 2 3 5 8 9 10 11 6 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 b5_8 (b8_9 G) b9_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_4 G b4_7) (b4_2 G b2_4))
              · exact Or.inr (fast10 132602925494785 0 2 3 5 4 6 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 (b5_4 G) b4_6 b6_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_0 G b0_8))
        · rcases e38 G with r4_8|b4_8
          · rcases e49 G with r6_9|b6_9
            · rcases e21 G with r2_5|b2_5
              · exact Or.inl (fast9 314127701520 1 7 6 9 3 2 5 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_7 (r7_6 G) r6_9 (r9_3 G r3_9) (r3_2 G) r2_5 (r5_4 G) r4_8 (r8_1 G r1_8))
              · rcases e55 G with r7_11|b7_11
                · rcases e1 G with r0_3|b0_3
                  · exact Or.inl (fast9 573213806625 0 1 5 4 8 6 7 9 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_8 (r8_6 G r6_8) (r6_7 G) r7_9 (r9_3 G r3_9) (r3_0 G r0_3))
                  · rcases e8 G with r0_10|b0_10
                    · exact Or.inl (fast9 150656550961185 0 1 5 4 8 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_8 (r8_6 G r6_8) (r6_7 G) r7_11 (r11_10 G) (r10_0 G r0_10))
                    · rcases e52 G with r7_8|b7_8
                      · rcases e41 G with r4_11|b4_11
                        · exact Or.inl (fast9 76456443183120 1 5 4 11 10 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) r6_9 (r9_8 G) (r8_1 G r1_8))
                        · rcases e24 G with r2_8|b2_8
                          · exact Or.inl (fast9 500768662800 1 5 4 8 2 3 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_8 (r8_2 G r2_8) (r2_3 G) r3_9 (r9_6 G r6_9) (r6_7 G) (r7_1 G r1_7))
                          · exact Or.inr (fast10 130103159333665 0 1 2 8 9 10 11 4 5 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_8 (b8_9 G) b9_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_3 G b3_5) (b3_0 G b0_3))
                      · exact Or.inr (fast10 11649931363105 0 1 2 3 4 6 7 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 b4_6 (b6_7 G) b7_8 (b8_9 G) b9_10 (b10_0 G b0_10))
                · rcases e7 G with r0_9|b0_9
                  · exact Or.inl (fast9 7239036567585 0 1 5 4 8 10 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_8 r8_10 (r10_7 G r7_10) (r7_6 G) r6_9 (r9_0 G r0_9))
                  · exact Or.inr (fast10 151322267829025 0 1 2 3 4 6 7 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_9 G b9_10) (b9_0 G b0_9))
            · exact Or.inr (fast10 186367344001825 0 1 2 3 5 4 6 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 (b5_4 G) b4_6 b6_9 b9_10 (b10_11 G) (b11_0 G b0_11))
          · exact Or.inr (fast10 186397291332385 0 1 2 3 5 4 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 (b5_4 G) b4_8 (b8_9 G) b9_10 (b10_11 G) (b11_0 G b0_11))
    · exact Or.inr (fast10 186369205154305 0 2 3 5 4 6 7 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 (b5_4 G) b4_6 (b6_7 G) b7_9 b9_10 (b10_11 G) (b11_0 G b0_11))
  · exact Or.inr (fast10 186397390877185 0 2 3 5 4 6 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 (b5_4 G) b4_6 b6_8 (b8_9 G) b9_10 (b10_11 G) (b11_0 G b0_11))

theorem b910_665 (b0_2 : G.blue 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (r1_5 : G.red 1 5) (r3_9 : G.red 3 9) (b0_11 : G.blue 0 11) (b3_5 : G.blue 3 5) (r1_7 : G.red 1 7) (r7_10 : G.red 7 10) (b2_4 : G.blue 2 4) (b1_8 : G.blue 1 8) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e49 G with r6_9|b6_9
  · rcases e41 G with r4_11|b4_11
    · exact Or.inl (fast9 76375660888080 1 5 4 11 10 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_1 G r1_7))
    · rcases e26 G with r2_10|b2_10
      · rcases e40 G with r4_10|b4_10
        · exact Or.inl (fast9 4881635304720 1 5 4 10 2 3 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_10 (r10_2 G r2_10) (r2_3 G) r3_9 (r9_6 G r6_9) (r6_7 G) (r7_1 G r1_7))
        · rcases e45 G with r5_9|b5_9
          · rcases e59 G with r9_11|b9_11
            · rcases e1 G with r0_3|b0_3
              · exact Or.inl (fast9 7973156984865 0 1 5 9 6 7 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_6 G r6_9) (r6_7 G) r7_10 (r10_2 G r2_10) (r2_3 G) (r3_0 G r0_3))
              · rcases e52 G with r7_8|b7_8
                · rcases e28 G with r3_4|b3_4
                  · exact Or.inl (fast9 10275545882880 2 3 4 5 9 6 7 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 (r4_5 G) r5_9 (r9_6 G r6_9) (r6_7 G) r7_8 r8_10 (r10_2 G r2_10))
                  · rcases e55 G with r7_11|b7_11
                    · rcases e4 G with r0_6|b0_6
                      · exact Or.inl (fast9 7973760947745 0 1 5 9 3 2 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_3 G r3_9) (r3_2 G) r2_10 (r10_7 G r7_10) (r7_6 G) (r6_0 G r0_6))
                      · rcases e38 G with r4_8|b4_8
                        · exact Or.inl (fast9 9159288514320 1 5 4 8 9 3 2 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_10 (r10_7 G r7_10) (r7_1 G r1_7))
                        · rcases e31 G with r3_7|b3_7
                          · rcases e10 G with r1_2|b1_2
                            · exact Or.inl (fast9 95138903765520 1 2 3 7 11 10 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_7 r7_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_5 G r5_9) (r5_1 G r1_5))
                            · rcases e51 G with r6_11|b6_11
                              · exact Or.inl (fast9 129951082759440 1 5 9 3 2 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 r5_9 (r9_3 G r3_9) (r3_2 G) r2_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_1 G r1_7))
                              · rcases e53 G with r7_9|b7_9
                                · rcases e5 G with r0_7|b0_7
                                  · exact Or.inl (fast9 148711366743585 0 1 5 9 3 2 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_3 G r3_9) (r3_2 G) r2_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
                                  · exact Or.inr (fast10 148436910752545 0 1 2 3 5 4 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 (b5_4 G) b4_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
                                · exact Or.inr (fast10 176430965408545 0 1 2 3 4 8 9 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 b4_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) b6_11 (b11_0 G b0_11))
                          · rcases e51 G with r6_11|b6_11
                            · exact Or.inl (fast9 129951082759440 1 5 9 3 2 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 r5_9 (r9_3 G r3_9) (r3_2 G) r2_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_1 G r1_7))
                            · exact Or.inr (fast10 111065824533025 0 1 8 4 10 11 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_4 G b4_8) b4_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
                    · rcases e48 G with r6_8|b6_8
                      · rcases e4 G with r0_6|b0_6
                        · exact Or.inl (fast9 7973760947745 0 1 5 9 3 2 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_3 G r3_9) (r3_2 G) r2_10 (r10_7 G r7_10) (r7_6 G) (r6_0 G r0_6))
                        · rcases e24 G with r2_8|b2_8
                          · rcases e39 G with r4_9|b4_9
                            · exact Or.inl (fast9 307495130640 1 5 4 9 3 2 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_9 (r9_3 G r3_9) (r3_2 G) r2_8 (r8_6 G r6_8) (r6_7 G) (r7_1 G r1_7))
                            · rcases e30 G with r3_6|b3_6
                              · exact Or.inl (fast9 5723448702480 1 5 9 8 10 2 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 r5_9 (r9_8 G) r8_10 (r10_2 G r2_10) (r2_3 G) r3_6 (r6_7 G) (r7_1 G r1_7))
                              · exact Or.inr (fast10 176212173747745 0 1 8 9 4 2 3 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_4 G b4_9) (b4_2 G b2_4) (b2_3 G) b3_6 (b6_7 G) b7_11 (b11_0 G b0_11))
                          · exact Or.inr (fast10 148449538757665 0 1 8 2 3 4 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_2 G b2_8) (b2_3 G) b3_4 b4_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                      · exact Or.inr (fast10 105567419341345 0 1 8 6 7 11 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_6 G b6_8) (b6_7 G) b7_11 (b11_4 G b4_11) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
                · rcases e51 G with r6_11|b6_11
                  · exact Or.inl (fast9 129951082759440 1 5 9 3 2 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 r5_9 (r9_3 G r3_9) (r3_2 G) r2_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_1 G r1_7))
                  · exact Or.inr (fast10 105567167683105 0 1 8 7 6 11 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_7 G b7_8) (b7_6 G) b6_11 (b11_4 G b4_11) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
            · exact Or.inr (fast10 94845771684385 0 1 8 9 11 10 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
          · exact Or.inr (fast10 186105233696545 0 1 8 9 5 3 2 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) (b5_3 G b3_5) (b3_2 G) b2_4 b4_10 (b10_11 G) (b11_0 G b0_11))
      · rcases e53 G with r7_9|b7_9
        · rcases e39 G with r4_9|b4_9
          · rcases e48 G with r6_8|b6_8
            · rcases e59 G with r9_11|b9_11
              · exact Or.inl (fast9 94865495097360 1 5 4 9 11 10 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_9 r9_11 (r11_10 G) (r10_8 G r8_10) (r8_6 G r6_8) (r6_7 G) (r7_1 G r1_7))
              · rcases e5 G with r0_7|b0_7
                · rcases e51 G with r6_11|b6_11
                  · exact Or.inl (fast9 132287512707105 0 1 5 4 9 6 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_6 G r6_9) r6_11 (r11_10 G) (r10_7 G r7_10) (r7_0 G r0_7))
                  · exact Or.inr (fast10 88248802581025 0 1 8 9 11 6 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_11 (b11_6 G b6_11) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
                · exact Or.inr (fast10 94848598673185 0 1 8 9 11 10 2 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_11 (b11_10 G) (b10_2 G b2_10) b2_4 b4_6 (b6_7 G) (b7_0 G b0_7))
            · exact Or.inr (fast10 185830423754785 0 1 8 6 4 5 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_6 G b6_8) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_10 (b10_11 G) (b11_0 G b0_11))
          · exact Or.inr (fast10 186105234552865 0 1 8 9 4 5 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_10 (b10_11 G) (b11_0 G b0_11))
        · exact Or.inr (fast10 186106671204385 0 1 8 9 7 6 4 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) (b4_2 G b2_4) b2_10 (b10_11 G) (b11_0 G b0_11))
  · rcases e27 G with r2_11|b2_11
    · rcases e37 G with r4_7|b4_7
      · rcases e31 G with r3_7|b3_7
        · rcases e34 G with r3_10|b3_10
          · rcases e6 G with r0_8|b0_8
            · exact Or.inl (fast9 7186825900065 0 1 5 4 7 10 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_7 r7_10 (r10_3 G r3_10) r3_9 (r9_8 G) (r8_0 G r0_8))
            · rcases e55 G with r7_11|b7_11
              · rcases e7 G with r0_9|b0_9
                · exact Or.inl (fast9 8350762033185 0 1 5 4 7 3 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_7 (r7_3 G r3_7) r3_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                · rcases e46 G with r5_10|b5_10
                  · exact Or.inl (fast9 164052725080320 2 3 9 8 10 5 4 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_8 G) r8_10 (r10_5 G r5_10) (r5_4 G) r4_7 r7_11 (r11_2 G r2_11))
                  · rcases e51 G with r6_11|b6_11
                    · rcases e39 G with r4_9|b4_9
                      · exact Or.inl (fast9 123422732670480 1 5 4 9 3 2 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_9 (r9_3 G r3_9) (r3_2 G) r2_11 (r11_6 G r6_11) (r6_7 G) (r7_1 G r1_7))
                      · exact Or.inr (fast10 186105236649505 0 1 8 9 4 2 3 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_4 G b4_9) (b4_2 G b2_4) (b2_3 G) b3_5 b5_10 (b10_11 G) (b11_0 G b0_11))
                    · exact Or.inr (fast10 113537552783905 0 1 8 9 6 11 10 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_6 G b6_9) b6_11 (b11_10 G) (b10_5 G b5_10) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
              · rcases e47 G with r5_11|b5_11
                · exact Or.inl (fast9 164052190306560 2 3 9 8 10 7 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_8 G) r8_10 (r10_7 G r7_10) (r7_4 G r4_7) (r4_5 G) r5_11 (r11_2 G r2_11))
                · exact Or.inr (fast10 123434768046625 0 1 8 9 6 7 11 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) b7_11 (b11_5 G b5_11) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
          · exact Or.inr (fast10 186105312216865 0 1 8 9 6 4 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_6 G b6_9) (b6_4 G b4_6) (b4_2 G b2_4) (b2_3 G) b3_10 (b10_11 G) (b11_0 G b0_11))
        · exact Or.inr (fast10 289466317345 0 1 8 9 6 7 3 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_3 G b3_7) b3_5 (b5_4 G) (b4_2 G b2_4) (b2_0 G b0_2))
      · exact Or.inr (fast10 289466194465 0 1 8 9 6 7 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_4 G b4_7) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
    · exact Or.inr (fast10 176209714907425 0 1 8 9 6 4 5 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_6 G b6_9) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_11 (b11_0 G b0_11))

theorem b910_666 (b0_2 : G.blue 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (r1_5 : G.red 1 5) (r3_9 : G.red 3 9) (b0_11 : G.blue 0 11) (b3_5 : G.blue 3 5) (r1_7 : G.red 1 7) (b7_10 : G.blue 7 10) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e10 G with r1_2|b1_2
  · rcases e19 G with r1_11|b1_11
    · rcases e39 G with r4_9|b4_9
      · rcases e51 G with r6_11|b6_11
        · exact Or.inl (fast9 130041274970640 1 2 3 9 8 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_9 (r9_8 G) r8_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_1 G r1_7))
        · rcases e24 G with r2_8|b2_8
          · exact Or.inl (fast9 167430712415760 1 5 4 9 3 2 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_9 (r9_3 G r3_9) (r3_2 G) r2_8 r8_10 (r10_11 G) (r11_1 G r1_11))
          · rcases e53 G with r7_9|b7_9
            · rcases e6 G with r0_8|b0_8
              · rcases e50 G with r6_10|b6_10
                · exact Or.inl (fast9 9180073181985 0 1 2 3 9 7 6 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_9 (r9_7 G r7_9) (r7_6 G) r6_10 (r10_8 G r8_10) (r8_0 G r0_8))
                · rcases e59 G with r9_11|b9_11
                  · rcases e42 G with r5_6|b5_6
                    · exact Or.inl (fast9 132393779331105 0 1 5 6 7 9 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_6 (r6_7 G) r7_9 r9_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                    · rcases e48 G with r6_8|b6_8
                      · exact Or.inl (fast9 167432152953360 1 2 3 9 7 6 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_9 (r9_7 G r7_9) (r7_6 G) r6_8 r8_10 (r10_11 G) (r11_1 G r1_11))
                      · rcases e28 G with r3_4|b3_4
                        · exact Or.inl (fast9 132392367244065 0 1 2 3 4 9 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_4 r4_9 r9_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                        · rcases e37 G with r4_7|b4_7
                          · exact Or.inl (fast9 132393712484385 0 1 5 4 7 9 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_7 r7_9 r9_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                          · rcases e17 G with r1_9|b1_9
                            · rcases e16 G with r1_8|b1_8
                              · rcases e7 G with r0_9|b0_9
                                · rcases e49 G with r6_9|b6_9
                                  · rcases e45 G with r5_9|b5_9
                                    · rcases e41 G with r4_11|b4_11
                                      · exact Or.inl (fast9 132323647832865 0 1 2 3 9 4 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_9 (r9_4 G r4_9) r4_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                                      · rcases e12 G with r1_4|b1_4
                                        · rcases e55 G with r7_11|b7_11
                                          · exact Or.inl (fast9 132325258052385 0 1 2 3 9 7 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_9 (r9_7 G r7_9) r7_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                                          · rcases e14 G with r1_6|b1_6
                                            · rcases e47 G with r5_11|b5_11
                                              · exact Or.inl (fast9 132323653731105 0 1 2 3 9 5 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_9 (r9_5 G r5_9) r5_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                                              · rcases e43 G with r5_7|b5_7
                                                · exact Or.inl (fast9 132393713467425 0 1 4 5 7 9 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_7 r7_9 r9_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                                                · rcases e58 G with r9_10|b9_10
                                                  · rcases e35 G with r3_11|b3_11
                                                    · exact Or.inl (fast9 132323651837985 0 1 4 5 9 3 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_9 (r9_3 G r3_9) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                                                    · rcases e27 G with r2_11|b2_11
                                                      · exact Or.inl (fast9 132254928164385 0 1 4 9 3 2 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_9 (r9_3 G r3_9) (r3_2 G) r2_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                                                      · rcases e18 G with r1_10|b1_10
                                                        · rcases e20 G with r2_4|b2_4
                                                          · exact Or.inl (fast9 132392372405025 0 1 2 4 5 9 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_4 (r4_5 G) r5_9 r9_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                                                          · rcases e21 G with r2_5|b2_5
                                                            · exact Or.inl (fast9 132392371421985 0 1 2 5 4 9 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_5 (r5_4 G) r4_9 r9_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                                                            · rcases e11 G with r1_3|b1_3
                                                              · rcases e25 G with r2_9|b2_9
                                                                · rcases e22 G with r2_6|b2_6
                                                                  · exact Or.inl (fast9 132393776186145 0 1 2 6 7 9 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_6 (r6_7 G) r7_9 r9_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                                                                  · rcases e23 G with r2_7|b2_7
                                                                    · exact Or.inl (fast9 132393524527905 0 1 2 7 6 9 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_7 (r7_6 G) r6_9 r9_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                                                                    · rcases e30 G with r3_6|b3_6
                                                                      · exact Or.inl (fast9 9317478581025 0 1 2 3 6 7 9 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_6 (r6_7 G) r7_9 r9_10 (r10_8 G r8_10) (r8_0 G r0_8))
                                                                      · rcases e31 G with r3_7|b3_7
                                                                        · exact Or.inl (fast9 9317226922785 0 1 2 3 7 6 9 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_7 (r7_6 G) r6_9 r9_10 (r10_8 G r8_10) (r8_0 G r0_8))
                                                                        · rcases e38 G with r4_8|b4_8
                                                                          · exact Or.inl (fast9 167430715748880 1 2 3 9 5 4 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_9 (r9_5 G r5_9) (r5_4 G) r4_8 r8_10 (r10_11 G) (r11_1 G r1_11))
                                                                          · exact Or.inr (fast10 185845504356865 0 2 3 5 4 8 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 (b5_4 G) b4_8 (b8_6 G b6_8) (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
                                                                · exact Or.inr (fast10 130469702344960 2 3 4 5 7 10 11 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 (b4_5 G) b5_7 b7_10 (b10_11 G) (b11_6 G b6_11) b6_8 (b8_9 G) (b9_2 G b2_9))
                                                              · exact Or.inr (fast10 185819736650785 0 1 3 2 4 5 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_4 (b4_5 G) b5_6 (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
                                                        · exact Or.inr (fast10 179221812381985 0 1 10 6 7 4 5 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_6 G b6_10) (b6_7 G) (b7_4 G b4_7) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_11 (b11_0 G b0_11))
                                                  · exact Or.inr (fast10 186397391860225 0 2 3 4 5 6 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_4 (b4_5 G) b5_6 b6_8 (b8_9 G) b9_10 (b10_11 G) (b11_0 G b0_11))
                                            · exact Or.inr (fast10 111051807365665 0 1 6 7 10 11 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
                                        · exact Or.inr (fast10 185845500036385 0 1 4 3 2 8 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_3 G b3_4) (b3_2 G) b2_8 (b8_6 G b6_8) (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
                                    · exact Or.inr (fast10 186259986461185 0 2 3 4 5 9 8 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_4 (b4_5 G) b5_9 (b9_8 G) (b8_6 G b6_8) b6_10 (b10_11 G) (b11_0 G b0_11))
                                  · exact Or.inr (fast10 130405276852480 2 3 5 4 7 10 11 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 (b5_4 G) b4_7 b7_10 (b10_11 G) (b11_6 G b6_11) b6_9 (b9_8 G) (b8_2 G b2_8))
                                · exact Or.inr (fast10 185967930921985 0 9 8 2 3 4 5 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_4 (b4_5 G) b5_6 b6_10 (b10_11 G) (b11_0 G b0_11))
                              · exact Or.inr (fast10 185830491968545 0 1 8 2 3 4 5 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_2 G b2_8) (b2_3 G) b3_4 (b4_5 G) b5_6 b6_10 (b10_11 G) (b11_0 G b0_11))
                            · exact Or.inr (fast10 176145358611745 0 1 9 8 2 3 4 5 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_4 (b4_5 G) b5_6 b6_11 (b11_0 G b0_11))
                  · exact Or.inr (fast10 149097192628480 2 3 5 4 6 7 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_2 G b2_8))
              · exact Or.inr (fast10 185828325606145 0 8 2 3 5 4 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_8 (b8_2 G b2_8) (b2_3 G) b3_5 (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
            · exact Or.inr (fast10 113913357410560 2 3 5 4 6 11 10 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 (b5_4 G) b4_6 b6_11 (b11_10 G) (b10_7 G b7_10) b7_9 (b9_8 G) (b8_2 G b2_8))
      · rcases e49 G with r6_9|b6_9
        · rcases e52 G with r7_8|b7_8
          · exact Or.inl (fast9 167432404611600 1 2 3 9 6 7 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_9 (r9_6 G r6_9) (r6_7 G) r7_8 r8_10 (r10_11 G) (r11_1 G r1_11))
          · exact Or.inr (fast10 186261998744065 0 2 3 5 4 9 8 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 (b5_4 G) b4_9 (b9_8 G) (b8_7 G b7_8) b7_10 (b10_11 G) (b11_0 G b0_11))
        · exact Or.inr (fast10 186232051413505 0 2 3 5 4 9 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 (b5_4 G) b4_9 (b9_6 G b6_9) (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
    · exact Or.inr (fast10 57176056371745 0 1 11 10 7 6 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
  · exact Or.inr (fast10 185819735671585 0 1 2 3 5 4 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))

theorem b910_667 (b0_2 : G.blue 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (r1_5 : G.red 1 5) (r3_9 : G.red 3 9) (b0_11 : G.blue 0 11) (b3_5 : G.blue 3 5) (b1_7 : G.blue 1 7) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e26 G with r2_10|b2_10
  · rcases e38 G with r4_8|b4_8
    · rcases e18 G with r1_10|b1_10
      · rcases e59 G with r9_11|b9_11
        · rcases e1 G with r0_3|b0_3
          · exact Or.inl (fast9 130313606172705 0 1 5 4 8 10 11 9 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_8 r8_10 (r10_11 G) (r11_9 G r9_11) (r9_3 G r3_9) (r3_0 G r0_3))
          · rcases e24 G with r2_8|b2_8
            · exact Or.inl (fast9 151131311531280 1 5 4 8 2 3 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_8 (r8_2 G r2_8) (r2_3 G) r3_9 r9_11 (r11_10 G) (r10_1 G r1_10))
            · rcases e53 G with r7_9|b7_9
              · rcases e7 G with r0_9|b0_9
                · exact Or.inl (fast9 7237023336225 0 1 5 4 8 10 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_8 r8_10 (r10_2 G r2_10) (r2_3 G) r3_9 (r9_0 G r0_9))
                · exact Or.inr (fast10 726728538145 0 1 7 6 4 5 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_8 (b8_9 G) (b9_0 G b0_9))
              · rcases e41 G with r4_11|b4_11
                · rcases e57 G with r8_11|b8_11
                  · exact Or.inl (fast9 80698142849040 1 5 4 11 8 9 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_11 (r11_8 G r8_11) (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_10 (r10_1 G r1_10))
                  · exact Or.inr (fast10 175961394214945 0 1 7 6 4 5 3 2 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_8 b8_11 (b11_0 G b0_11))
                · exact Or.inr (fast10 176219027502625 0 1 7 9 8 2 3 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_5 (b5_4 G) b4_11 (b11_0 G b0_11))
        · rcases e52 G with r7_8|b7_8
          · rcases e50 G with r6_10|b6_10
            · rcases e32 G with r3_8|b3_8
              · rcases e7 G with r0_9|b0_9
                · exact Or.inl (fast9 7237023336225 0 1 5 4 8 10 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_8 r8_10 (r10_2 G r2_10) (r2_3 G) r3_9 (r9_0 G r0_9))
                · rcases e27 G with r2_11|b2_11
                  · exact Or.inl (fast9 150993872578320 1 5 4 8 9 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_11 (r11_10 G) (r10_1 G r1_10))
                  · exact Or.inr (fast10 159017748232225 0 1 7 6 4 5 3 2 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_11 (b11_9 G b9_11) (b9_0 G b0_9))
              · exact Or.inr (fast10 176575574536225 0 1 7 6 4 5 3 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) b3_8 (b8_9 G) b9_11 (b11_0 G b0_11))
            · rcases e6 G with r0_8|b0_8
              · rcases e39 G with r4_9|b4_9
                · exact Or.inl (fast9 9178348545825 0 1 5 4 9 3 2 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_3 G r3_9) (r3_2 G) r2_10 (r10_8 G r8_10) (r8_0 G r0_8))
                · rcases e23 G with r2_7|b2_7
                  · rcases e48 G with r6_8|b6_8
                    · rcases e28 G with r3_4|b3_4
                      · exact Or.inl (fast9 40671401505 0 1 5 4 3 2 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_7 (r7_6 G) r6_8 (r8_0 G r0_8))
                      · exact Or.inr (fast10 111532583721505 0 1 7 6 10 11 9 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_10 (b10_11 G) (b11_9 G b9_11) (b9_4 G b4_9) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
                    · exact Or.inr (fast10 434672998945 0 1 7 6 8 9 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
                  · exact Or.inr (fast10 185818411389985 0 1 7 2 3 5 4 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_2 G b2_7) (b2_3 G) b3_5 (b5_4 G) b4_6 b6_10 (b10_11 G) (b11_0 G b0_11))
              · exact Or.inr (fast10 149095599911425 0 2 3 5 4 6 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 (b5_4 G) b4_6 b6_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_0 G b0_8))
          · exact Or.inr (fast10 176576679719425 0 2 3 5 4 6 7 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 (b5_4 G) b4_6 (b6_7 G) b7_8 (b8_9 G) b9_11 (b11_0 G b0_11))
      · exact Or.inr (fast10 185819449340545 0 2 3 5 4 6 7 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 (b5_4 G) b4_6 (b6_7 G) (b7_1 G b1_7) b1_10 (b10_11 G) (b11_0 G b0_11))
    · rcases e49 G with r6_9|b6_9
      · rcases e18 G with r1_10|b1_10
        · rcases e57 G with r8_11|b8_11
          · rcases e37 G with r4_7|b4_7
            · exact Or.inl (fast9 10309081462800 1 5 4 7 6 9 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_7 (r7_6 G) r6_9 (r9_3 G r3_9) (r3_2 G) r2_10 (r10_1 G r1_10))
            · rcases e45 G with r5_9|b5_9
              · rcases e5 G with r0_7|b0_7
                · rcases e20 G with r2_4|b2_4
                  · exact Or.inl (fast9 483589907745 0 1 5 4 2 3 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_9 (r9_6 G r6_9) (r6_7 G) (r7_0 G r0_7))
                  · rcases e46 G with r5_10|b5_10
                    · exact Or.inl (fast9 4881636156705 0 1 5 10 2 3 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_10 (r10_2 G r2_10) (r2_3 G) r3_9 (r9_6 G r6_9) (r6_7 G) (r7_0 G r0_7))
                    · exact Or.inr (fast10 185818346255905 0 1 7 6 4 2 3 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_2 G b2_4) (b2_3 G) b3_5 b5_10 (b10_11 G) (b11_0 G b0_11))
                · rcases e54 G with r7_10|b7_10
                  · rcases e4 G with r0_6|b0_6
                    · exact Or.inl (fast9 7973760947745 0 1 5 9 3 2 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_3 G r3_9) (r3_2 G) r2_10 (r10_7 G r7_10) (r7_6 G) (r6_0 G r0_6))
                    · rcases e20 G with r2_4|b2_4
                      · exact Or.inl (fast9 10310188749840 1 5 4 2 3 9 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_9 (r9_6 G r6_9) (r6_7 G) r7_10 (r10_1 G r1_10))
                      · rcases e1 G with r0_3|b0_3
                        · exact Or.inl (fast9 7973156984865 0 1 5 9 6 7 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_6 G r6_9) (r6_7 G) r7_10 (r10_2 G r2_10) (r2_3 G) (r3_0 G r0_3))
                        · rcases e27 G with r2_11|b2_11
                          · rcases e6 G with r0_8|b0_8
                            · exact Or.inl (fast9 148747605530145 0 1 5 9 3 2 10 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_3 G r3_9) (r3_2 G) r2_10 (r10_11 G) (r11_8 G r8_11) (r8_0 G r0_8))
                            · rcases e51 G with r6_11|b6_11
                              · rcases e28 G with r3_4|b3_4
                                · exact Or.inl (fast9 115450988152080 1 5 4 3 2 11 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_11 (r11_6 G r6_11) (r6_7 G) r7_10 (r10_1 G r1_10))
                                · rcases e10 G with r1_2|b1_2
                                  · exact Or.inl (fast9 115747338596880 1 2 3 9 8 11 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_9 (r9_8 G) r8_11 (r11_6 G r6_11) (r6_7 G) r7_10 (r10_1 G r1_10))
                                  · rcases e40 G with r4_10|b4_10
                                    · exact Or.inl (fast9 165134920392960 2 3 9 5 4 10 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_5 G r5_9) (r5_4 G) r4_10 (r10_7 G r7_10) (r7_6 G) r6_11 (r11_2 G r2_11))
                                    · exact Or.inr (fast10 185818311845185 0 6 7 1 2 3 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_6 (b6_7 G) (b7_1 G b1_7) b1_2 (b2_3 G) b3_5 (b5_4 G) b4_10 (b10_11 G) (b11_0 G b0_11))
                              · rcases e58 G with r9_10|b9_10
                                · rcases e40 G with r4_10|b4_10
                                  · rcases e17 G with r1_9|b1_9
                                    · rcases e34 G with r3_10|b3_10
                                      · exact Or.inl (fast9 128196186166800 1 5 4 10 3 2 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_10 (r10_3 G r3_10) (r3_2 G) r2_11 (r11_8 G r8_11) (r8_9 G) (r9_1 G r1_9))
                                      · exact Or.inr (fast10 94601822697505 0 1 7 6 11 10 3 2 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_4 b4_8 (b8_0 G b0_8))
                                    · exact Or.inr (fast10 663409209985 0 2 3 5 4 6 7 1 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 (b5_4 G) b4_6 (b6_7 G) (b7_1 G b1_7) b1_9 (b9_8 G) (b8_0 G b0_8))
                                  · exact Or.inr (fast10 94558881290785 0 1 7 6 11 10 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
                                · exact Or.inr (fast10 95074269071905 0 1 7 6 11 10 9 8 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_4 G b4_8) (b4_2 G b2_4) (b2_0 G b0_2))
                          · rcases e58 G with r9_10|b9_10
                            · rcases e8 G with r0_10|b0_10
                              · rcases e48 G with r6_8|b6_8
                                · rcases e53 G with r7_9|b7_9
                                  · exact Or.inl (fast9 150939481669665 0 1 5 9 7 6 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_7 G r7_9) (r7_6 G) r6_8 r8_11 (r11_10 G) (r10_0 G r0_10))
                                  · exact Or.inr (fast10 176219026262305 0 1 7 9 8 4 5 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_11 (b11_0 G b0_11))
                                · exact Or.inr (fast10 175944215464225 0 1 7 6 8 4 5 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_8 (b8_4 G b4_8) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_11 (b11_0 G b0_11))
                              · exact Or.inr (fast10 169325669742625 0 1 7 6 4 5 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_11 (b11_10 G) (b10_0 G b0_10))
                            · exact Or.inr (fast10 148868667058465 0 1 7 4 8 9 10 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_4 G b4_7) b4_8 (b8_9 G) b9_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) (b3_0 G b0_3))
                  · rcases e10 G with r1_2|b1_2
                    · rcases e48 G with r6_8|b6_8
                      · rcases e43 G with r5_7|b5_7
                        · exact Or.inl (fast9 74103345119760 1 2 10 11 8 9 6 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 r2_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_5 G r5_7) (r5_1 G r1_5))
                        · rcases e35 G with r3_11|b3_11
                          · rcases e4 G with r0_6|b0_6
                            · exact Or.inl (fast9 95137971585825 0 1 2 3 11 10 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_6 G r6_9) (r6_0 G r0_6))
                            · rcases e23 G with r2_7|b2_7
                              · exact Or.inl (fast9 151067757146640 1 2 7 6 8 9 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 r2_7 (r7_6 G) r6_8 (r8_9 G) (r9_3 G r3_9) r3_11 (r11_10 G) (r10_1 G r1_10))
                              · rcases e7 G with r0_9|b0_9
                                · exact Or.inl (fast9 95206674285345 0 1 2 3 11 10 8 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_6 G r6_8) r6_9 (r9_0 G r0_9))
                                · exact Or.inr (fast10 185969941964545 0 9 8 4 5 3 2 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_7 b7_10 (b10_11 G) (b11_0 G b0_11))
                          · rcases e7 G with r0_9|b0_9
                            · rcases e14 G with r1_6|b1_6
                              · exact Or.inl (fast9 95193705514785 0 1 6 8 11 10 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_8 r8_11 (r11_10 G) (r10_2 G r2_10) (r2_3 G) r3_9 (r9_0 G r0_9))
                              · exact Or.inr (fast10 148435736238625 0 1 6 4 5 7 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) b5_7 b7_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                            · exact Or.inr (fast10 93085639401505 0 1 7 10 11 3 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_10 (b10_11 G) (b11_3 G b3_11) b3_5 (b5_4 G) b4_8 (b8_9 G) (b9_0 G b0_9))
                      · exact Or.inr (fast10 185845504356865 0 2 3 5 4 8 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 (b5_4 G) b4_8 (b8_6 G b6_8) (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
                    · exact Or.inr (fast10 185819735671585 0 1 2 3 5 4 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
              · exact Or.inr (fast10 507687311905 0 1 7 6 4 8 9 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) b4_8 (b8_9 G) (b9_5 G b5_9) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
          · rcases e51 G with r6_11|b6_11
            · rcases e45 G with r5_9|b5_9
              · rcases e53 G with r7_9|b7_9
                · rcases e28 G with r3_4|b3_4
                  · exact Or.inl (fast9 150978420752400 1 5 4 3 9 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) (r4_3 G r3_4) r3_9 (r9_7 G r7_9) (r7_6 G) r6_11 (r11_10 G) (r10_1 G r1_10))
                  · rcases e22 G with r2_6|b2_6
                    · rcases e5 G with r0_7|b0_7
                      · exact Or.inl (fast9 6895975794465 0 1 5 9 8 10 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_8 G) r8_10 (r10_2 G r2_10) r2_6 (r6_7 G) (r7_0 G r0_7))
                      · rcases e34 G with r3_10|b3_10
                        · rcases e37 G with r4_7|b4_7
                          · exact Or.inl (fast9 10309081462800 1 5 4 7 6 9 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_7 (r7_6 G) r6_9 (r9_3 G r3_9) (r3_2 G) r2_10 (r10_1 G r1_10))
                          · rcases e6 G with r0_8|b0_8
                            · exact Or.inl (fast9 132256373932065 0 1 5 9 7 6 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_7 G r7_9) (r7_6 G) r6_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                            · rcases e27 G with r2_11|b2_11
                              · rcases e1 G with r0_3|b0_3
                                · exact Or.inl (fast9 113524662638625 0 1 5 9 6 11 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_6 G r6_9) r6_11 (r11_10 G) (r10_2 G r2_10) (r2_3 G) (r3_0 G r0_3))
                                · rcases e54 G with r7_10|b7_10
                                  · rcases e41 G with r4_11|b4_11
                                    · exact Or.inl (fast9 80779747222800 1 5 4 11 2 3 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_11 (r11_2 G r2_11) (r2_3 G) r3_9 (r9_8 G) r8_10 (r10_1 G r1_10))
                                    · rcases e20 G with r2_4|b2_4
                                      · exact Or.inl (fast9 10310188749840 1 5 4 2 3 9 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_9 (r9_6 G r6_9) (r6_7 G) r7_10 (r10_1 G r1_10))
                                      · rcases e48 G with r6_8|b6_8
                                        · rcases e11 G with r1_3|b1_3
                                          · exact Or.inl (fast9 7178309083920 1 3 2 6 7 10 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_6 (r6_7 G) r7_10 (r10_8 G r8_10) (r8_9 G) (r9_5 G r5_9) (r5_1 G r1_5))
                                          · rcases e42 G with r5_6|b5_6
                                            · exact Or.inl (fast9 150977816586000 1 5 6 7 9 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 r5_6 (r6_7 G) r7_9 (r9_3 G r3_9) (r3_2 G) r2_11 (r11_10 G) (r10_1 G r1_10))
                                            · rcases e8 G with r0_10|b0_10
                                              · exact Or.inl (fast9 10172750648865 0 1 5 9 3 2 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_3 G r3_9) (r3_2 G) r2_6 (r6_7 G) r7_10 (r10_0 G r0_10))
                                              · exact Or.inr (fast10 169325668886305 0 1 7 6 5 3 2 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_5 G b5_6) (b5_3 G b3_5) (b3_2 G) b2_4 b4_11 (b11_10 G) (b10_0 G b0_10))
                                        · exact Or.inr (fast10 105575472405025 0 1 7 6 8 11 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_8 b8_11 (b11_4 G b4_11) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
                                  · exact Or.inr (fast10 92385560730145 0 1 7 10 11 8 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_10 (b10_11 G) (b11_8 G b8_11) (b8_4 G b4_8) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
                              · exact Or.inr (fast10 158373503137825 0 1 7 6 4 5 3 2 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_11 (b11_8 G b8_11) (b8_0 G b0_8))
                        · exact Or.inr (fast10 131968037919265 0 1 7 6 4 8 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) b4_8 b8_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
                    · exact Or.inr (fast10 175961395455265 0 1 7 6 2 3 5 4 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_5 (b5_4 G) b4_8 b8_11 (b11_0 G b0_11))
                · exact Or.inr (fast10 176512255209985 0 2 3 5 4 6 7 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 (b5_4 G) b4_6 (b6_7 G) b7_9 (b9_8 G) b8_11 (b11_0 G b0_11))
              · exact Or.inr (fast10 507687311905 0 1 7 6 4 8 9 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) b4_8 (b8_9 G) (b9_5 G b5_9) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
            · exact Or.inr (fast10 87987581327905 0 1 7 6 11 8 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_11 (b11_8 G b8_11) (b8_4 G b4_8) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
        · exact Or.inr (fast10 185819449340545 0 2 3 5 4 6 7 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 (b5_4 G) b4_6 (b6_7 G) (b7_1 G b1_7) b1_10 (b10_11 G) (b11_0 G b0_11))
      · exact Or.inr (fast10 370248489505 0 1 7 6 9 8 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
  · exact Or.inr (fast10 185818344159265 0 1 7 6 4 5 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_10 (b10_11 G) (b11_0 G b0_11))

theorem b910_668 (b0_2 : G.blue 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (r1_5 : G.red 1 5) (b3_9 : G.blue 3 9) (r7_11 : G.red 7 11) (r1_7 : G.red 1 7) (r4_9 : G.red 4 9) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e51 G with r6_11|b6_11
  · exact Or.inl (fast9 130041277251600 1 5 4 9 8 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_9 (r9_8 G) r8_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_1 G r1_7))
  · rcases e18 G with r1_10|b1_10
    · rcases e3 G with r0_5|b0_5
      · exact Or.inl (fast9 76373923725345 0 1 7 11 10 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_4 G r4_9) (r4_5 G) (r5_0 G r0_5))
      · rcases e52 G with r7_8|b7_8
        · rcases e26 G with r2_10|b2_10
          · rcases e29 G with r3_5|b3_5
            · exact Or.inl (fast9 10183910979600 1 7 8 9 4 5 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_7 r7_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_10 (r10_1 G r1_10))
            · rcases e1 G with r0_3|b0_3
              · exact Or.inl (fast9 8065952028705 0 1 5 4 9 8 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_8 G) r8_10 (r10_2 G r2_10) (r2_3 G) (r3_0 G r0_3))
              · rcases e16 G with r1_8|b1_8
                · rcases e28 G with r3_4|b3_4
                  · exact Or.inl (fast9 129783176578320 1 5 4 3 2 10 11 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_10 (r10_11 G) (r11_7 G r7_11) r7_8 (r8_1 G r1_8))
                  · rcases e30 G with r3_6|b3_6
                    · rcases e20 G with r2_4|b2_4
                      · exact Or.inl (fast9 9931946415120 1 5 4 2 3 6 7 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_6 (r6_7 G) r7_8 r8_10 (r10_1 G r1_10))
                      · rcases e21 G with r2_5|b2_5
                        · exact Or.inl (fast9 131981746651920 1 5 2 3 6 7 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_2 G r2_5) (r2_3 G) r3_6 (r6_7 G) r7_11 (r11_10 G) (r10_8 G r8_10) (r8_1 G r1_8))
                        · rcases e58 G with r9_10|b9_10
                          · exact Or.inl (fast9 5774988506640 1 5 4 9 10 2 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_9 r9_10 (r10_2 G r2_10) (r2_3 G) r3_6 (r6_7 G) (r7_1 G r1_7))
                          · rcases e14 G with r1_6|b1_6
                            · exact Or.inl (fast9 6893575833360 1 5 4 9 8 10 2 3 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_9 (r9_8 G) r8_10 (r10_2 G r2_10) (r2_3 G) r3_6 (r6_1 G r1_6))
                            · exact Or.inr (fast10 76278680614945 0 1 6 11 10 9 3 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_11 (b11_10 G) (b10_9 G b9_10) (b9_3 G b3_9) (b3_2 G) b2_4 (b4_5 G) (b5_0 G b0_5))
                    · rcases e58 G with r9_10|b9_10
                      · rcases e42 G with r5_6|b5_6
                        · exact Or.inl (fast9 150849826586640 1 8 9 4 5 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) r5_6 (r6_7 G) r7_11 (r11_10 G) (r10_1 G r1_10))
                        · rcases e57 G with r8_11|b8_11
                          · rcases e4 G with r0_6|b0_6
                            · exact Or.inl (fast9 123516971384865 0 1 5 4 9 8 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_8 G) r8_11 (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
                            · rcases e22 G with r2_6|b2_6
                              · exact Or.inl (fast9 10193687742480 1 5 4 9 8 7 6 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_2 G r2_6) r2_10 (r10_1 G r1_10))
                              · rcases e31 G with r3_7|b3_7
                                · exact Or.inl (fast9 10193570330640 1 5 4 9 8 7 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_9 (r9_8 G) (r8_7 G r7_8) (r7_3 G r3_7) (r3_2 G) r2_10 (r10_1 G r1_10))
                                · rcases e8 G with r0_10|b0_10
                                  · exact Or.inl (fast9 151004342648865 0 1 5 4 9 8 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_8 G) (r8_7 G r7_8) r7_11 (r11_10 G) (r10_0 G r0_10))
                                  · rcases e10 G with r1_2|b1_2
                                    · exact Or.inl (fast9 74175437341200 1 2 10 11 7 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 r2_10 (r10_11 G) (r11_7 G r7_11) r7_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) (r5_1 G r1_5))
                                    · rcases e48 G with r6_8|b6_8
                                      · exact Or.inl (fast9 150931427754000 1 5 4 9 8 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) r7_11 (r11_10 G) (r10_1 G r1_10))
                                      · rcases e59 G with r9_11|b9_11
                                        · rcases e38 G with r4_8|b4_8
                                          · rcases e43 G with r5_7|b5_7
                                            · rcases e41 G with r4_11|b4_11
                                              · rcases e11 G with r1_3|b1_3
                                                · exact Or.inl (fast9 4834262983440 1 3 2 10 8 9 4 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_10 (r10_8 G r8_10) (r8_9 G) (r9_4 G r4_9) (r4_5 G) r5_7 (r7_1 G r1_7))
                                                · rcases e7 G with r0_9|b0_9
                                                  · exact Or.inl (fast9 132582959480865 0 1 5 4 8 7 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_8 (r8_7 G r7_8) r7_11 (r11_10 G) (r10_9 G r9_10) (r9_0 G r0_9))
                                                  · rcases e23 G with r2_7|b2_7
                                                    · exact Or.inl (fast9 113612893128720 1 5 4 8 9 11 10 2 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_8 (r8_9 G) r9_11 (r11_10 G) (r10_2 G r2_10) r2_7 (r7_1 G r1_7))
                                                    · exact Or.inr (fast10 507974877985 0 1 2 7 6 8 9 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_7 (b7_6 G) b6_8 (b8_9 G) (b9_3 G b3_9) b3_4 (b4_5 G) (b5_0 G b0_5))
                                              · exact Or.inr (fast10 169326241399585 0 1 2 3 7 6 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_11 (b11_10 G) (b10_0 G b0_10))
                                            · exact Or.inr (fast10 169326810579745 0 1 2 3 4 5 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 (b4_5 G) b5_7 (b7_6 G) b6_11 (b11_10 G) (b10_0 G b0_10))
                                          · exact Or.inr (fast10 169354995319585 0 1 2 3 5 4 8 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 (b5_4 G) b4_8 (b8_6 G b6_8) b6_11 (b11_10 G) (b10_0 G b0_10))
                                        · exact Or.inr (fast10 169904712270625 0 1 2 3 4 6 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 b4_6 b6_8 (b8_9 G) b9_11 (b11_10 G) (b10_0 G b0_10))
                          · rcases e50 G with r6_10|b6_10
                            · rcases e8 G with r0_10|b0_10
                              · exact Or.inl (fast9 10266988511265 0 1 5 4 9 8 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) r6_10 (r10_0 G r0_10))
                              · rcases e5 G with r0_7|b0_7
                                · exact Or.inl (fast9 8068502126625 0 1 5 4 9 8 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_8 G) r8_10 (r10_6 G r6_10) (r6_7 G) (r7_0 G r0_7))
                                · exact Or.inr (fast10 169840779485185 0 7 6 4 5 3 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) b3_9 (b9_8 G) b8_11 (b11_10 G) (b10_0 G b0_10))
                            · exact Or.inr (fast10 113546195710465 0 2 3 9 8 11 10 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_9 (b9_8 G) b8_11 (b11_10 G) (b10_6 G b6_10) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                      · rcases e24 G with r2_8|b2_8
                        · exact Or.inl (fast9 148732840707600 1 5 4 9 8 2 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_9 (r9_8 G) (r8_2 G r2_8) r2_10 (r10_11 G) (r11_7 G r7_11) (r7_1 G r1_7))
                        · exact Or.inr (fast10 130103294632705 0 3 2 8 9 10 11 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 (b3_2 G) b2_8 (b8_9 G) b9_10 (b10_11 G) (b11_6 G b6_11) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                · rcases e23 G with r2_7|b2_7
                  · rcases e34 G with r3_10|b3_10
                    · exact Or.inl (fast9 10193570334480 1 5 4 9 8 7 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_9 (r9_8 G) (r8_7 G r7_8) (r7_2 G r2_7) (r2_3 G) r3_10 (r10_1 G r1_10))
                    · exact Or.inr (fast10 130030280200225 0 1 8 9 3 10 11 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_3 G b3_9) b3_10 (b10_11 G) (b11_6 G b6_11) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                  · exact Or.inr (fast10 289787172385 0 1 8 9 3 2 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
          · rcases e6 G with r0_8|b0_8
            · rcases e17 G with r1_9|b1_9
              · rcases e42 G with r5_6|b5_6
                · rcases e41 G with r4_11|b4_11
                  · exact Or.inl (fast9 106142939676705 0 1 5 6 7 11 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_6 (r6_7 G) r7_11 (r11_4 G r4_11) r4_9 (r9_8 G) (r8_0 G r0_8))
                  · rcases e16 G with r1_8|b1_8
                    · exact Or.inl (fast9 150849826586640 1 8 9 4 5 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) r5_6 (r6_7 G) r7_11 (r11_10 G) (r10_1 G r1_10))
                    · exact Or.inr (fast10 148721843656225 0 1 8 9 3 2 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
                · rcases e53 G with r7_9|b7_9
                  · exact Or.inl (fast9 132325261443105 0 1 5 4 9 7 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_7 G r7_9) r7_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                  · rcases e40 G with r4_10|b4_10
                    · rcases e57 G with r8_11|b8_11
                      · rcases e4 G with r0_6|b0_6
                        · exact Or.inl (fast9 123516971384865 0 1 5 4 9 8 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_8 G) r8_11 (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
                        · rcases e32 G with r3_8|b3_8
                          · rcases e22 G with r2_6|b2_6
                            · exact Or.inl (fast9 73707376641825 0 1 10 11 7 6 2 3 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_8 (r8_0 G r0_8))
                            · rcases e27 G with r2_11|b2_11
                              · exact Or.inl (fast9 111089332553505 0 1 5 4 10 11 2 3 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) r3_8 (r8_0 G r0_8))
                              · rcases e20 G with r2_4|b2_4
                                · exact Or.inl (fast9 75905762756385 0 1 7 11 10 4 2 3 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_10 G) (r10_4 G r4_10) (r4_2 G r2_4) (r2_3 G) r3_8 (r8_0 G r0_8))
                                · rcases e8 G with r0_10|b0_10
                                  · exact Or.inl (fast9 151004342648865 0 1 5 4 9 8 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_8 G) (r8_7 G r7_8) r7_11 (r11_10 G) (r10_0 G r0_10))
                                  · exact Or.inr (fast10 169739123119105 0 5 4 2 3 9 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_9 (b9_7 G b7_9) (b7_6 G) b6_11 (b11_10 G) (b10_0 G b0_10))
                          · rcases e47 G with r5_11|b5_11
                            · rcases e14 G with r1_6|b1_6
                              · exact Or.inl (fast9 88550471565345 0 1 6 7 11 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_11 (r11_5 G r5_11) (r5_4 G) r4_9 (r9_8 G) (r8_0 G r0_8))
                              · rcases e9 G with r0_11|b0_11
                                · rcases e43 G with r5_7|b5_7
                                  · exact Or.inl (fast9 167560636465185 0 1 5 7 8 9 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_7 r7_8 (r8_9 G) (r9_4 G r4_9) r4_10 (r10_11 G) (r11_0 G r0_11))
                                  · exact Or.inr (fast10 517062564385 0 1 6 4 5 7 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) b5_7 b7_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                                · exact Or.inr (fast10 186187956385825 0 1 6 7 9 8 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_10 (b10_11 G) (b11_0 G b0_11))
                            · exact Or.inr (fast10 57757011043585 0 5 11 10 2 3 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 b5_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_0 G b0_6))
                      · exact Or.inr (fast10 74103095099905 0 2 10 11 8 9 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 b2_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                    · exact Or.inr (fast10 132217727169025 0 2 3 9 7 6 11 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_9 (b9_7 G b7_9) (b7_6 G) b6_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) (b5_0 G b0_5))
              · exact Or.inr (fast10 129948675818785 0 1 9 3 2 10 11 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_3 G b3_9) (b3_2 G) b2_10 (b10_11 G) (b11_6 G b6_11) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
            · exact Or.inr (fast10 95219494389505 0 5 4 6 11 10 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) b4_6 b6_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_9 (b9_8 G) (b8_0 G b0_8))
        · rcases e10 G with r1_2|b1_2
          · rcases e46 G with r5_10|b5_10
            · rcases e41 G with r4_11|b4_11
              · rcases e48 G with r6_8|b6_8
                · exact Or.inl (fast9 150931427754000 1 5 4 9 8 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) r7_11 (r11_10 G) (r10_1 G r1_10))
                · rcases e32 G with r3_8|b3_8
                  · exact Or.inl (fast9 132302182429200 1 2 3 8 9 4 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_8 (r8_9 G) (r9_4 G r4_9) r4_11 (r11_10 G) (r10_5 G r5_10) (r5_1 G r1_5))
                  · rcases e49 G with r6_9|b6_9
                    · exact Or.inl (fast9 80781190037520 1 5 4 11 7 6 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_11 (r11_7 G r7_11) (r7_6 G) r6_9 (r9_8 G) r8_10 (r10_1 G r1_10))
                    · rcases e26 G with r2_10|b2_10
                      · rcases e30 G with r3_6|b3_6
                        · exact Or.inl (fast9 115450139062800 1 2 3 6 7 11 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_6 (r6_7 G) r7_11 (r11_4 G r4_11) (r4_5 G) r5_10 (r10_1 G r1_10))
                        · rcases e17 G with r1_9|b1_9
                          · rcases e22 G with r2_6|b2_6
                            · exact Or.inl (fast9 95177607217680 1 2 6 7 11 10 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 r2_6 (r6_7 G) r7_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) r4_9 (r9_1 G r1_9))
                            · rcases e31 G with r3_7|b3_7
                              · exact Or.inl (fast9 95177556898320 1 2 3 7 11 10 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_7 r7_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) r4_9 (r9_1 G r1_9))
                              · rcases e8 G with r0_10|b0_10
                                · rcases e42 G with r5_6|b5_6
                                  · exact Or.inl (fast9 10411878776865 0 1 7 6 5 4 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_5 G r5_6) (r5_4 G) r4_9 (r9_8 G) r8_10 (r10_0 G r0_10))
                                  · rcases e35 G with r3_11|b3_11
                                    · exact Or.inl (fast9 98371931357985 0 1 2 3 11 4 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_11 (r11_4 G r4_11) r4_9 (r9_8 G) r8_10 (r10_0 G r0_10))
                                    · rcases e59 G with r9_11|b9_11
                                      · rcases e1 G with r0_3|b0_3
                                        · exact Or.inl (fast9 8065952028705 0 1 5 4 9 8 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_8 G) r8_10 (r10_2 G r2_10) (r2_3 G) (r3_0 G r0_3))
                                        · rcases e29 G with r3_5|b3_5
                                          · exact Or.inl (fast9 10411006378785 0 1 2 3 5 4 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 (r5_4 G) r4_9 (r9_8 G) r8_10 (r10_0 G r0_10))
                                          · rcases e4 G with r0_6|b0_6
                                            · exact Or.inl (fast9 127545652937505 0 1 2 10 5 4 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_10 (r10_5 G r5_10) (r5_4 G) r4_11 (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
                                            · rcases e40 G with r4_10|b4_10
                                              · rcases e58 G with r9_10|b9_10
                                                · rcases e50 G with r6_10|b6_10
                                                  · exact Or.inl (fast9 115794334973985 0 1 5 4 9 11 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 r9_11 (r11_7 G r7_11) (r7_6 G) r6_10 (r10_0 G r0_10))
                                                  · rcases e38 G with r4_8|b4_8
                                                    · exact Or.inl (fast9 80634530168865 0 1 7 11 9 8 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_9 G r9_11) (r9_8 G) (r8_4 G r4_8) (r4_5 G) r5_10 (r10_0 G r0_10))
                                                    · exact Or.inr (fast10 75902652854785 0 2 3 11 10 6 7 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) b7_8 (b8_4 G b4_8) (b4_5 G) (b5_0 G b0_5))
                                                · exact Or.inr (fast10 130103294636545 0 2 3 8 9 10 11 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_8 (b8_9 G) b9_10 (b10_11 G) (b11_6 G b6_11) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                                              · exact Or.inr (fast10 131960029131265 0 2 3 8 7 6 11 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_8 (b8_7 G b7_8) (b7_6 G) b6_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) (b5_0 G b0_5))
                                      · exact Or.inr (fast10 70740135719425 0 2 3 11 9 8 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_11 (b11_9 G b9_11) (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                                · rcases e57 G with r8_11|b8_11
                                  · rcases e20 G with r2_4|b2_4
                                    · rcases e1 G with r0_3|b0_3
                                      · exact Or.inl (fast9 8065952028705 0 1 5 4 9 8 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_8 G) r8_10 (r10_2 G r2_10) (r2_3 G) (r3_0 G r0_3))
                                      · rcases e35 G with r3_11|b3_11
                                        · exact Or.inl (fast9 78718167233040 1 2 3 11 4 5 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_11 (r11_4 G r4_11) (r4_5 G) r5_10 (r10_8 G r8_10) (r8_9 G) (r9_1 G r1_9))
                                        · exact Or.inr (fast10 169833008431105 0 5 4 6 7 8 9 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) b4_6 (b6_7 G) b7_8 (b8_9 G) (b9_3 G b3_9) b3_11 (b11_10 G) (b10_0 G b0_10))
                                    · exact Or.inr (fast10 169352576062465 0 5 4 2 3 8 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_8 (b8_7 G b7_8) (b7_6 G) b6_11 (b11_10 G) (b10_0 G b0_10))
                                  · exact Or.inr (fast10 169840256181505 0 5 4 6 2 3 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) b4_6 (b6_2 G b2_6) (b2_3 G) b3_9 (b9_8 G) b8_11 (b11_10 G) (b10_0 G b0_10))
                          · rcases e23 G with r2_7|b2_7
                            · exact Or.inl (fast9 76373923725840 1 2 7 11 10 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 r2_7 r7_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_4 G r4_9) (r4_5 G) (r5_1 G r1_5))
                            · exact Or.inr (fast10 225362662945 0 1 9 8 3 2 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                      · rcases e9 G with r0_11|b0_11
                        · rcases e17 G with r1_9|b1_9
                          · rcases e43 G with r5_7|b5_7
                            · exact Or.inl (fast9 167568958881825 0 1 7 5 4 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) (r5_4 G) r4_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                            · exact Or.inr (fast10 169549612130560 2 3 9 8 7 5 4 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_9 (b9_8 G) (b8_7 G b7_8) (b7_5 G b5_7) (b5_4 G) b4_6 b6_11 (b11_10 G) (b10_2 G b2_10))
                          · exact Or.inr (fast10 129948675818785 0 1 9 3 2 10 11 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_3 G b3_9) (b3_2 G) b2_10 (b10_11 G) (b11_6 G b6_11) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                        · exact Or.inr (fast10 185844646508545 0 5 4 6 7 8 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) b4_6 (b6_7 G) b7_8 (b8_3 G b3_8) (b3_2 G) b2_10 (b10_11 G) (b11_0 G b0_11))
              · exact Or.inr (fast10 141035580240385 0 2 3 9 8 7 6 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) b6_11 (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
            · exact Or.inr (fast10 150931184300545 0 2 3 9 8 7 6 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) b6_11 (b11_10 G) (b10_5 G b5_10) (b5_0 G b0_5))
          · exact Or.inr (fast10 371391546145 0 1 2 3 9 8 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
    · rcases e45 G with r5_9|b5_9
      · rcases e38 G with r4_8|b4_8
        · rcases e52 G with r7_8|b7_8
          · rcases e4 G with r0_6|b0_6
            · exact Or.inl (fast9 129766148800545 0 1 5 4 8 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_8 r8_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
            · rcases e1 G with r0_3|b0_3
              · rcases e27 G with r2_11|b2_11
                · exact Or.inl (fast9 123168391206945 0 1 5 4 8 7 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_8 (r8_7 G r7_8) r7_11 (r11_2 G r2_11) (r2_3 G) (r3_0 G r0_3))
                · rcases e20 G with r2_4|b2_4
                  · exact Or.inl (fast9 361589348385 0 1 7 8 9 5 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_2 G r2_4) (r2_3 G) (r3_0 G r0_3))
                  · rcases e6 G with r0_8|b0_8
                    · rcases e22 G with r2_6|b2_6
                      · exact Or.inl (fast9 23206336545 0 1 5 4 8 7 6 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_8 (r8_7 G r7_8) (r7_6 G) (r6_2 G r2_6) (r2_3 G) (r3_0 G r0_3))
                      · rcases e57 G with r8_11|b8_11
                        · rcases e26 G with r2_10|b2_10
                          · exact Or.inl (fast9 113271175944225 0 1 5 4 8 11 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_8 r8_11 (r11_10 G) (r10_2 G r2_10) (r2_3 G) (r3_0 G r0_3))
                          · rcases e31 G with r3_7|b3_7
                            · exact Or.inl (fast9 129765997842465 0 1 5 4 8 10 11 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_8 r8_10 (r10_11 G) (r11_7 G r7_11) (r7_3 G r3_7) (r3_0 G r0_3))
                            · rcases e47 G with r5_11|b5_11
                              · rcases e3 G with r0_5|b0_5
                                · exact Or.inl (fast9 76373923725345 0 1 7 11 10 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_4 G r4_9) (r4_5 G) (r5_0 G r0_5))
                                · exact Or.inr (fast10 73669303428385 0 1 10 11 2 3 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                              · exact Or.inr (fast10 73669868422945 0 1 10 11 5 4 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_7 (b7_6 G) (b6_0 G b0_6))
                        · exact Or.inr (fast10 74101239150625 0 1 10 11 8 9 3 2 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_4 b4_6 (b6_0 G b0_6))
                    · exact Or.inr (fast10 74328788338465 0 1 10 11 6 4 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_6 G b6_11) (b6_4 G b4_6) (b4_2 G b2_4) (b2_3 G) b3_9 (b9_8 G) (b8_0 G b0_8))
              · rcases e21 G with r2_5|b2_5
                · rcases e30 G with r3_6|b3_6
                  · exact Or.inl (fast9 94589198803200 2 3 6 7 11 10 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_7 G) r7_11 (r11_10 G) (r10_8 G r8_10) (r8_4 G r4_8) (r4_5 G) (r5_2 G r2_5))
                  · rcases e11 G with r1_3|b1_3
                    · exact Or.inl (fast9 148462260003600 1 3 2 5 4 8 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_5 (r5_4 G) r4_8 r8_10 (r10_11 G) (r11_7 G r7_11) (r7_1 G r1_7))
                    · rcases e8 G with r0_10|b0_10
                      · exact Or.inl (fast9 151004342648865 0 1 5 4 9 8 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_8 G) (r8_7 G r7_8) r7_11 (r11_10 G) (r10_0 G r0_10))
                      · rcases e44 G with r5_8|b5_8
                        · rcases e53 G with r7_9|b7_9
                          · rcases e9 G with r0_11|b0_11
                            · exact Or.inl (fast9 167501043597345 0 1 5 4 9 7 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_7 G r7_9) r7_8 r8_10 (r10_11 G) (r11_0 G r0_11))
                            · rcases e34 G with r3_10|b3_10
                              · exact Or.inl (fast9 74175437349120 2 3 10 11 7 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_11 G) (r11_7 G r7_11) r7_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) (r5_2 G r2_5))
                              · rcases e23 G with r2_7|b2_7
                                · rcases e35 G with r3_11|b3_11
                                  · exact Or.inl (fast9 95140238607120 1 5 2 3 11 10 8 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_2 G r2_5) (r2_3 G) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_7 G r7_9) (r7_1 G r1_7))
                                  · rcases e7 G with r0_9|b0_9
                                    · exact Or.inl (fast9 113903878013985 0 1 5 2 7 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) r2_7 r7_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                                    · rcases e29 G with r3_5|b3_5
                                      · exact Or.inl (fast9 148805856272640 2 3 5 4 9 8 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_9 (r9_8 G) r8_10 (r10_11 G) (r11_7 G r7_11) (r7_2 G r2_7))
                                      · rcases e6 G with r0_8|b0_8
                                        · exact Or.inl (fast9 132325261443105 0 1 5 4 9 7 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_7 G r7_9) r7_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                                        · exact Or.inr (fast10 74328795676705 0 1 10 11 6 4 5 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_6 G b6_11) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) b3_9 (b9_8 G) (b8_0 G b0_8))
                                · rcases e3 G with r0_5|b0_5
                                  · exact Or.inl (fast9 76373923725345 0 1 7 11 10 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_4 G r4_9) (r4_5 G) (r5_0 G r0_5))
                                  · exact Or.inr (fast10 185818876704385 0 5 4 6 7 2 3 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) b4_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) (b3_1 G b1_3) b1_10 (b10_11 G) (b11_0 G b0_11))
                          · rcases e6 G with r0_8|b0_8
                            · rcases e46 G with r5_10|b5_10
                              · exact Or.inl (fast9 76455524892705 0 1 7 11 10 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) r4_9 (r9_8 G) (r8_0 G r0_8))
                              · exact Or.inr (fast10 3850274970145 0 1 10 5 4 6 7 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_5 G b5_10) (b5_4 G) b4_6 (b6_7 G) b7_9 (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                            · exact Or.inr (fast10 111714364305985 0 2 3 1 10 11 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) (b3_1 G b1_3) b1_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) b7_9 (b9_8 G) (b8_0 G b0_8))
                        · exact Or.inr (fast10 169621284401185 0 1 3 9 8 5 4 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_6 b6_11 (b11_10 G) (b10_0 G b0_10))
                · rcases e59 G with r9_11|b9_11
                  · rcases e7 G with r0_9|b0_9
                    · exact Or.inl (fast9 76511361564705 0 1 7 11 10 8 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_10 G) (r10_8 G r8_10) (r8_4 G r4_8) (r4_5 G) r5_9 (r9_0 G r0_9))
                    · exact Or.inr (fast10 74354565486625 0 1 10 11 6 4 5 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_6 G b6_11) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_9 (b9_0 G b0_9))
                  · exact Or.inr (fast10 74011053221665 0 1 10 11 9 3 2 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_9 G b9_11) (b9_3 G b3_9) (b3_2 G) b2_5 (b5_4 G) b4_6 (b6_0 G b0_6))
          · exact Or.inr (fast10 74248794184225 0 1 10 11 6 7 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) b7_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
        · exact Or.inr (fast10 74247183964705 0 1 10 11 6 4 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_6 G b6_11) (b6_4 G b4_6) b4_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
      · exact Or.inr (fast10 74217126533665 0 1 10 11 6 4 5 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_6 G b6_11) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))

theorem b910_669 (b0_2 : G.blue 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (r1_5 : G.red 1 5) (b3_9 : G.blue 3 9) (r7_11 : G.red 7 11) (r1_7 : G.red 1 7) (b4_9 : G.blue 4 9) (r5_10 : G.red 5 10) (r0_9 : G.red 0 9) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e38 G with r4_8|b4_8
  · exact Or.inl (fast9 76519949402145 0 1 7 11 10 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) r4_8 (r8_9 G) (r9_0 G r0_9))
  · rcases e42 G with r5_6|b5_6
    · exact Or.inl (fast9 113903945121825 0 1 5 6 7 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_6 (r6_7 G) r7_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
    · rcases e50 G with r6_10|b6_10
      · rcases e41 G with r4_11|b4_11
        · exact Or.inl (fast9 78718972526625 0 1 7 11 4 5 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_4 G r4_11) (r4_5 G) r5_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
        · rcases e31 G with r3_7|b3_7
          · rcases e25 G with r2_9|b2_9
            · exact Or.inl (fast9 5018219477025 0 1 5 10 6 7 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_10 (r10_6 G r6_10) (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_9 (r9_0 G r0_9))
            · rcases e52 G with r7_8|b7_8
              · rcases e18 G with r1_10|b1_10
                · rcases e20 G with r2_4|b2_4
                  · exact Or.inl (fast9 654717510945 0 1 5 4 2 3 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_7 r7_8 (r8_9 G) (r9_0 G r0_9))
                  · rcases e2 G with r0_4|b0_4
                    · exact Or.inl (fast9 8350862540865 0 4 5 1 7 6 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) (r5_1 G r1_5) r1_7 (r7_6 G) r6_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                    · rcases e28 G with r3_4|b3_4
                      · exact Or.inl (fast9 8350228365345 0 1 7 3 4 5 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) r3_4 (r4_5 G) r5_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                      · rcases e19 G with r1_11|b1_11
                        · rcases e21 G with r2_5|b2_5
                          · exact Or.inl (fast9 8350228038945 0 1 7 3 2 5 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_5 r5_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                          · rcases e24 G with r2_8|b2_8
                            · exact Or.inl (fast9 3952779224865 0 1 10 6 7 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_6 G r6_10) (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_8 (r8_9 G) (r9_0 G r0_9))
                            · rcases e11 G with r1_3|b1_3
                              · rcases e27 G with r2_11|b2_11
                                · exact Or.inl (fast9 113903338013985 0 1 7 3 2 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                                · rcases e54 G with r7_10|b7_10
                                  · rcases e22 G with r2_6|b2_6
                                    · exact Or.inl (fast9 8351110935585 0 1 3 2 6 7 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_6 (r6_7 G) r7_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                                    · rcases e37 G with r4_7|b4_7
                                      · exact Or.inl (fast9 8350496796705 0 1 3 7 4 5 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_7 (r7_4 G r4_7) (r4_5 G) r5_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                                      · rcases e29 G with r3_5|b3_5
                                        · exact Or.inl (fast9 6152377085985 0 1 3 5 10 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_5 r5_10 (r10_6 G r6_10) (r6_7 G) r7_8 (r8_9 G) (r9_0 G r0_9))
                                        · rcases e26 G with r2_10|b2_10
                                          · exact Or.inl (fast9 6152372892705 0 1 3 2 10 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_10 (r10_6 G r6_10) (r6_7 G) r7_8 (r8_9 G) (r9_0 G r0_9))
                                          · rcases e51 G with r6_11|b6_11
                                            · exact Or.inl (fast9 113903690330145 0 1 3 7 6 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_7 (r7_6 G) r6_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                                            · exact Or.inr (fast10 169541557960960 2 8 9 3 5 4 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b2_8 (b8_9 G) (b9_3 G b3_9) b3_5 (b5_4 G) b4_7 (b7_6 G) b6_11 (b11_10 G) (b10_2 G b2_10))
                                  · exact Or.inr (fast10 186043074945280 2 3 9 8 4 5 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_6 (b6_7 G) b7_10 (b10_11 G) (b11_2 G b2_11))
                              · rcases e57 G with r8_11|b8_11
                                · exact Or.inl (fast9 128197881495585 0 1 5 10 6 7 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_10 (r10_6 G r6_10) (r6_7 G) r7_11 (r11_8 G r8_11) (r8_9 G) (r9_0 G r0_9))
                                · rcases e54 G with r7_10|b7_10
                                  · rcases e26 G with r2_10|b2_10
                                    · exact Or.inl (fast9 5052763759905 0 1 5 10 2 3 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_10 (r10_2 G r2_10) (r2_3 G) r3_7 r7_8 (r8_9 G) (r9_0 G r0_9))
                                    · exact Or.inr (fast10 113546060511265 0 1 3 9 8 11 10 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_9 (b9_8 G) b8_11 (b11_10 G) (b10_2 G b2_10) b2_5 (b5_4 G) (b4_0 G b0_4))
                                  · exact Or.inr (fast10 167127753045025 0 1 3 2 5 6 7 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_5 b5_6 (b6_7 G) b7_10 (b10_11 G) (b11_4 G b4_11) (b4_0 G b0_4))
                        · rcases e48 G with r6_8|b6_8
                          · exact Or.inl (fast9 93013542961185 0 1 5 10 11 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) r6_8 (r8_9 G) (r9_0 G r0_9))
                          · exact Or.inr (fast10 53356484925985 0 1 11 4 5 6 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_4 G b4_11) (b4_5 G) b5_6 b6_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                · rcases e51 G with r6_11|b6_11
                  · exact Or.inl (fast9 93013794619425 0 1 5 10 11 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) r7_8 (r8_9 G) (r9_0 G r0_9))
                  · exact Or.inr (fast10 74247183964705 0 1 10 11 6 4 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_6 G b6_11) (b6_4 G b4_6) b4_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
              · rcases e9 G with r0_11|b0_11
                · rcases e26 G with r2_10|b2_10
                  · rcases e19 G with r1_11|b1_11
                    · exact Or.inl (fast9 61127048320545 0 1 11 7 3 2 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_7 G r7_11) (r7_3 G r3_7) (r3_2 G) r2_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                    · exact Or.inr (fast10 53431378381345 0 1 11 4 5 6 7 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_4 G b4_11) (b4_5 G) b5_6 (b6_7 G) b7_8 (b8_9 G) (b9_2 G b2_9) (b2_0 G b0_2))
                  · exact Or.inr (fast10 169549579690240 2 3 9 8 7 6 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_11 (b11_10 G) (b10_2 G b2_10))
                · exact Or.inr (fast10 176219950232065 0 2 3 9 8 7 6 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_11 (b11_0 G b0_11))
          · rcases e57 G with r8_11|b8_11
            · exact Or.inl (fast9 128197881495585 0 1 5 10 6 7 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_10 (r10_6 G r6_10) (r6_7 G) r7_11 (r11_8 G r8_11) (r8_9 G) (r9_0 G r0_9))
            · rcases e18 G with r1_10|b1_10
              · rcases e26 G with r2_10|b2_10
                · rcases e9 G with r0_11|b0_11
                  · rcases e16 G with r1_8|b1_8
                    · rcases e30 G with r3_6|b3_6
                      · exact Or.inl (fast9 162729989006625 0 1 5 10 2 3 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_10 (r10_2 G r2_10) (r2_3 G) r3_6 (r6_7 G) r7_11 (r11_0 G r0_11))
                      · rcases e37 G with r4_7|b4_7
                        · exact Or.inl (fast9 8350862671905 0 1 5 4 7 6 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_7 (r7_6 G) r6_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                        · rcases e14 G with r1_6|b1_6
                          · rcases e32 G with r3_8|b3_8
                            · exact Or.inl (fast9 6151265613345 0 1 7 6 10 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_10 (r10_2 G r2_10) (r2_3 G) r3_8 (r8_9 G) (r9_0 G r0_9))
                            · rcases e2 G with r0_4|b0_4
                              · exact Or.inl (fast9 8350862540865 0 4 5 1 7 6 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) (r5_1 G r1_5) r1_7 (r7_6 G) r6_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                              · rcases e25 G with r2_9|b2_9
                                · exact Or.inl (fast9 165216771900705 0 1 8 9 2 10 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_2 G r2_9) r2_10 (r10_6 G r6_10) (r6_7 G) r7_11 (r11_0 G r0_11))
                                · rcases e11 G with r1_3|b1_3
                                  · rcases e5 G with r0_7|b0_7
                                    · exact Or.inl (fast9 8350003648065 0 7 6 1 3 2 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_6 G) (r6_1 G r1_6) r1_3 (r3_2 G) r2_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                                    · exact Or.inr (fast10 105852313219585 0 2 3 9 8 11 4 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_9 (b9_8 G) b8_11 (b11_4 G b4_11) (b4_5 G) b5_6 (b6_7 G) (b7_0 G b0_7))
                                  · exact Or.inr (fast10 653999421985 0 1 3 7 6 5 4 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_8 (b8_9 G) (b9_2 G b2_9) (b2_0 G b0_2))
                          · exact Or.inr (fast10 106132991744545 0 1 6 5 4 11 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_5 G b5_6) (b5_4 G) b4_11 (b11_8 G b8_11) (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                    · exact Or.inr (fast10 290034391585 0 1 8 9 4 5 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
                  · exact Or.inr (fast10 176511435354625 0 2 3 7 6 5 4 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_9 (b9_8 G) b8_11 (b11_0 G b0_11))
                · exact Or.inr (fast10 169841064812800 2 3 7 6 5 4 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_9 (b9_8 G) b8_11 (b11_10 G) (b10_2 G b2_10))
              · exact Or.inr (fast10 73669550643745 0 1 10 11 4 5 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
      · rcases e19 G with r1_11|b1_11
        · rcases e9 G with r0_11|b0_11
          · rcases e37 G with r4_7|b4_7
            · exact Or.inl (fast9 113903878275105 0 1 5 4 7 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_7 r7_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
            · rcases e35 G with r3_11|b3_11
              · rcases e20 G with r2_4|b2_4
                · exact Or.inl (fast9 162878050436865 0 9 8 10 5 4 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_9 (r9_8 G) r8_10 (r10_5 G r5_10) (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_11 (r11_0 G r0_11))
                · rcases e16 G with r1_8|b1_8
                  · rcases e22 G with r2_6|b2_6
                    · exact Or.inl (fast9 158481441130305 0 9 8 1 7 6 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_9 (r9_8 G) (r8_1 G r1_8) r1_7 (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_11 (r11_0 G r0_11))
                    · rcases e28 G with r3_4|b3_4
                      · exact Or.inl (fast9 113902536118305 0 1 5 4 3 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_3 G r3_4) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                      · rcases e21 G with r2_5|b2_5
                        · exact Or.inl (fast9 113902535857185 0 1 5 2 3 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                        · rcases e14 G with r1_6|b1_6
                          · rcases e47 G with r5_11|b5_11
                            · exact Or.inl (fast9 96311477010465 0 1 6 7 11 5 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_11 (r11_5 G r5_11) r5_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                            · exact Or.inr (fast10 167350844596480 2 3 9 8 4 7 6 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_9 (b9_8 G) (b8_4 G b4_8) b4_7 (b7_6 G) b6_10 (b10_11 G) (b11_5 G b5_11) (b5_2 G b2_5))
                          · rcases e41 G with r4_11|b4_11
                            · exact Or.inl (fast9 78718972526625 0 1 7 11 4 5 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_4 G r4_11) (r4_5 G) r5_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                            · exact Or.inr (fast10 92938848082465 0 1 6 10 11 4 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_10 (b10_11 G) (b11_4 G b4_11) b4_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                  · rcases e31 G with r3_7|b3_7
                    · rcases e27 G with r2_11|b2_11
                      · exact Or.inl (fast9 113903338013985 0 1 7 3 2 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                      · exact Or.inr (fast10 167413654293025 0 1 8 9 4 5 6 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_6 b6_10 (b10_11 G) (b11_2 G b2_11) (b2_0 G b0_2))
                    · exact Or.inr (fast10 289499863585 0 1 8 9 3 7 6 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_3 G b3_9) b3_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) (b4_2 G b2_4) (b2_0 G b0_2))
              · rcases e16 G with r1_8|b1_8
                · rcases e12 G with r1_4|b1_4
                  · rcases e49 G with r6_9|b6_9
                    · exact Or.inl (fast9 111671167352865 0 1 4 5 10 11 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) r6_9 (r9_0 G r0_9))
                    · rcases e3 G with r0_5|b0_5
                      · exact Or.inl (fast9 113903877161025 0 5 4 1 7 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) (r4_1 G r1_4) r1_7 r7_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                      · exact Or.inr (fast10 76381810143745 0 2 3 11 10 6 9 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_11 (b11_10 G) (b10_6 G b6_10) b6_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_0 G b0_5))
                  · rcases e48 G with r6_8|b6_8
                    · exact Or.inl (fast9 93013542961185 0 1 5 10 11 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) r6_8 (r8_9 G) (r9_0 G r0_9))
                    · exact Or.inr (fast10 148730523392545 0 1 4 9 8 6 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_9 (b9_8 G) (b8_6 G b6_8) b6_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                · exact Or.inr (fast10 148447060859425 0 1 8 4 5 6 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_4 G b4_8) (b4_5 G) b5_6 b6_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
          · exact Or.inr (fast10 186113959801345 0 2 3 9 8 4 5 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_6 b6_10 (b10_11 G) (b11_0 G b0_11))
        · exact Or.inr (fast10 57754509548065 0 1 11 10 6 4 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_6 G b6_10) (b6_4 G b4_6) b4_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))

theorem b910_670 (b0_2 : G.blue 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (r1_5 : G.red 1 5) (b3_9 : G.blue 3 9) (r7_11 : G.red 7 11) (r1_7 : G.red 1 7) (b4_9 : G.blue 4 9) (r5_10 : G.red 5 10) (b0_9 : G.blue 0 9) (r1_11 : G.red 1 11) (r6_9 : G.red 6 9) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e38 G with r4_8|b4_8
  · exact Or.inl (fast9 167422715101200 1 7 6 9 8 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_7 (r7_6 G) r6_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) r5_10 (r10_11 G) (r11_1 G r1_11))
  · rcases e2 G with r0_4|b0_4
    · exact Or.inl (fast9 8066829975585 0 1 7 6 9 8 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_9 (r9_8 G) r8_10 (r10_5 G r5_10) (r5_4 G) (r4_0 G r0_4))
    · rcases e47 G with r5_11|b5_11
      · rcases e25 G with r2_9|b2_9
        · rcases e28 G with r3_4|b3_4
          · exact Or.inl (fast9 158744258495760 1 5 4 3 2 9 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_9 (r9_6 G r6_9) (r6_7 G) r7_11 (r11_1 G r1_11))
          · rcases e1 G with r0_3|b0_3
            · exact Or.inl (fast9 70851226540065 0 1 5 11 7 6 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_11 (r11_7 G r7_11) (r7_6 G) r6_9 (r9_2 G r2_9) (r2_3 G) (r3_0 G r0_3))
            · rcases e29 G with r3_5|b3_5
              · exact Or.inl (fast9 148805854966800 1 5 3 2 9 8 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_3 G r3_5) (r3_2 G) r2_9 (r9_8 G) r8_10 (r10_11 G) (r11_7 G r7_11) (r7_1 G r1_7))
              · rcases e20 G with r2_4|b2_4
                · exact Or.inl (fast9 148805855151120 1 5 4 2 9 8 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) (r4_2 G r2_4) r2_9 (r9_8 G) r8_10 (r10_11 G) (r11_7 G r7_11) (r7_1 G r1_7))
                · rcases e43 G with r5_7|b5_7
                  · rcases e11 G with r1_3|b1_3
                    · exact Or.inl (fast9 167402347176720 1 3 2 9 6 7 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_9 (r9_6 G r6_9) (r6_7 G) (r7_5 G r5_7) r5_10 (r10_11 G) (r11_1 G r1_11))
                    · rcases e57 G with r8_11|b8_11
                      · rcases e30 G with r3_6|b3_6
                        · exact Or.inl (fast9 158845945009680 1 5 7 6 3 2 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 r5_7 (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_9 (r9_8 G) r8_11 (r11_1 G r1_11))
                        · rcases e8 G with r0_10|b0_10
                          · exact Or.inl (fast9 151076635410465 0 1 5 7 6 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_7 (r7_6 G) r6_9 (r9_8 G) r8_11 (r11_10 G) (r10_0 G r0_10))
                          · rcases e23 G with r2_7|b2_7
                            · rcases e41 G with r4_11|b4_11
                              · exact Or.inl (fast9 76375526672400 1 5 4 11 10 8 9 2 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9) r2_7 (r7_1 G r1_7))
                              · rcases e52 G with r7_8|b7_8
                                · rcases e4 G with r0_6|b0_6
                                  · exact Or.inl (fast9 95139048456225 0 1 5 7 11 10 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_7 r7_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_6 G r6_9) (r6_0 G r0_6))
                                  · rcases e54 G with r7_10|b7_10
                                    · rcases e16 G with r1_8|b1_8
                                      · rcases e34 G with r3_10|b3_10
                                        · exact Or.inl (fast9 167470239348240 1 5 7 6 9 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 r5_7 (r7_6 G) r6_9 (r9_2 G r2_9) (r2_3 G) r3_10 (r10_11 G) (r11_1 G r1_11))
                                        · rcases e5 G with r0_7|b0_7
                                          · exact Or.inl (fast9 92868201941025 0 1 5 10 11 8 9 2 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_2 G r2_9) r2_7 (r7_0 G r0_7))
                                          · rcases e22 G with r2_6|b2_6
                                            · exact Or.inl (fast9 167569023567120 1 5 7 6 2 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 r5_7 (r7_6 G) (r6_2 G r2_6) r2_9 (r9_8 G) r8_10 (r10_11 G) (r11_1 G r1_11))
                                            · exact Or.inr (fast10 169767760057345 0 7 6 2 3 9 8 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_9 (b9_8 G) (b8_4 G b4_8) b4_11 (b11_10 G) (b10_0 G b0_10))
                                      · rcases e31 G with r3_7|b3_7
                                        · exact Or.inl (fast9 167568956474640 1 5 7 3 2 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 r5_7 (r7_3 G r3_7) (r3_2 G) r2_9 (r9_8 G) r8_10 (r10_11 G) (r11_1 G r1_11))
                                        · exact Or.inr (fast10 169614282084385 0 1 8 9 3 7 6 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_3 G b3_9) b3_7 (b7_6 G) (b6_4 G b4_6) b4_11 (b11_10 G) (b10_0 G b0_10))
                                    · exact Or.inr (fast10 130469631373345 0 1 3 6 7 10 11 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_6 (b6_7 G) b7_10 (b10_11 G) (b11_4 G b4_11) b4_8 (b8_9 G) (b9_0 G b0_9))
                                · exact Or.inr (fast10 169833006641185 0 1 3 6 7 8 9 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_6 (b6_7 G) b7_8 (b8_9 G) (b9_4 G b4_9) b4_11 (b11_10 G) (b10_0 G b0_10))
                            · rcases e41 G with r4_11|b4_11
                              · exact Or.inl (fast9 76375660888080 1 5 4 11 10 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_1 G r1_7))
                              · rcases e10 G with r1_2|b1_2
                                · rcases e48 G with r6_8|b6_8
                                  · exact Or.inl (fast9 167350807560720 1 2 9 8 6 7 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 r2_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_5 G r5_7) r5_10 (r10_11 G) (r11_1 G r1_11))
                                  · exact Or.inr (fast10 169356298826785 0 1 3 2 7 6 8 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_7 (b7_6 G) b6_8 (b8_4 G b4_8) b4_11 (b11_10 G) (b10_0 G b0_10))
                                · exact Or.inr (fast10 727014990625 0 1 2 7 6 3 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_7 (b7_6 G) (b6_3 G b3_6) b3_5 (b5_4 G) b4_8 (b8_9 G) (b9_0 G b0_9))
                      · rcases e5 G with r0_7|b0_7
                        · exact Or.inl (fast9 76375661740065 0 1 5 11 10 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_0 G r0_7))
                        · rcases e34 G with r3_10|b3_10
                          · exact Or.inl (fast9 167470239348240 1 5 7 6 9 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 r5_7 (r7_6 G) r6_9 (r9_2 G r2_9) (r2_3 G) r3_10 (r10_11 G) (r11_1 G r1_11))
                          · exact Or.inr (fast10 92868618760225 0 1 3 10 11 8 9 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_4 G b4_9) b4_6 (b6_7 G) (b7_0 G b0_7))
                  · rcases e10 G with r1_2|b1_2
                    · rcases e14 G with r1_6|b1_6
                      · rcases e30 G with r3_6|b3_6
                        · exact Or.inl (fast9 148803513496080 1 2 3 6 9 8 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_6 r6_9 (r9_8 G) r8_10 (r10_11 G) (r11_5 G r5_11) (r5_1 G r1_5))
                        · rcases e9 G with r0_11|b0_11
                          · exact Or.inl (fast9 163163780677665 0 1 5 10 8 9 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_10 (r10_8 G r8_10) (r8_9 G) (r9_6 G r6_9) (r6_7 G) r7_11 (r11_0 G r0_11))
                          · rcases e34 G with r3_10|b3_10
                            · exact Or.inl (fast9 163163777544720 1 2 3 10 8 9 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_10 (r10_8 G r8_10) (r8_9 G) (r9_6 G r6_9) (r6_7 G) r7_11 (r11_1 G r1_11))
                            · exact Or.inr (fast10 185969522540545 0 9 8 4 5 7 6 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_7 (b7_6 G) (b6_3 G b3_6) b3_10 (b10_11 G) (b11_0 G b0_11))
                      · exact Or.inr (fast10 726979340065 0 1 6 7 5 3 2 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_5 G b5_7) (b5_3 G b3_5) (b3_2 G) b2_4 b4_8 (b8_9 G) (b9_0 G b0_9))
                    · exact Or.inr (fast10 727583310625 0 1 2 3 5 7 6 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 b5_7 (b7_6 G) (b6_4 G b4_6) b4_8 (b8_9 G) (b9_0 G b0_9))
        · rcases e9 G with r0_11|b0_11
          · exact Or.inl (fast9 163163780677665 0 1 5 10 8 9 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_10 (r10_8 G r8_10) (r8_9 G) (r9_6 G r6_9) (r6_7 G) r7_11 (r11_0 G r0_11))
          · rcases e31 G with r3_7|b3_7
            · rcases e10 G with r1_2|b1_2
              · exact Or.inl (fast9 9239641731600 1 2 3 7 6 9 8 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_7 (r7_6 G) r6_9 (r9_8 G) r8_10 (r10_5 G r5_10) (r5_1 G r1_5))
              · rcases e54 G with r7_10|b7_10
                · rcases e50 G with r6_10|b6_10
                  · rcases e20 G with r2_4|b2_4
                    · exact Or.inl (fast9 167127497790480 1 5 4 2 3 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_7 (r7_6 G) r6_10 (r10_11 G) (r11_1 G r1_11))
                    · rcases e6 G with r0_8|b0_8
                      · exact Or.inl (fast9 92949118451745 0 1 5 10 11 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) r6_9 (r9_8 G) (r8_0 G r0_8))
                      · rcases e29 G with r3_5|b3_5
                        · exact Or.inl (fast9 167569308790800 1 5 3 7 6 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_3 G r3_5) r3_7 (r7_6 G) r6_9 (r9_8 G) r8_10 (r10_11 G) (r11_1 G r1_11))
                        · rcases e5 G with r0_7|b0_7
                          · exact Or.inl (fast9 76375661740065 0 1 5 11 10 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_0 G r0_7))
                          · rcases e40 G with r4_10|b4_10
                            · exact Or.inl (fast9 163163779825680 1 5 4 10 8 9 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_10 (r10_8 G r8_10) (r8_9 G) (r9_6 G r6_9) (r6_7 G) r7_11 (r11_1 G r1_11))
                            · rcases e27 G with r2_11|b2_11
                              · exact Or.inl (fast9 166396503793920 2 3 7 6 9 8 10 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) r6_9 (r9_8 G) r8_10 (r10_5 G r5_10) r5_11 (r11_2 G r2_11))
                              · exact Or.inr (fast10 76527735046945 0 1 2 11 10 4 5 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) (b5_3 G b3_5) b3_9 (b9_8 G) (b8_0 G b0_8))
                  · exact Or.inr (fast10 186186966975265 0 1 2 3 9 8 4 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_9 (b9_8 G) (b8_4 G b4_8) b4_6 b6_10 (b10_11 G) (b11_0 G b0_11))
                · exact Or.inr (fast10 186163327812385 0 1 2 3 9 4 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_9 (b9_4 G b4_9) b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
            · rcases e26 G with r2_10|b2_10
              · rcases e42 G with r5_6|b5_6
                · rcases e1 G with r0_3|b0_3
                  · exact Or.inl (fast9 113251110131745 0 1 5 6 7 11 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_6 (r6_7 G) r7_11 (r11_10 G) (r10_2 G r2_10) (r2_3 G) (r3_0 G r0_3))
                  · rcases e32 G with r3_8|b3_8
                    · exact Or.inl (fast9 167422172620560 1 5 6 9 8 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 r5_6 r6_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) r2_10 (r10_11 G) (r11_1 G r1_11))
                    · rcases e40 G with r4_10|b4_10
                      · exact Or.inl (fast9 163163779825680 1 5 4 10 8 9 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_10 (r10_8 G r8_10) (r8_9 G) (r9_6 G r6_9) (r6_7 G) r7_11 (r11_1 G r1_11))
                      · rcases e24 G with r2_8|b2_8
                        · exact Or.inl (fast9 57683963020560 1 5 11 10 2 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 r5_11 (r11_10 G) (r10_2 G r2_10) r2_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_1 G r1_7))
                        · exact Or.inr (fast10 185969517548545 0 9 8 2 3 7 6 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) b4_10 (b10_11 G) (b11_0 G b0_11))
                · rcases e40 G with r4_10|b4_10
                  · exact Or.inl (fast9 163163779825680 1 5 4 10 8 9 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_10 (r10_8 G r8_10) (r8_9 G) (r9_6 G r6_9) (r6_7 G) r7_11 (r11_1 G r1_11))
                  · exact Or.inr (fast10 185956354769665 0 9 2 3 7 6 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_9 (b9_2 G b2_9) (b2_3 G) b3_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_10 (b10_11 G) (b11_0 G b0_11))
              · exact Or.inr (fast10 185969483741185 0 9 8 4 6 7 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_9 (b9_8 G) (b8_4 G b4_8) b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_10 (b10_11 G) (b11_0 G b0_11))
      · rcases e26 G with r2_10|b2_10
        · rcases e31 G with r3_7|b3_7
          · rcases e1 G with r0_3|b0_3
            · exact Or.inl (fast9 4834106314785 0 1 5 10 8 9 6 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_10 (r10_8 G r8_10) (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_3 G r3_7) (r3_0 G r0_3))
            · rcases e18 G with r1_10|b1_10
              · rcases e20 G with r2_4|b2_4
                · exact Or.inl (fast9 6006916711440 1 5 4 2 10 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) (r4_2 G r2_4) r2_10 (r10_8 G r8_10) (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_1 G r1_7))
                · rcases e14 G with r1_6|b1_6
                  · rcases e28 G with r3_4|b3_4
                    · exact Or.inl (fast9 7177043658000 1 5 4 3 2 10 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_10 (r10_8 G r8_10) (r8_9 G) (r9_6 G r6_9) (r6_1 G r1_6))
                    · rcases e52 G with r7_8|b7_8
                      · exact Or.inl (fast9 167350481479440 1 6 9 8 7 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 r6_9 (r9_8 G) (r8_7 G r7_8) (r7_3 G r3_7) (r3_2 G) r2_10 (r10_11 G) (r11_1 G r1_11))
                      · rcases e9 G with r0_11|b0_11
                        · exact Or.inl (fast9 163163780677665 0 1 5 10 8 9 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_10 (r10_8 G r8_10) (r8_9 G) (r9_6 G r6_9) (r6_7 G) r7_11 (r11_0 G r0_11))
                        · exact Or.inr (fast10 176219951215105 0 2 3 9 8 7 6 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_11 (b11_0 G b0_11))
                  · rcases e57 G with r8_11|b8_11
                    · exact Or.inl (fast9 161045536588560 1 10 2 3 7 6 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_10 (r10_2 G r2_10) (r2_3 G) r3_7 (r7_6 G) r6_9 (r9_8 G) r8_11 (r11_1 G r1_11))
                    · exact Or.inr (fast10 106132992727585 0 1 6 4 5 11 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) b5_11 (b11_8 G b8_11) (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
              · exact Or.inr (fast10 74247105321505 0 1 10 11 5 4 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
          · rcases e18 G with r1_10|b1_10
            · rcases e57 G with r8_11|b8_11
              · rcases e32 G with r3_8|b3_8
                · exact Or.inl (fast9 3807893279760 1 5 10 2 3 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 r5_10 (r10_2 G r2_10) (r2_3 G) r3_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_1 G r1_7))
                · rcases e8 G with r0_10|b0_10
                  · rcases e14 G with r1_6|b1_6
                    · rcases e37 G with r4_7|b4_7
                      · exact Or.inl (fast9 10412446973985 0 1 5 4 7 6 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_7 (r7_6 G) r6_9 (r9_8 G) r8_10 (r10_0 G r0_10))
                      · rcases e1 G with r0_3|b0_3
                        · exact Or.inl (fast9 95684405532705 0 1 6 7 11 8 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_11 (r11_8 G r8_11) r8_10 (r10_2 G r2_10) (r2_3 G) (r3_0 G r0_3))
                        · rcases e30 G with r3_6|b3_6
                          · exact Or.inl (fast9 63033040730145 0 1 11 8 9 6 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_8 G r8_11) (r8_9 G) (r9_6 G r6_9) (r6_3 G r3_6) (r3_2 G) r2_10 (r10_0 G r0_10))
                          · rcases e54 G with r7_10|b7_10
                            · rcases e41 G with r4_11|b4_11
                              · exact Or.inl (fast9 115745132838945 0 1 6 9 8 11 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_9 (r9_8 G) r8_11 (r11_4 G r4_11) (r4_5 G) r5_10 (r10_0 G r0_10))
                              · rcases e50 G with r6_10|b6_10
                                · rcases e28 G with r3_4|b3_4
                                  · exact Or.inl (fast9 164929011402000 1 5 4 3 2 10 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_10 (r10_6 G r6_10) (r6_7 G) r7_11 (r11_1 G r1_11))
                                  · rcases e10 G with r1_2|b1_2
                                    · rcases e35 G with r3_11|b3_11
                                      · exact Or.inl (fast9 98363475247905 0 1 2 3 11 8 9 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_11 (r11_8 G r8_11) (r8_9 G) (r9_6 G r6_9) r6_10 (r10_0 G r0_10))
                                      · rcases e34 G with r3_10|b3_10
                                        · exact Or.inl (fast9 163244559839760 1 2 3 10 7 6 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_10 (r10_7 G r7_10) (r7_6 G) r6_9 (r9_8 G) r8_11 (r11_1 G r1_11))
                                        · rcases e5 G with r0_7|b0_7
                                          · exact Or.inl (fast9 92868333011745 0 1 2 10 11 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_0 G r0_7))
                                          · exact Or.inr (fast10 111777118961665 0 7 6 3 10 11 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 (b7_6 G) (b6_3 G b3_6) b3_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_8 (b8_9 G) (b9_0 G b0_9))
                                    · rcases e44 G with r5_8|b5_8
                                      · exact Or.inl (fast9 150995853115425 0 1 5 8 9 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) r7_11 (r11_10 G) (r10_0 G r0_10))
                                      · exact Or.inr (fast10 727552836385 0 1 2 3 6 7 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_8 (b8_9 G) (b9_0 G b0_9))
                                · exact Or.inr (fast10 111776598864385 0 2 3 6 10 11 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_6 b6_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_8 (b8_9 G) (b9_0 G b0_9))
                            · exact Or.inr (fast10 130430985122305 0 2 3 6 7 10 11 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_6 (b6_7 G) b7_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_9 (b9_0 G b0_9))
                    · rcases e21 G with r2_5|b2_5
                      · exact Or.inl (fast9 92868335108880 1 5 2 10 11 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_2 G r2_5) r2_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_1 G r1_7))
                      · exact Or.inr (fast10 726981432865 0 1 6 7 3 2 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_5 (b5_4 G) b4_8 (b8_9 G) (b9_0 G b0_9))
                  · exact Or.inr (fast10 169476566237185 0 9 8 3 7 6 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_9 (b9_8 G) (b8_3 G b3_8) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_11 (b11_10 G) (b10_0 G b0_10))
              · exact Or.inr (fast10 141464503202305 0 2 3 7 6 4 5 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_11 (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
            · exact Or.inr (fast10 73669549660705 0 1 10 11 5 4 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
        · rcases e11 G with r1_3|b1_3
          · rcases e31 G with r3_7|b3_7
            · rcases e5 G with r0_7|b0_7
              · rcases e16 G with r1_8|b1_8
                · rcases e20 G with r2_4|b2_4
                  · exact Or.inl (fast9 148436492301345 0 1 3 2 4 5 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_4 (r4_5 G) r5_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
                  · rcases e25 G with r2_9|b2_9
                    · exact Or.inl (fast9 148805852869665 0 1 3 2 9 8 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_9 (r9_8 G) r8_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
                    · rcases e22 G with r2_6|b2_6
                      · exact Or.inl (fast9 148805919974160 1 3 2 6 9 8 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_6 r6_9 (r9_8 G) r8_10 (r10_11 G) (r11_7 G r7_11) (r7_1 G r1_7))
                      · rcases e4 G with r0_6|b0_6
                        · exact Or.inl (fast9 95139045322785 0 1 3 7 11 10 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_7 r7_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_6 G r6_9) (r6_0 G r0_6))
                        · rcases e34 G with r3_10|b3_10
                          · rcases e32 G with r3_8|b3_8
                            · exact Or.inl (fast9 4907405955105 0 1 5 10 3 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_10 (r10_3 G r3_10) r3_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_0 G r0_7))
                            · exact Or.inr (fast10 95283887441665 0 6 4 5 11 10 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_6 (b6_4 G b4_6) (b4_5 G) b5_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_8 (b8_9 G) (b9_0 G b0_9))
                          · exact Or.inr (fast10 111776565314305 0 6 2 3 10 11 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_6 (b6_2 G b2_6) (b2_3 G) b3_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_8 (b8_9 G) (b9_0 G b0_9))
                · exact Or.inr (fast10 113949782874145 0 1 8 4 5 11 10 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_4 G b4_8) (b4_5 G) b5_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_9 (b9_0 G b0_9))
              · exact Or.inr (fast10 113937485174785 0 7 6 4 5 11 10 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_9 (b9_0 G b0_9))
            · rcases e4 G with r0_6|b0_6
              · rcases e52 G with r7_8|b7_8
                · exact Or.inl (fast9 92940562071585 0 1 5 10 11 7 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_10 (r10_11 G) (r11_7 G r7_11) r7_8 (r8_9 G) (r9_6 G r6_9) (r6_0 G r0_6))
                · exact Or.inr (fast10 74395399094785 0 2 10 11 5 4 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 b2_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_6 (b6_7 G) b7_8 (b8_9 G) (b9_0 G b0_9))
              · exact Or.inr (fast10 130430414701825 0 6 7 3 2 10 11 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_9 (b9_0 G b0_9))
          · exact Or.inr (fast10 111776531756065 0 1 3 2 10 11 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_8 (b8_9 G) (b9_0 G b0_9))

theorem b910_671 (b0_2 : G.blue 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (r1_5 : G.red 1 5) (b3_9 : G.blue 3 9) (r7_11 : G.red 7 11) (r1_7 : G.red 1 7) (b4_9 : G.blue 4 9) (r5_10 : G.red 5 10) (b0_9 : G.blue 0 9) (r1_11 : G.red 1 11) (b6_9 : G.blue 6 9) (r2_9 : G.red 2 9) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e30 G with r3_6|b3_6
  · exact Or.inl (fast9 3661864400400 1 5 10 8 9 2 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 r5_10 (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_6 (r6_7 G) (r7_1 G r1_7))
  · rcases e47 G with r5_11|b5_11
    · rcases e1 G with r0_3|b0_3
      · exact Or.inl (fast9 76373111642145 0 1 5 11 10 8 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9) (r2_3 G) (r3_0 G r0_3))
      · rcases e28 G with r3_4|b3_4
        · exact Or.inl (fast9 167568151364880 1 5 4 3 2 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_9 (r9_8 G) r8_10 (r10_11 G) (r11_1 G r1_11))
        · rcases e43 G with r5_7|b5_7
          · rcases e22 G with r2_6|b2_6
            · exact Or.inl (fast9 167569023567120 1 5 7 6 2 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 r5_7 (r7_6 G) (r6_2 G r2_6) r2_9 (r9_8 G) r8_10 (r10_11 G) (r11_1 G r1_11))
            · rcases e11 G with r1_3|b1_3
              · exact Or.inl (fast9 130041149137680 1 3 2 9 8 10 11 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_9 (r9_8 G) r8_10 (r10_11 G) (r11_5 G r5_11) r5_7 (r7_1 G r1_7))
              · rcases e52 G with r7_8|b7_8
                · rcases e29 G with r3_5|b3_5
                  · exact Or.inl (fast9 148805854966800 1 5 3 2 9 8 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_3 G r3_5) (r3_2 G) r2_9 (r9_8 G) r8_10 (r10_11 G) (r11_7 G r7_11) (r7_1 G r1_7))
                  · rcases e20 G with r2_4|b2_4
                    · exact Or.inl (fast9 148805855151120 1 5 4 2 9 8 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) (r4_2 G r2_4) r2_9 (r9_8 G) r8_10 (r10_11 G) (r11_7 G r7_11) (r7_1 G r1_7))
                    · rcases e23 G with r2_7|b2_7
                      · rcases e16 G with r1_8|b1_8
                        · rcases e34 G with r3_10|b3_10
                          · exact Or.inl (fast9 167487352108560 1 5 7 8 9 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 r5_7 r7_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_10 (r10_11 G) (r11_1 G r1_11))
                          · rcases e9 G with r0_11|b0_11
                            · exact Or.inl (fast9 167569225942305 0 1 5 7 2 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_7 (r7_2 G r2_7) r2_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                            · rcases e37 G with r4_7|b4_7
                              · exact Or.inl (fast9 167569225090320 1 5 4 7 2 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_7 (r7_2 G r2_7) r2_9 (r9_8 G) r8_10 (r10_11 G) (r11_1 G r1_11))
                              · rcases e6 G with r0_8|b0_8
                                · exact Or.inl (fast9 92949001013025 0 1 5 10 11 7 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_10 (r10_11 G) (r11_7 G r7_11) (r7_2 G r2_7) r2_9 (r9_8 G) (r8_0 G r0_8))
                                · exact Or.inr (fast10 186033656596225 0 8 9 4 7 6 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_8 (b8_9 G) (b9_4 G b4_9) b4_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_10 (b10_11 G) (b11_0 G b0_11))
                        · rcases e5 G with r0_7|b0_7
                          · exact Or.inl (fast9 76375527524385 0 1 5 11 10 8 9 2 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9) r2_7 (r7_0 G r0_7))
                          · exact Or.inr (fast10 290604931105 0 1 8 9 3 5 4 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_3 G b3_9) b3_5 (b5_4 G) (b4_2 G b2_4) b2_6 (b6_7 G) (b7_0 G b0_7))
                      · rcases e48 G with r6_8|b6_8
                        · rcases e41 G with r4_11|b4_11
                          · rcases e8 G with r0_10|b0_10
                            · exact Or.inl (fast9 97892626071585 0 1 5 4 11 7 6 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_7 G r7_11) (r7_6 G) r6_8 r8_10 (r10_0 G r0_10))
                            · rcases e27 G with r2_11|b2_11
                              · exact Or.inl (fast9 70813678241040 1 5 4 11 2 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_11 (r11_2 G r2_11) r2_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_1 G r1_7))
                              · exact Or.inr (fast10 169326774925345 0 1 3 5 4 6 7 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_5 (b5_4 G) b4_6 (b6_7 G) (b7_2 G b2_7) b2_11 (b11_10 G) (b10_0 G b0_10))
                          · rcases e8 G with r0_10|b0_10
                            · rcases e58 G with r9_10|b9_10
                              · exact Or.inl (fast9 80845615398945 0 1 5 11 7 6 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_11 (r11_7 G r7_11) (r7_6 G) r6_8 (r8_9 G) r9_10 (r10_0 G r0_10))
                              · exact Or.inr (fast10 151321731085345 0 1 3 2 7 6 4 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_7 (b7_6 G) (b6_4 G b4_6) b4_11 (b11_10 G) (b10_9 G b9_10) (b9_0 G b0_9))
                            · exact Or.inr (fast10 169807270392865 0 1 3 2 7 6 9 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_7 (b7_6 G) b6_9 (b9_4 G b4_9) b4_11 (b11_10 G) (b10_0 G b0_10))
                        · exact Or.inr (fast10 727867274785 0 1 3 5 4 2 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_5 (b5_4 G) (b4_2 G b2_4) b2_7 (b7_6 G) b6_8 (b8_9 G) (b9_0 G b0_9))
                · rcases e29 G with r3_5|b3_5
                  · exact Or.inl (fast9 148805854966800 1 5 3 2 9 8 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_3 G r3_5) (r3_2 G) r2_9 (r9_8 G) r8_10 (r10_11 G) (r11_7 G r7_11) (r7_1 G r1_7))
                  · exact Or.inr (fast10 444684646945 0 1 3 5 4 9 8 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_5 (b5_4 G) b4_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_2 G b2_6) (b2_0 G b0_2))
          · rcases e16 G with r1_8|b1_8
            · rcases e22 G with r2_6|b2_6
              · exact Or.inl (fast9 74257134520080 1 5 10 11 7 6 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 r5_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_2 G r2_6) r2_9 (r9_8 G) (r8_1 G r1_8))
              · rcases e8 G with r0_10|b0_10
                · rcases e35 G with r3_11|b3_11
                  · exact Or.inl (fast9 80779748070945 0 1 5 11 3 2 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_11 (r11_3 G r3_11) (r3_2 G) r2_9 (r9_8 G) r8_10 (r10_0 G r0_10))
                  · rcases e50 G with r6_10|b6_10
                    · rcases e20 G with r2_4|b2_4
                      · exact Or.inl (fast9 150920863548705 0 1 8 9 2 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_2 G r2_9) r2_4 (r4_5 G) r5_11 (r11_10 G) (r10_0 G r0_10))
                      · rcases e57 G with r8_11|b8_11
                        · rcases e31 G with r3_7|b3_7
                          · exact Or.inl (fast9 151076279960865 0 1 7 3 2 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_9 (r9_8 G) r8_11 (r11_10 G) (r10_0 G r0_10))
                          · rcases e40 G with r4_10|b4_10
                            · rcases e29 G with r3_5|b3_5
                              · exact Or.inl (fast9 151075477800225 0 1 5 3 2 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_9 (r9_8 G) r8_11 (r11_10 G) (r10_0 G r0_10))
                              · rcases e11 G with r1_3|b1_3
                                · exact Or.inl (fast9 133410282550305 0 1 3 2 9 8 11 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_9 (r9_8 G) r8_11 (r11_5 G r5_11) r5_10 (r10_0 G r0_10))
                                · rcases e6 G with r0_8|b0_8
                                  · exact Or.inl (fast9 146275684319265 0 1 5 4 10 6 7 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_6 G r6_10) (r6_7 G) r7_11 (r11_8 G r8_11) (r8_0 G r0_8))
                                  · exact Or.inr (fast10 663444861985 0 1 3 2 4 5 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_4 (b4_5 G) b5_7 (b7_6 G) b6_9 (b9_8 G) (b8_0 G b0_8))
                            · exact Or.inr (fast10 76555803308545 0 2 3 11 10 4 5 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_7 (b7_6 G) b6_9 (b9_0 G b0_9))
                        · rcases e18 G with r1_10|b1_10
                          · rcases e34 G with r3_10|b3_10
                            · exact Or.inl (fast9 165143757476880 1 8 9 2 3 10 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_10 (r10_6 G r6_10) (r6_7 G) r7_11 (r11_1 G r1_11))
                            · exact Or.inr (fast10 74103663304960 2 3 10 11 8 9 4 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_7 (b7_6 G) (b6_2 G b2_6))
                          · exact Or.inr (fast10 73669585295905 0 1 10 11 3 4 5 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_3 G b3_11) b3_4 (b4_5 G) b5_7 (b7_6 G) (b6_2 G b2_6) (b2_0 G b0_2))
                    · exact Or.inr (fast10 76555485786625 0 2 3 11 10 6 7 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_9 (b9_0 G b0_9))
                · rcases e35 G with r3_11|b3_11
                  · rcases e12 G with r1_4|b1_4
                    · exact Or.inl (fast9 163161515919120 1 4 5 10 8 9 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) r5_10 (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_11 (r11_1 G r1_11))
                    · rcases e57 G with r8_11|b8_11
                      · rcases e48 G with r6_8|b6_8
                        · exact Or.inl (fast9 53221492016400 1 5 11 3 2 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 r5_11 (r11_3 G r3_11) (r3_2 G) r2_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_1 G r1_7))
                        · exact Or.inr (fast10 581267855905 0 1 4 5 7 6 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_7 (b7_6 G) b6_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                      · exact Or.inr (fast10 169840287630625 0 1 4 3 2 6 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_3 G b3_4) (b3_2 G) b2_6 b6_9 (b9_8 G) b8_11 (b11_10 G) (b10_0 G b0_10))
                  · exact Or.inr (fast10 169463676897025 0 9 4 5 7 6 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_9 (b9_4 G b4_9) (b4_5 G) b5_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_11 (b11_10 G) (b10_0 G b0_10))
            · exact Or.inr (fast10 289782733345 0 1 8 9 4 5 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
    · rcases e52 G with r7_8|b7_8
      · rcases e18 G with r1_10|b1_10
        · rcases e28 G with r3_4|b3_4
          · exact Or.inl (fast9 158774205826320 1 5 4 3 2 9 8 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_9 (r9_8 G) (r8_7 G r7_8) r7_11 (r11_1 G r1_11))
          · rcases e8 G with r0_10|b0_10
            · rcases e20 G with r2_4|b2_4
              · exact Or.inl (fast9 10257196058145 0 1 7 8 9 2 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_8 (r8_9 G) (r9_2 G r2_9) r2_4 (r4_5 G) r5_10 (r10_0 G r0_10))
              · rcases e29 G with r3_5|b3_5
                · exact Or.inl (fast9 10257195628065 0 1 7 8 9 2 3 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_5 r5_10 (r10_0 G r0_10))
                · rcases e50 G with r6_10|b6_10
                  · rcases e11 G with r1_3|b1_3
                    · exact Or.inl (fast9 10266985116705 0 1 3 2 9 8 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) r6_10 (r10_0 G r0_10))
                    · rcases e54 G with r7_10|b7_10
                      · rcases e1 G with r0_3|b0_3
                        · exact Or.inl (fast9 4906198013985 0 1 5 10 7 8 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_10 (r10_7 G r7_10) r7_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) (r3_0 G r0_3))
                        · rcases e34 G with r3_10|b3_10
                          · exact Or.inl (fast9 63107028256545 0 1 11 7 8 9 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_7 G r7_11) r7_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_10 (r10_0 G r0_10))
                          · rcases e6 G with r0_8|b0_8
                            · rcases e23 G with r2_7|b2_7
                              · exact Or.inl (fast9 4988154677025 0 1 5 10 6 7 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_10 (r10_6 G r6_10) (r6_7 G) (r7_2 G r2_7) r2_9 (r9_8 G) (r8_0 G r0_8))
                              · exact Or.inr (fast10 92361533635105 0 1 3 10 11 5 4 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_6 (b6_7 G) (b7_2 G b2_7) (b2_0 G b0_2))
                            · exact Or.inr (fast10 93020542677025 0 1 3 10 11 5 4 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_6 b6_9 (b9_8 G) (b8_0 G b0_8))
                      · exact Or.inr (fast10 113939196424225 0 1 3 4 5 11 10 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_4 (b4_5 G) b5_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) b6_9 (b9_0 G b0_9))
                  · rcases e11 G with r1_3|b1_3
                    · exact Or.inl (fast9 151004339254305 0 1 3 2 9 8 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_9 (r9_8 G) (r8_7 G r7_8) r7_11 (r11_10 G) (r10_0 G r0_10))
                    · exact Or.inr (fast10 132628747727905 0 1 3 2 4 5 11 10 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_4 (b4_5 G) b5_11 (b11_10 G) (b10_6 G b6_10) b6_9 (b9_0 G b0_9))
            · rcases e48 G with r6_8|b6_8
              · rcases e10 G with r1_2|b1_2
                · exact Or.inl (fast9 132166437569040 1 2 9 8 6 7 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 r2_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) r7_11 (r11_10 G) (r10_5 G r5_10) (r5_1 G r1_5))
                · exact Or.inr (fast10 169737200288545 0 1 2 3 6 9 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_6 b6_9 (b9_4 G b4_9) (b4_5 G) b5_11 (b11_10 G) (b10_0 G b0_10))
              · exact Or.inr (fast10 169758658343425 0 2 3 6 8 9 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_6 b6_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_11 (b11_10 G) (b10_0 G b0_10))
        · exact Or.inr (fast10 74217157990945 0 1 10 11 5 4 6 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_6 b6_9 (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
      · rcases e18 G with r1_10|b1_10
        · rcases e35 G with r3_11|b3_11
          · rcases e8 G with r0_10|b0_10
            · exact Or.inl (fast9 80780550231585 0 1 7 11 3 2 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_3 G r3_11) (r3_2 G) r2_9 (r9_8 G) r8_10 (r10_0 G r0_10))
            · rcases e38 G with r4_8|b4_8
              · exact Or.inl (fast9 141100683851280 1 5 4 8 9 2 3 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_11 (r11_7 G r7_11) (r7_1 G r1_7))
              · exact Or.inr (fast10 169351978627585 0 2 3 6 7 8 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_6 (b6_7 G) b7_8 (b8_4 G b4_8) (b4_5 G) b5_11 (b11_10 G) (b10_0 G b0_10))
          · exact Or.inr (fast10 71096864223745 0 2 3 11 5 4 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_11 (b11_5 G b5_11) (b5_4 G) b4_6 (b6_7 G) b7_8 (b8_9 G) (b9_0 G b0_9))
        · exact Or.inr (fast10 74395399094305 0 1 10 11 5 4 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_6 (b6_7 G) b7_8 (b8_9 G) (b9_0 G b0_9))

theorem b910_672 (b0_2 : G.blue 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (r1_5 : G.red 1 5) (b3_9 : G.blue 3 9) (r7_11 : G.red 7 11) (r1_7 : G.red 1 7) (b4_9 : G.blue 4 9) (r5_10 : G.red 5 10) (b0_9 : G.blue 0 9) (r1_11 : G.red 1 11) (b6_9 : G.blue 6 9) (_b2_9 : G.blue 2 9) (r5_8 : G.red 5 8) (r3_6 : G.red 3 6) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e20 G with r2_4|b2_4
  · exact Or.inl (fast9 167126362375440 1 7 6 3 2 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_7 (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_4 (r4_5 G) r5_10 (r10_11 G) (r11_1 G r1_11))
  · rcases e24 G with r2_8|b2_8
    · exact Or.inl (fast9 167152131786000 1 7 6 3 2 8 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_7 (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_8 (r8_5 G r5_8) r5_10 (r10_11 G) (r11_1 G r1_11))
    · rcases e28 G with r3_4|b3_4
      · exact Or.inl (fast9 167156426031120 1 7 6 3 4 5 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_7 (r7_6 G) (r6_3 G r3_6) r3_4 (r4_5 G) r5_8 r8_10 (r10_11 G) (r11_1 G r1_11))
      · rcases e21 G with r2_5|b2_5
        · exact Or.inl (fast9 167156425704720 1 7 6 3 2 5 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_7 (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_5 r5_8 r8_10 (r10_11 G) (r11_1 G r1_11))
        · rcases e11 G with r1_3|b1_3
          · rcases e9 G with r0_11|b0_11
            · rcases e53 G with r7_9|b7_9
              · exact Or.inl (fast9 167569558351905 0 1 3 6 7 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_6 (r6_7 G) r7_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
              · rcases e43 G with r5_7|b5_7
                · exact Or.inl (fast9 167157247782945 0 1 3 6 7 5 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_6 (r6_7 G) (r7_5 G r5_7) r5_8 r8_10 (r10_11 G) (r11_0 G r0_11))
                · rcases e12 G with r1_4|b1_4
                  · exact Or.inl (fast9 94589197819920 1 3 6 7 11 10 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 r3_6 (r6_7 G) r7_11 (r11_10 G) (r10_8 G r8_10) (r8_5 G r5_8) (r5_4 G) (r4_1 G r1_4))
                  · rcases e32 G with r3_8|b3_8
                    · exact Or.inl (fast9 167152417001505 0 1 7 6 3 8 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_3 G r3_6) r3_8 (r8_5 G r5_8) r5_10 (r10_11 G) (r11_0 G r0_11))
                    · exact Or.inr (fast10 516843346465 0 1 4 5 7 6 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_7 (b7_6 G) b6_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
            · rcases e54 G with r7_10|b7_10
              · rcases e40 G with r4_10|b4_10
                · rcases e16 G with r1_8|b1_8
                  · exact Or.inl (fast9 94597787623440 1 3 6 7 11 10 4 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 r3_6 (r6_7 G) r7_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) r5_8 (r8_1 G r1_8))
                  · rcases e26 G with r2_10|b2_10
                    · exact Or.inl (fast9 162729988154640 1 5 4 10 2 3 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_10 (r10_2 G r2_10) (r2_3 G) r3_6 (r6_7 G) r7_11 (r11_1 G r1_11))
                    · exact Or.inr (fast10 186105235658785 0 1 8 9 3 4 5 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_3 G b3_9) b3_4 (b4_5 G) (b5_2 G b2_5) b2_10 (b10_11 G) (b11_0 G b0_11))
                · rcases e53 G with r7_9|b7_9
                  · exact Or.inl (fast9 167496266031120 1 3 6 7 9 8 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 r3_6 (r6_7 G) r7_9 (r9_8 G) (r8_5 G r5_8) r5_10 (r10_11 G) (r11_1 G r1_11))
                  · rcases e10 G with r1_2|b1_2
                    · exact Or.inl (fast9 113285476135440 1 2 3 6 7 11 10 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_6 (r6_7 G) r7_11 (r11_10 G) (r10_8 G r8_10) (r8_5 G r5_8) (r5_1 G r1_5))
                    · exact Or.inr (fast10 186162791072545 0 1 2 3 9 7 6 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_9 (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) b4_10 (b10_11 G) (b11_0 G b0_11))
              · exact Or.inr (fast10 185957174621185 0 9 3 2 5 4 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_9 (b9_3 G b3_9) (b3_2 G) b2_5 (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
          · rcases e5 G with r0_7|b0_7
            · rcases e35 G with r3_11|b3_11
              · exact Or.inl (fast9 111070407585825 0 1 5 8 10 11 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 r8_10 (r10_11 G) (r11_3 G r3_11) r3_6 (r6_7 G) (r7_0 G r0_7))
              · rcases e54 G with r7_10|b7_10
                · rcases e40 G with r4_10|b4_10
                  · rcases e26 G with r2_10|b2_10
                    · exact Or.inl (fast9 5500111713825 0 1 5 4 10 2 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_2 G r2_10) (r2_3 G) r3_6 (r6_7 G) (r7_0 G r0_7))
                    · rcases e6 G with r0_8|b0_8
                      · rcases e51 G with r6_11|b6_11
                        · exact Or.inl (fast9 94597535957025 0 1 7 6 11 10 4 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) r5_8 (r8_0 G r0_8))
                        · rcases e42 G with r5_6|b5_6
                          · exact Or.inl (fast9 61612470239265 0 1 11 7 6 5 4 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_7 G r7_11) (r7_6 G) (r6_5 G r5_6) (r5_4 G) r4_10 (r10_8 G r8_10) (r8_0 G r0_8))
                          · exact Or.inr (fast10 111737995605025 0 1 3 2 10 11 6 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_10 (b10_11 G) (b11_6 G b6_11) (b6_5 G b5_6) (b5_4 G) b4_9 (b9_0 G b0_9))
                      · exact Or.inr (fast10 76527735158305 0 1 3 11 10 2 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_11 (b11_10 G) (b10_2 G b2_10) b2_5 (b5_4 G) b4_9 (b9_8 G) (b8_0 G b0_8))
                  · exact Or.inr (fast10 76592159537185 0 1 3 11 10 4 5 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) (b5_2 G b2_5) b2_8 (b8_9 G) (b9_0 G b0_9))
                · exact Or.inr (fast10 75868040346145 0 1 3 11 10 7 6 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) (b2_0 G b0_2))
            · exact Or.inr (fast10 582661453345 0 1 3 4 5 2 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_4 (b4_5 G) (b5_2 G b2_5) b2_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))

theorem b910_673 (b0_2 : G.blue 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (r1_5 : G.red 1 5) (_b3_9 : G.blue 3 9) (r7_11 : G.red 7 11) (r1_7 : G.red 1 7) (b4_9 : G.blue 4 9) (r5_10 : G.red 5 10) (b0_9 : G.blue 0 9) (r1_11 : G.red 1 11) (b6_9 : G.blue 6 9) (b2_9 : G.blue 2 9) (r5_8 : G.red 5 8) (b3_6 : G.blue 3 6) (r4_11 : G.red 4 11) (r2_6 : G.red 2 6) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e32 G with r3_8|b3_8
  · exact Or.inl (fast9 158356039291920 1 7 6 2 3 8 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_7 (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_8 (r8_5 G r5_8) (r5_4 G) r4_11 (r11_1 G r1_11))
  · rcases e1 G with r0_3|b0_3
    · exact Or.inl (fast9 87962661722145 0 1 5 4 11 7 6 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_7 G r7_11) (r7_6 G) (r6_2 G r2_6) (r2_3 G) (r3_0 G r0_3))
    · rcases e18 G with r1_10|b1_10
      · rcases e28 G with r3_4|b3_4
        · exact Or.inl (fast9 150635075028240 1 5 4 3 2 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_6 (r6_7 G) r7_11 (r11_10 G) (r10_1 G r1_10))
        · rcases e34 G with r3_10|b3_10
          · exact Or.inl (fast9 80265793996560 1 5 4 11 7 6 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_11 (r11_7 G r7_11) (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_10 (r10_1 G r1_10))
          · rcases e16 G with r1_8|b1_8
            · rcases e29 G with r3_5|b3_5
              · exact Or.inl (fast9 131981746648080 1 5 3 2 6 7 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_3 G r3_5) (r3_2 G) r2_6 (r6_7 G) r7_11 (r11_10 G) (r10_8 G r8_10) (r8_1 G r1_8))
              · rcases e52 G with r7_8|b7_8
                · rcases e35 G with r3_11|b3_11
                  · exact Or.inl (fast9 70409666123280 1 5 4 11 3 2 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_11 (r11_3 G r3_11) (r3_2 G) r2_6 (r6_7 G) r7_8 (r8_1 G r1_8))
                  · rcases e11 G with r1_3|b1_3
                    · exact Or.inl (fast9 158356861362960 1 3 2 6 7 8 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_6 (r6_7 G) r7_8 (r8_5 G r5_8) (r5_4 G) r4_11 (r11_1 G r1_11))
                    · rcases e4 G with r0_6|b0_6
                      · exact Or.inl (fast9 94590366646305 0 1 5 4 11 10 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_10 G) (r10_8 G r8_10) (r8_7 G r7_8) (r7_6 G) (r6_0 G r0_6))
                      · rcases e10 G with r1_2|b1_2
                        · exact Or.inl (fast9 150655698666000 1 2 6 7 8 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 r2_6 (r6_7 G) r7_8 (r8_5 G r5_8) (r5_4 G) r4_11 (r11_10 G) (r10_1 G r1_10))
                        · rcases e5 G with r0_7|b0_7
                          · rcases e50 G with r6_10|b6_10
                            · exact Or.inl (fast9 113265137221665 0 1 8 5 4 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_5 G r5_8) (r5_4 G) r4_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_0 G r0_7))
                            · rcases e59 G with r9_11|b9_11
                              · exact Or.inl (fast9 109369467666465 0 1 10 5 4 11 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_5 G r5_10) (r5_4 G) r4_11 (r11_9 G r9_11) (r9_8 G) (r8_7 G r7_8) (r7_0 G r0_7))
                              · exact Or.inr (fast10 167813085283105 0 1 2 3 5 4 6 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 (b5_4 G) b4_6 b6_10 (b10_11 G) (b11_9 G b9_11) (b9_0 G b0_9))
                          · exact Or.inr (fast10 299195982625 0 1 2 9 8 3 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_9 (b9_8 G) (b8_3 G b3_8) b3_5 (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
                · rcases e17 G with r1_9|b1_9
                  · rcases e10 G with r1_2|b1_2
                    · exact Or.inl (fast9 88614897058320 1 2 6 7 11 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 r2_6 (r6_7 G) r7_11 (r11_4 G r4_11) (r4_5 G) r5_8 (r8_9 G) (r9_1 G r1_9))
                    · exact Or.inr (fast10 728120050465 0 1 2 3 5 4 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 (b5_4 G) b4_6 (b6_7 G) b7_8 (b8_9 G) (b9_0 G b0_9))
                  · exact Or.inr (fast10 224790026785 0 1 9 8 7 6 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
            · rcases e5 G with r0_7|b0_7
              · rcases e51 G with r6_11|b6_11
                · exact Or.inl (fast9 126463572836385 0 1 10 8 5 4 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_5 G r5_8) (r5_4 G) r4_11 (r11_6 G r6_11) (r6_7 G) (r7_0 G r0_7))
                · exact Or.inr (fast10 132229259172385 0 1 8 9 4 6 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_4 G b4_9) b4_6 b6_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
              · rcases e47 G with r5_11|b5_11
                · rcases e29 G with r3_5|b3_5
                  · exact Or.inl (fast9 150633686979600 1 7 6 2 3 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_7 (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_5 (r5_4 G) r4_11 (r11_10 G) (r10_1 G r1_10))
                  · exact Or.inr (fast10 290606048545 0 1 8 9 2 3 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_5 (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
                · exact Or.inr (fast10 111066402537505 0 1 8 3 10 11 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_3 G b3_8) b3_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
      · rcases e47 G with r5_11|b5_11
        · rcases e29 G with r3_5|b3_5
          · exact Or.inl (fast9 167156425708560 1 7 6 2 3 5 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_7 (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_5 r5_8 r8_10 (r10_11 G) (r11_1 G r1_11))
          · rcases e59 G with r9_11|b9_11
            · rcases e54 G with r7_10|b7_10
              · rcases e51 G with r6_11|b6_11
                · rcases e28 G with r3_4|b3_4
                  · exact Or.inl (fast9 167127749444880 1 5 4 3 2 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_6 (r6_7 G) r7_10 (r10_11 G) (r11_1 G r1_11))
                  · rcases e2 G with r0_4|b0_4
                    · exact Or.inl (fast9 88404193247265 0 1 7 6 11 9 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_11 (r11_9 G r9_11) (r9_8 G) (r8_5 G r5_8) (r5_4 G) (r4_0 G r0_4))
                    · rcases e35 G with r3_11|b3_11
                      · exact Or.inl (fast9 88251245291280 1 5 8 9 11 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 r5_8 (r8_9 G) r9_11 (r11_3 G r3_11) (r3_2 G) r2_6 (r6_7 G) (r7_1 G r1_7))
                      · rcases e5 G with r0_7|b0_7
                        · exact Or.inl (fast9 97201824202785 0 1 5 4 11 9 8 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_9 G r9_11) (r9_8 G) r8_10 (r10_7 G r7_10) (r7_0 G r0_7))
                        · exact Or.inr (fast10 74151151293985 0 1 10 11 3 2 9 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_9 (b9_4 G b4_9) b4_6 (b6_7 G) (b7_0 G b0_7))
                · exact Or.inr (fast10 74354565482785 0 1 10 11 6 4 5 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_6 G b6_11) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_9 (b9_0 G b0_9))
              · exact Or.inr (fast10 3986895046945 0 1 10 7 6 4 5 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_9 (b9_0 G b0_9))
            · exact Or.inr (fast10 74010985994785 0 1 10 11 9 6 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_9 G b9_11) (b9_6 G b6_9) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
        · exact Or.inr (fast10 74354596940065 0 1 10 11 5 4 6 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_6 (b6_3 G b3_6) (b3_2 G) b2_9 (b9_0 G b0_9))

theorem b910_674 (b0_2 : G.blue 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (r1_5 : G.red 1 5) (b3_9 : G.blue 3 9) (r7_11 : G.red 7 11) (r1_7 : G.red 1 7) (b4_9 : G.blue 4 9) (r5_10 : G.red 5 10) (b0_9 : G.blue 0 9) (r1_11 : G.red 1 11) (b6_9 : G.blue 6 9) (b2_9 : G.blue 2 9) (r5_8 : G.red 5 8) (b3_6 : G.blue 3 6) (r4_11 : G.red 4 11) (b2_6 : G.blue 2 6) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e8 G with r0_10|b0_10
  · rcases e53 G with r7_9|b7_9
    · exact Or.inl (fast9 98373544968225 0 1 5 4 11 7 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_7 G r7_11) r7_9 (r9_8 G) r8_10 (r10_0 G r0_10))
    · rcases e48 G with r6_8|b6_8
      · exact Or.inl (fast9 97892626071585 0 1 5 4 11 7 6 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_7 G r7_11) (r7_6 G) r6_8 r8_10 (r10_0 G r0_10))
      · rcases e29 G with r3_5|b3_5
        · rcases e23 G with r2_7|b2_7
          · exact Or.inl (fast9 150633905083425 0 1 7 2 3 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) (r2_3 G) r3_5 (r5_4 G) r4_11 (r11_10 G) (r10_0 G r0_10))
          · rcases e24 G with r2_8|b2_8
            · exact Or.inl (fast9 62706528053025 0 1 11 4 5 3 2 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_4 G r4_11) (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_8 r8_10 (r10_0 G r0_10))
            · rcases e11 G with r1_3|b1_3
              · rcases e4 G with r0_6|b0_6
                · exact Or.inl (fast9 129766149599265 0 1 3 5 8 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_5 r5_8 r8_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
                · rcases e26 G with r2_10|b2_10
                  · exact Or.inl (fast9 80265160783905 0 1 7 11 4 5 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_4 G r4_11) (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_10 (r10_0 G r0_10))
                  · rcases e47 G with r5_11|b5_11
                    · rcases e59 G with r9_11|b9_11
                      · exact Or.inl (fast9 115964121526305 0 1 3 5 4 11 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_5 (r5_4 G) r4_11 (r11_9 G r9_11) (r9_8 G) r8_10 (r10_0 G r0_10))
                      · rcases e21 G with r2_5|b2_5
                        · rcases e42 G with r5_6|b5_6
                          · exact Or.inl (fast9 150635077973025 0 1 3 2 5 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_5 r5_6 (r6_7 G) r7_11 (r11_10 G) (r10_0 G r0_10))
                          · rcases e2 G with r0_4|b0_4
                            · exact Or.inl (fast9 148459845399585 0 1 3 2 5 8 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_5 r5_8 r8_10 (r10_11 G) (r11_4 G r4_11) (r4_0 G r0_4))
                            · rcases e18 G with r1_10|b1_10
                              · rcases e17 G with r1_9|b1_9
                                · exact Or.inl (fast9 113902537220880 1 3 2 5 4 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_5 (r5_4 G) r4_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_1 G r1_9))
                                · exact Or.inr (fast10 76072605087265 0 1 9 11 10 2 3 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 b9_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_6 (b6_5 G b5_6) (b5_4 G) (b4_0 G b0_4))
                              · exact Or.inr (fast10 3712875123745 0 1 10 2 3 9 7 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_2 G b2_10) (b2_3 G) b3_9 (b9_7 G b7_9) (b7_6 G) (b6_5 G b5_6) (b5_4 G) (b4_0 G b0_4))
                        · rcases e18 G with r1_10|b1_10
                          · rcases e14 G with r1_6|b1_6
                            · exact Or.inl (fast9 97892026417185 0 1 6 7 11 4 5 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_11 (r11_4 G r4_11) (r4_5 G) r5_8 r8_10 (r10_0 G r0_10))
                            · rcases e40 G with r4_10|b4_10
                              · rcases e6 G with r0_8|b0_8
                                · rcases e31 G with r3_7|b3_7
                                  · exact Or.inl (fast9 94597737295905 0 1 3 7 11 10 4 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_7 r7_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) r5_8 (r8_0 G r0_8))
                                  · rcases e32 G with r3_8|b3_8
                                    · exact Or.inl (fast9 75905770094625 0 1 7 11 10 4 5 3 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) (r5_3 G r3_5) r3_8 (r8_0 G r0_8))
                                    · exact Or.inr (fast10 507940198945 0 1 6 7 3 8 9 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) b3_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_2 G b2_5) (b2_0 G b0_2))
                                · exact Or.inr (fast10 149095550551585 0 1 6 4 5 2 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) b2_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_0 G b0_8))
                              · exact Or.inr (fast10 167813019288865 0 1 6 3 2 5 4 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_3 G b3_6) (b3_2 G) b2_5 (b5_4 G) b4_10 (b10_11 G) (b11_9 G b9_11) (b9_0 G b0_9))
                          · exact Or.inr (fast10 74011053221665 0 1 10 11 9 3 2 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_9 G b9_11) (b9_3 G b3_9) (b3_2 G) b2_5 (b5_4 G) b4_6 (b6_0 G b0_6))
                    · rcases e18 G with r1_10|b1_10
                      · rcases e17 G with r1_9|b1_9
                        · rcases e2 G with r0_4|b0_4
                          · exact Or.inl (fast9 150995752583265 0 4 5 8 9 1 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) r5_8 (r8_9 G) (r9_1 G r1_9) r1_7 r7_11 (r11_10 G) (r10_0 G r0_10))
                          · exact Or.inr (fast10 76556050527745 0 4 5 11 10 2 3 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) b5_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_6 (b6_7 G) b7_9 (b9_0 G b0_9))
                        · exact Or.inr (fast10 129948707276065 0 1 9 3 2 10 11 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_3 G b3_9) (b3_2 G) b2_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_6 (b6_0 G b0_6))
                      · exact Or.inr (fast10 74354596943905 0 1 10 11 5 4 6 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_6 (b6_2 G b2_6) (b2_3 G) b3_9 (b9_0 G b0_9))
              · rcases e3 G with r0_5|b0_5
                · rcases e50 G with r6_10|b6_10
                  · rcases e57 G with r8_11|b8_11
                    · exact Or.inl (fast9 128669512630305 0 1 7 6 10 8 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_10 (r10_8 G r8_10) r8_11 (r11_4 G r4_11) (r4_5 G) (r5_0 G r0_5))
                    · rcases e26 G with r2_10|b2_10
                      · exact Or.inl (fast9 80265160783905 0 1 7 11 4 5 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_4 G r4_11) (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_10 (r10_0 G r0_10))
                      · exact Or.inr (fast10 111770484093985 0 1 3 2 10 11 8 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_10 (b10_11 G) (b11_8 G b8_11) (b8_6 G b6_8) (b6_7 G) b7_9 (b9_0 G b0_9))
                  · rcases e47 G with r5_11|b5_11
                    · rcases e45 G with r5_9|b5_9
                      · exact Or.inl (fast9 80780556828705 0 1 7 11 4 5 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_4 G r4_11) (r4_5 G) r5_9 (r9_8 G) r8_10 (r10_0 G r0_10))
                      · rcases e9 G with r0_11|b0_11
                        · rcases e37 G with r4_7|b4_7
                          · rcases e27 G with r2_11|b2_11
                            · exact Or.inl (fast9 150633903843105 0 1 7 4 5 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_4 G r4_7) (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_11 (r11_10 G) (r10_0 G r0_10))
                            · exact Or.inr (fast10 95245322171425 0 1 3 2 11 10 6 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_11 (b11_10 G) (b10_6 G b6_10) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_0 G b0_9))
                          · exact Or.inr (fast10 710659290145 0 1 3 2 8 6 7 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_8 (b8_6 G b6_8) (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_9 (b9_0 G b0_9))
                        · exact Or.inr (fast10 186261323133985 0 1 3 2 7 9 8 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_7 b7_9 (b9_8 G) (b8_6 G b6_8) b6_10 (b10_11 G) (b11_0 G b0_11))
                    · exact Or.inr (fast10 130429659722785 0 1 3 2 6 10 11 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_6 b6_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_9 (b9_0 G b0_9))
                · exact Or.inr (fast10 581274514465 0 1 3 2 7 6 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_7 (b7_6 G) b6_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_0 G b0_5))
        · rcases e52 G with r7_8|b7_8
          · rcases e16 G with r1_8|b1_8
            · rcases e4 G with r0_6|b0_6
              · exact Or.inl (fast9 94590366646305 0 1 5 4 11 10 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_10 G) (r10_8 G r8_10) (r8_7 G r7_8) (r7_6 G) (r6_0 G r0_6))
              · rcases e50 G with r6_10|b6_10
                · exact Or.inl (fast9 115463623606305 0 1 8 5 4 11 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_5 G r5_8) (r5_4 G) r4_11 (r11_7 G r7_11) (r7_6 G) r6_10 (r10_0 G r0_10))
                · rcases e59 G with r9_11|b9_11
                  · exact Or.inl (fast9 115810312323105 0 1 7 8 9 11 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_8 (r8_9 G) r9_11 (r11_4 G r4_11) (r4_5 G) r5_10 (r10_0 G r0_10))
                  · rcases e18 G with r1_10|b1_10
                    · rcases e17 G with r1_9|b1_9
                      · exact Or.inl (fast9 115673410240545 0 1 9 8 7 11 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_7 G r7_8) r7_11 (r11_4 G r4_11) (r4_5 G) r5_10 (r10_0 G r0_10))
                      · exact Or.inr (fast10 76072570296865 0 1 9 11 10 6 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 b9_11 (b11_10 G) (b10_6 G b6_10) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
                    · exact Or.inr (fast10 3712269916705 0 1 10 6 7 9 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_6 G b6_10) (b6_7 G) b7_9 (b9_4 G b4_9) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
            · exact Or.inr (fast10 426619935265 0 1 8 6 7 9 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_6 G b6_8) (b6_7 G) b7_9 (b9_4 G b4_9) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
          · rcases e16 G with r1_8|b1_8
            · rcases e14 G with r1_6|b1_6
              · exact Or.inl (fast9 97892026417185 0 1 6 7 11 4 5 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_11 (r11_4 G r4_11) (r4_5 G) r5_8 r8_10 (r10_0 G r0_10))
              · exact Or.inr (fast10 434924657185 0 1 6 7 8 9 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
            · exact Or.inr (fast10 426619935265 0 1 8 6 7 9 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_6 G b6_8) (b6_7 G) b7_9 (b9_4 G b4_9) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
  · rcases e47 G with r5_11|b5_11
    · rcases e29 G with r3_5|b3_5
      · rcases e23 G with r2_7|b2_7
        · rcases e4 G with r0_6|b0_6
          · exact Or.inl (fast9 52778862143265 0 1 11 4 5 3 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_4 G r4_11) (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_7 (r7_6 G) (r6_0 G r0_6))
          · rcases e17 G with r1_9|b1_9
            · exact Or.inl (fast9 113903876977680 1 5 3 2 7 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_3 G r3_5) (r3_2 G) r2_7 r7_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_1 G r1_9))
            · rcases e35 G with r3_11|b3_11
              · rcases e6 G with r0_8|b0_8
                · exact Or.inl (fast9 131981663814945 0 1 5 3 2 7 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_7 r7_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                · rcases e48 G with r6_8|b6_8
                  · exact Or.inl (fast9 167157277144080 1 5 3 2 7 6 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_3 G r3_5) (r3_2 G) r2_7 (r7_6 G) r6_8 r8_10 (r10_11 G) (r11_1 G r1_11))
                  · rcases e53 G with r7_9|b7_9
                    · exact Or.inl (fast9 167569493341200 1 5 3 2 7 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_3 G r3_5) (r3_2 G) r2_7 r7_9 (r9_8 G) r8_10 (r10_11 G) (r11_1 G r1_11))
                    · rcases e12 G with r1_4|b1_4
                      · exact Or.inl (fast9 111070273501200 1 4 5 8 10 11 3 2 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) r5_8 r8_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_7 (r7_1 G r1_7))
                      · rcases e59 G with r9_11|b9_11
                        · rcases e51 G with r6_11|b6_11
                          · exact Or.inl (fast9 127979693809920 2 3 5 10 8 9 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 r5_10 (r10_8 G r8_10) (r8_9 G) r9_11 (r11_6 G r6_11) (r6_7 G) (r7_2 G r2_7))
                          · rcases e28 G with r3_4|b3_4
                            · exact Or.inl (fast9 158910038491920 1 7 2 3 4 5 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_7 (r7_2 G r2_7) (r2_3 G) r3_4 (r4_5 G) r5_8 (r8_9 G) r9_11 (r11_1 G r1_11))
                            · exact Or.inr (fast10 169739121018145 0 1 4 3 2 9 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_3 G b3_4) (b3_2 G) b2_9 (b9_7 G b7_9) (b7_6 G) b6_11 (b11_10 G) (b10_0 G b0_10))
                        · rcases e43 G with r5_7|b5_7
                          · rcases e45 G with r5_9|b5_9
                            · exact Or.inl (fast9 111276430751760 1 5 9 8 10 11 3 2 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 r5_9 (r9_8 G) r8_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_7 (r7_1 G r1_7))
                            · rcases e32 G with r3_8|b3_8
                              · exact Or.inl (fast9 75894490363920 1 5 4 11 10 8 3 2 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_11 (r11_10 G) (r10_8 G r8_10) (r8_3 G r3_8) (r3_2 G) r2_7 (r7_1 G r1_7))
                              · exact Or.inr (fast10 388279539745 0 1 4 5 9 7 6 2 3 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_7 G b7_9) (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_8 (b8_0 G b0_8))
                          · exact Or.inr (fast10 662872229665 0 1 4 5 7 6 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_9 (b9_8 G) (b8_0 G b0_8))
              · rcases e16 G with r1_8|b1_8
                · exact Or.inl (fast9 131980592562960 1 7 2 3 5 4 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_7 (r7_2 G r2_7) (r2_3 G) r3_5 (r5_4 G) r4_11 (r11_10 G) (r10_8 G r8_10) (r8_1 G r1_8))
                · exact Or.inr (fast10 169612654511905 0 1 8 9 4 6 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_4 G b4_9) b4_6 (b6_2 G b2_6) (b2_3 G) b3_11 (b11_10 G) (b10_0 G b0_10))
        · rcases e3 G with r0_5|b0_5
          · rcases e24 G with r2_8|b2_8
            · exact Or.inl (fast9 75892886898465 0 1 7 11 10 8 2 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_10 G) (r10_8 G r8_10) (r8_2 G r2_8) (r2_3 G) r3_5 (r5_0 G r0_5))
            · rcases e51 G with r6_11|b6_11
              · rcases e53 G with r7_9|b7_9
                · exact Or.inl (fast9 130039540088865 0 1 7 9 8 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_9 (r9_8 G) r8_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) (r5_0 G r0_5))
                · rcases e12 G with r1_4|b1_4
                  · rcases e17 G with r1_9|b1_9
                    · exact Or.inl (fast9 78718754422800 1 7 6 11 4 5 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_7 (r7_6 G) r6_11 (r11_4 G r4_11) (r4_5 G) r5_10 (r10_8 G r8_10) (r8_9 G) (r9_1 G r1_9))
                    · rcases e27 G with r2_11|b2_11
                      · rcases e32 G with r3_8|b3_8
                        · exact Or.inl (fast9 87996171843105 0 1 7 6 11 2 3 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_11 (r11_2 G r2_11) (r2_3 G) r3_8 (r8_5 G r5_8) (r5_0 G r0_5))
                        · rcases e40 G with r4_10|b4_10
                          · rcases e6 G with r0_8|b0_8
                            · exact Or.inl (fast9 131980054451745 0 1 4 5 3 2 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                            · rcases e57 G with r8_11|b8_11
                              · exact Or.inl (fast9 95684163797025 0 1 7 6 11 8 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_11 (r11_8 G r8_11) r8_10 (r10_4 G r4_10) (r4_5 G) (r5_0 G r0_5))
                              · exact Or.inr (fast10 169566718162465 0 1 9 6 7 2 3 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_6 G b6_9) (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_8 b8_11 (b11_10 G) (b10_0 G b0_10))
                          · exact Or.inr (fast10 11220468454945 0 1 9 8 3 2 7 6 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_7 (b7_6 G) (b6_4 G b4_6) b4_10 (b10_0 G b0_10))
                      · rcases e45 G with r5_9|b5_9
                        · exact Or.inl (fast9 95138702426145 0 1 7 6 11 10 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_5 G r5_9) (r5_0 G r0_5))
                        · exact Or.inr (fast10 169531054323745 0 1 9 5 4 6 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_5 G b5_9) (b5_4 G) b4_6 (b6_3 G b3_6) (b3_2 G) b2_11 (b11_10 G) (b10_0 G b0_10))
                  · rcases e59 G with r9_11|b9_11
                    · exact Or.inl (fast9 97200286728225 0 1 7 6 11 9 8 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_11 (r11_9 G r9_11) (r9_8 G) r8_10 (r10_5 G r5_10) (r5_0 G r0_5))
                    · exact Or.inr (fast10 169904678589985 0 1 4 6 3 2 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 (b6_3 G b3_6) (b3_2 G) b2_8 (b8_9 G) b9_11 (b11_10 G) (b10_0 G b0_10))
              · rcases e11 G with r1_3|b1_3
                · rcases e21 G with r2_5|b2_5
                  · rcases e53 G with r7_9|b7_9
                    · exact Or.inl (fast9 130039540088865 0 1 7 9 8 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_9 (r9_8 G) r8_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) (r5_0 G r0_5))
                    · rcases e16 G with r1_8|b1_8
                      · rcases e48 G with r6_8|b6_8
                        · exact Or.inl (fast9 129764729290785 0 1 7 6 8 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_8 r8_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) (r5_0 G r0_5))
                        · rcases e12 G with r1_4|b1_4
                          · rcases e4 G with r0_6|b0_6
                            · exact Or.inl (fast9 123147606438945 0 1 3 2 5 4 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_5 (r5_4 G) r4_11 (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
                            · rcases e45 G with r5_9|b5_9
                              · exact Or.inl (fast9 148803441730320 1 3 2 5 9 8 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_5 r5_9 (r9_8 G) r8_10 (r10_11 G) (r11_4 G r4_11) (r4_1 G r1_4))
                              · rcases e28 G with r3_4|b3_4
                                · exact Or.inl (fast9 92371871496225 0 1 8 10 11 4 3 2 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_10 (r10_11 G) (r11_4 G r4_11) (r4_3 G r3_4) (r3_2 G) r2_5 (r5_0 G r0_5))
                                · exact Or.inr (fast10 169739126321665 0 2 3 4 5 9 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_4 (b4_5 G) b5_9 (b9_7 G b7_9) (b7_6 G) b6_11 (b11_10 G) (b10_0 G b0_10))
                          · exact Or.inr (fast10 169601682069025 0 1 4 9 3 2 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_9 (b9_3 G b3_9) (b3_2 G) b2_7 (b7_6 G) b6_11 (b11_10 G) (b10_0 G b0_10))
                      · exact Or.inr (fast10 169752005727265 0 1 8 2 3 9 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_2 G b2_8) (b2_3 G) b3_9 (b9_7 G b7_9) (b7_6 G) b6_11 (b11_10 G) (b10_0 G b0_10))
                  · rcases e17 G with r1_9|b1_9
                    · rcases e37 G with r4_7|b4_7
                      · exact Or.inl (fast9 111275901714465 0 1 9 8 10 11 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_11 G) (r11_7 G r7_11) (r7_4 G r4_7) (r4_5 G) (r5_0 G r0_5))
                      · exact Or.inr (fast10 169464248546305 0 9 3 2 5 4 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_9 (b9_3 G b3_9) (b3_2 G) b2_5 (b5_4 G) b4_7 (b7_6 G) b6_11 (b11_10 G) (b10_0 G b0_10))
                    · exact Or.inr (fast10 169531090093345 0 1 9 3 2 5 4 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_3 G b3_9) (b3_2 G) b2_5 (b5_4 G) b4_6 b6_11 (b11_10 G) (b10_0 G b0_10))
                · exact Or.inr (fast10 169758717064225 0 1 3 2 8 9 4 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_8 (b8_9 G) (b9_4 G b4_9) b4_6 b6_11 (b11_10 G) (b10_0 G b0_10))
          · rcases e57 G with r8_11|b8_11
            · rcases e51 G with r6_11|b6_11
              · rcases e59 G with r9_11|b9_11
                · rcases e24 G with r2_8|b2_8
                  · exact Or.inl (fast9 123581646255120 1 5 3 2 8 9 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_3 G r3_5) (r3_2 G) r2_8 (r8_9 G) r9_11 (r11_6 G r6_11) (r6_7 G) (r7_1 G r1_7))
                  · rcases e11 G with r1_3|b1_3
                    · rcases e20 G with r2_4|b2_4
                      · exact Or.inl (fast9 141246715929360 1 3 2 4 5 8 9 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_4 (r4_5 G) r5_8 (r8_9 G) r9_11 (r11_7 G r7_11) (r7_1 G r1_7))
                      · rcases e54 G with r7_10|b7_10
                        · rcases e4 G with r0_6|b0_6
                          · exact Or.inl (fast9 113252000673825 0 1 3 5 4 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_5 (r5_4 G) r4_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_0 G r0_6))
                          · rcases e26 G with r2_10|b2_10
                            · exact Or.inl (fast9 127545904603920 1 3 2 10 5 4 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_10 (r10_5 G r5_10) (r5_4 G) r4_11 (r11_6 G r6_11) (r6_7 G) (r7_1 G r1_7))
                            · rcases e52 G with r7_8|b7_8
                              · rcases e2 G with r0_4|b0_4
                                · exact Or.inl (fast9 95684162813985 0 1 7 6 11 8 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_11 (r11_8 G r8_11) r8_10 (r10_5 G r5_10) (r5_4 G) (r4_0 G r0_4))
                                · rcases e27 G with r2_11|b2_11
                                  · rcases e16 G with r1_8|b1_8
                                    · rcases e1 G with r0_3|b0_3
                                      · exact Or.inl (fast9 123163928205345 0 1 5 8 7 6 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 (r8_7 G r7_8) (r7_6 G) r6_11 (r11_2 G r2_11) (r2_3 G) (r3_0 G r0_3))
                                      · rcases e5 G with r0_7|b0_7
                                        · exact Or.inl (fast9 87997713626145 0 1 3 2 11 4 5 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_11 (r11_4 G r4_11) (r4_5 G) r5_8 (r8_7 G r7_8) (r7_0 G r0_7))
                                        · rcases e14 G with r1_6|b1_6
                                          · exact Or.inl (fast9 70401114055440 1 3 2 11 4 5 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_11 (r11_4 G r4_11) (r4_5 G) r5_8 (r8_7 G r7_8) (r7_6 G) (r6_1 G r1_6))
                                          · rcases e38 G with r4_8|b4_8
                                            · exact Or.inl (fast9 70400513418000 1 3 2 11 6 7 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_11 (r11_6 G r6_11) (r6_7 G) r7_8 (r8_4 G r4_8) (r4_5 G) (r5_1 G r1_5))
                                            · exact Or.inr (fast10 516531250465 0 1 6 7 2 3 9 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_0 G b0_5))
                                    · exact Or.inr (fast10 289787172385 0 1 8 9 3 2 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                                  · rcases e48 G with r6_8|b6_8
                                    · exact Or.inl (fast9 88405865406480 1 3 5 4 11 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 r3_5 (r5_4 G) r4_11 (r11_9 G r9_11) (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_1 G r1_7))
                                    · exact Or.inr (fast10 169758651807745 0 5 4 6 8 9 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) b4_6 b6_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_11 (b11_10 G) (b10_0 G b0_10))
                              · exact Or.inr (fast10 11503334033665 0 5 4 6 7 8 9 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) b4_6 (b6_7 G) b7_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_10 (b10_0 G b0_10))
                        · exact Or.inr (fast10 11294021481985 0 5 4 9 8 2 3 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) b4_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_6 (b6_7 G) b7_10 (b10_0 G b0_10))
                    · exact Or.inr (fast10 581240960545 0 1 3 6 7 2 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_6 (b6_7 G) (b7_2 G b2_7) b2_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_0 G b0_5))
                · exact Or.inr (fast10 169875958101505 0 5 4 6 7 2 3 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) b4_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_9 b9_11 (b11_10 G) (b10_0 G b0_10))
              · exact Or.inr (fast10 169601684166145 0 5 4 9 3 2 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) b4_9 (b9_3 G b3_9) (b3_2 G) b2_7 (b7_6 G) b6_11 (b11_10 G) (b10_0 G b0_10))
            · exact Or.inr (fast10 169840256181505 0 5 4 6 2 3 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) b4_6 (b6_2 G b2_6) (b2_3 G) b3_9 (b9_8 G) b8_11 (b11_10 G) (b10_0 G b0_10))
      · rcases e51 G with r6_11|b6_11
        · rcases e59 G with r9_11|b9_11
          · rcases e54 G with r7_10|b7_10
            · rcases e2 G with r0_4|b0_4
              · exact Or.inl (fast9 88404193247265 0 1 7 6 11 9 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_11 (r11_9 G r9_11) (r9_8 G) (r8_5 G r5_8) (r5_4 G) (r4_0 G r0_4))
              · rcases e4 G with r0_6|b0_6
                · exact Or.inl (fast9 113612776538145 0 1 5 8 9 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 (r8_9 G) r9_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_0 G r0_6))
                · rcases e57 G with r8_11|b8_11
                  · rcases e6 G with r0_8|b0_8
                    · exact Or.inl (fast9 96797661069345 0 1 5 4 11 6 7 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_6 G r6_11) (r6_7 G) r7_10 (r10_8 G r8_10) (r8_0 G r0_8))
                    · rcases e27 G with r2_11|b2_11
                      · rcases e1 G with r0_3|b0_3
                        · exact Or.inl (fast9 127544794847265 0 1 5 10 7 6 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_10 (r10_7 G r7_10) (r7_6 G) r6_11 (r11_2 G r2_11) (r2_3 G) (r3_0 G r0_3))
                        · rcases e16 G with r1_8|b1_8
                          · rcases e28 G with r3_4|b3_4
                            · exact Or.inl (fast9 70407994959120 1 7 6 11 2 3 4 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_7 (r7_6 G) r6_11 (r11_2 G r2_11) (r2_3 G) r3_4 (r4_5 G) r5_8 (r8_1 G r1_8))
                            · rcases e5 G with r0_7|b0_7
                              · exact Or.inl (fast9 97201824202785 0 1 5 4 11 9 8 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_9 G r9_11) (r9_8 G) r8_10 (r10_7 G r7_10) (r7_0 G r0_7))
                              · rcases e40 G with r4_10|b4_10
                                · exact Or.inl (fast9 128133204475920 1 5 4 10 7 6 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_10 (r10_7 G r7_10) (r7_6 G) r6_11 (r11_9 G r9_11) (r9_8 G) (r8_1 G r1_8))
                                · rcases e9 G with r0_11|b0_11
                                  · rcases e58 G with r9_10|b9_10
                                    · exact Or.inl (fast9 165289537830945 0 1 5 8 9 10 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 (r8_9 G) r9_10 (r10_7 G r7_10) (r7_6 G) r6_11 (r11_0 G r0_11))
                                    · exact Or.inr (fast10 9458111960065 0 7 6 2 3 5 4 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_5 (b5_4 G) b4_10 (b10_9 G b9_10) (b9_8 G) (b8_0 G b0_8))
                                  · exact Or.inr (fast10 186092938093825 0 7 6 9 2 3 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 (b7_6 G) b6_9 (b9_2 G b2_9) (b2_3 G) b3_5 (b5_4 G) b4_10 (b10_11 G) (b11_0 G b0_11))
                          · rcases e23 G with r2_7|b2_7
                            · rcases e28 G with r3_4|b3_4
                              · exact Or.inl (fast9 158910038491920 1 7 2 3 4 5 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_7 (r7_2 G r2_7) (r2_3 G) r3_4 (r4_5 G) r5_8 (r8_9 G) r9_11 (r11_1 G r1_11))
                              · rcases e50 G with r6_10|b6_10
                                · exact Or.inl (fast9 78437245190160 1 5 4 11 9 8 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_11 (r11_9 G r9_11) (r9_8 G) r8_10 (r10_6 G r6_10) (r6_7 G) (r7_1 G r1_7))
                                · exact Or.inr (fast10 11283037971745 0 1 8 9 2 3 5 4 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_5 (b5_4 G) b4_6 b6_10 (b10_0 G b0_10))
                            · exact Or.inr (fast10 289500988705 0 1 8 9 2 7 6 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_2 G b2_9) b2_7 (b7_6 G) (b6_3 G b3_6) b3_5 (b5_4 G) (b4_0 G b0_4))
                      · exact Or.inr (fast10 169539612801025 0 8 9 6 4 5 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_8 (b8_9 G) (b9_6 G b6_9) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_11 (b11_10 G) (b10_0 G b0_10))
                  · exact Or.inr (fast10 169840291951105 0 2 3 5 4 6 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 (b5_4 G) b4_6 b6_9 (b9_8 G) b8_11 (b11_10 G) (b10_0 G b0_10))
            · rcases e6 G with r0_8|b0_8
              · exact Or.inl (fast9 96796558098465 0 1 7 6 11 4 5 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_11 (r11_4 G r4_11) (r4_5 G) r5_10 (r10_8 G r8_10) (r8_0 G r0_8))
              · exact Or.inr (fast10 11212421551105 0 8 9 2 3 5 4 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_5 (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_0 G b0_10))
          · rcases e5 G with r0_7|b0_7
            · rcases e12 G with r1_4|b1_4
              · exact Or.inl (fast9 129766401441825 0 1 4 5 8 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_8 r8_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_0 G r0_7))
              · exact Or.inr (fast10 169874668344865 0 1 4 5 3 2 6 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_6 b6_9 b9_11 (b11_10 G) (b10_0 G b0_10))
            · exact Or.inr (fast10 169875140465665 0 7 6 2 3 5 4 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_5 (b5_4 G) b4_9 b9_11 (b11_10 G) (b10_0 G b0_10))
        · rcases e17 G with r1_9|b1_9
          · rcases e37 G with r4_7|b4_7
            · rcases e6 G with r0_8|b0_8
              · rcases e4 G with r0_6|b0_6
                · exact Or.inl (fast9 111070156357665 0 1 5 8 10 11 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 r8_10 (r10_11 G) (r11_4 G r4_11) r4_7 (r7_6 G) (r6_0 G r0_6))
                · rcases e50 G with r6_10|b6_10
                  · exact Or.inl (fast9 96797409411105 0 1 5 4 11 7 6 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_7 G r7_11) (r7_6 G) r6_10 (r10_8 G r8_10) (r8_0 G r0_8))
                  · rcases e10 G with r1_2|b1_2
                    · rcases e31 G with r3_7|b3_7
                      · exact Or.inl (fast9 8836097655585 0 1 2 3 7 4 5 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_7 (r7_4 G r4_7) (r4_5 G) r5_10 (r10_8 G r8_10) (r8_0 G r0_8))
                      · rcases e48 G with r6_8|b6_8
                        · exact Or.inl (fast9 92399648243745 0 1 5 10 11 4 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_10 (r10_11 G) (r11_4 G r4_11) r4_7 (r7_6 G) r6_8 (r8_0 G r0_8))
                        · exact Or.inr (fast10 169767311061505 0 2 3 5 4 9 8 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 (b5_4 G) b4_9 (b9_8 G) (b8_6 G b6_8) b6_11 (b11_10 G) (b10_0 G b0_10))
                    · exact Or.inr (fast10 169805966885665 0 1 2 3 5 4 9 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 (b5_4 G) b4_9 (b9_6 G b6_9) b6_11 (b11_10 G) (b10_0 G b0_10))
              · exact Or.inr (fast10 169539680031745 0 8 9 2 3 5 4 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_5 (b5_4 G) b4_6 b6_11 (b11_10 G) (b10_0 G b0_10))
            · exact Or.inr (fast10 169464248550145 0 9 2 3 5 4 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_9 (b9_2 G b2_9) (b2_3 G) b3_5 (b5_4 G) b4_7 (b7_6 G) b6_11 (b11_10 G) (b10_0 G b0_10))
          · exact Or.inr (fast10 169531090097185 0 1 9 2 3 5 4 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_2 G b2_9) (b2_3 G) b3_5 (b5_4 G) b4_6 b6_11 (b11_10 G) (b10_0 G b0_10))
    · rcases e53 G with r7_9|b7_9
      · rcases e14 G with r1_6|b1_6
        · exact Or.inl (fast9 76375409229840 1 5 4 11 10 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_1 G r1_6))
        · exact Or.inr (fast10 169737166738465 0 1 6 2 3 9 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_2 G b2_6) (b2_3 G) b3_9 (b9_4 G b4_9) (b4_5 G) b5_11 (b11_10 G) (b10_0 G b0_10))
      · exact Or.inr (fast10 169738525684225 0 2 3 6 7 9 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_6 (b6_7 G) b7_9 (b9_4 G b4_9) (b4_5 G) b5_11 (b11_10 G) (b10_0 G b0_10))

theorem b910_675 (b0_2 : G.blue 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (r1_5 : G.red 1 5) (b3_9 : G.blue 3 9) (r7_11 : G.red 7 11) (r1_7 : G.red 1 7) (b4_9 : G.blue 4 9) (r5_10 : G.red 5 10) (b0_9 : G.blue 0 9) (r1_11 : G.red 1 11) (b6_9 : G.blue 6 9) (b2_9 : G.blue 2 9) (r5_8 : G.red 5 8) (b3_6 : G.blue 3 6) (b4_11 : G.blue 4 11) (r1_10 : G.red 1 10) (r3_10 : G.red 3 10) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e22 G with r2_6|b2_6
  · rcases e28 G with r3_4|b3_4
    · exact Or.inl (fast9 150635075028240 1 5 4 3 2 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_6 (r6_7 G) r7_11 (r11_10 G) (r10_1 G r1_10))
    · rcases e16 G with r1_8|b1_8
      · rcases e20 G with r2_4|b2_4
        · exact Or.inl (fast9 131981746832400 1 5 4 2 6 7 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) (r4_2 G r2_4) r2_6 (r6_7 G) r7_11 (r11_10 G) (r10_8 G r8_10) (r8_1 G r1_8))
        · rcases e29 G with r3_5|b3_5
          · exact Or.inl (fast9 131981746648080 1 5 3 2 6 7 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_3 G r3_5) (r3_2 G) r2_6 (r6_7 G) r7_11 (r11_10 G) (r10_8 G r8_10) (r8_1 G r1_8))
          · rcases e52 G with r7_8|b7_8
            · exact Or.inl (fast9 167139812079120 1 5 8 7 6 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 r5_8 (r8_7 G r7_8) (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_10 (r10_11 G) (r11_1 G r1_11))
            · rcases e17 G with r1_9|b1_9
              · exact Or.inl (fast9 7250499359760 1 7 6 2 3 10 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_7 (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_10 (r10_5 G r5_10) r5_8 (r8_9 G) (r9_1 G r1_9))
              · exact Or.inr (fast10 224790149665 0 1 9 8 7 6 3 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_3 G b3_6) b3_5 (b5_4 G) (b4_2 G b2_4) (b2_0 G b0_2))
      · rcases e3 G with r0_5|b0_5
        · exact Or.inl (fast9 7731823011105 0 1 7 6 2 3 10 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_10 (r10_8 G r8_10) (r8_5 G r5_8) (r5_0 G r0_5))
        · rcases e52 G with r7_8|b7_8
          · exact Or.inl (fast9 167139812079120 1 5 8 7 6 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 r5_8 (r8_7 G r7_8) (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_10 (r10_11 G) (r11_1 G r1_11))
          · exact Or.inr (fast10 563809445665 0 1 8 7 6 3 2 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_7 G b7_8) (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_9 (b9_4 G b4_9) (b4_5 G) (b5_0 G b0_5))
  · rcases e52 G with r7_8|b7_8
    · rcases e20 G with r2_4|b2_4
      · exact Or.inl (fast9 167139193746960 1 7 8 5 4 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_7 r7_8 (r8_5 G r5_8) (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_10 (r10_11 G) (r11_1 G r1_11))
      · rcases e2 G with r0_4|b0_4
        · rcases e23 G with r2_7|b2_7
          · exact Or.inl (fast9 6627948844065 0 1 7 2 3 10 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) (r2_3 G) r3_10 (r10_8 G r8_10) (r8_5 G r5_8) (r5_4 G) (r4_0 G r0_4))
          · rcases e50 G with r6_10|b6_10
            · exact Or.inl (fast9 59404859277345 0 1 11 7 6 10 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_7 G r7_11) (r7_6 G) r6_10 (r10_8 G r8_10) (r8_5 G r5_8) (r5_4 G) (r4_0 G r0_4))
            · rcases e11 G with r1_3|b1_3
              · exact Or.inl (fast9 92390661107745 0 1 3 10 11 7 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_10 (r10_11 G) (r11_7 G r7_11) r7_8 (r8_5 G r5_8) (r5_4 G) (r4_0 G r0_4))
              · exact Or.inr (fast10 149122707960865 0 1 3 2 7 6 10 11 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_7 (b7_6 G) b6_10 (b10_11 G) (b11_4 G b4_11) b4_9 (b9_0 G b0_9))
        · rcases e54 G with r7_10|b7_10
          · rcases e28 G with r3_4|b3_4
            · rcases e24 G with r2_8|b2_8
              · exact Or.inl (fast9 167153418585360 1 5 4 3 2 8 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_8 (r8_7 G r7_8) r7_10 (r10_11 G) (r11_1 G r1_11))
              · rcases e8 G with r0_10|b0_10
                · rcases e23 G with r2_7|b2_7
                  · exact Or.inl (fast9 9931846866465 0 1 5 4 3 2 7 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_7 r7_8 r8_10 (r10_0 G r0_10))
                  · rcases e50 G with r6_10|b6_10
                    · rcases e27 G with r2_11|b2_11
                      · exact Or.inl (fast9 133043057874465 0 1 5 4 3 2 11 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_11 (r11_7 G r7_11) r7_10 (r10_0 G r0_10))
                      · rcases e10 G with r1_2|b1_2
                        · exact Or.inl (fast9 9927823541025 0 1 2 3 4 5 8 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_4 (r4_5 G) r5_8 (r8_7 G r7_8) r7_10 (r10_0 G r0_10))
                        · rcases e58 G with r9_10|b9_10
                          · rcases e1 G with r0_3|b0_3
                            · exact Or.inl (fast9 5524208259105 0 1 7 6 10 8 5 4 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_10 (r10_8 G r8_10) (r8_5 G r5_8) (r5_4 G) (r4_3 G r3_4) (r3_0 G r0_3))
                            · rcases e26 G with r2_10|b2_10
                              · exact Or.inl (fast9 9913595492385 0 1 7 8 5 4 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_8 (r8_5 G r5_8) (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_10 (r10_0 G r0_10))
                              · rcases e14 G with r1_6|b1_6
                                · exact Or.inl (fast9 9918210342945 0 1 6 7 8 5 4 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_8 (r8_5 G r5_8) (r5_4 G) (r4_3 G r3_4) r3_10 (r10_0 G r0_10))
                                · rcases e6 G with r0_8|b0_8
                                  · exact Or.inl (fast9 6637992824865 0 1 5 4 3 10 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_3 G r3_4) r3_10 (r10_6 G r6_10) (r6_7 G) r7_8 (r8_0 G r0_8))
                                  · exact Or.inr (fast10 130403847914785 0 1 6 3 2 10 11 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_3 G b3_6) (b3_2 G) b2_10 (b10_11 G) (b11_4 G b4_11) b4_9 (b9_8 G) (b8_0 G b0_8))
                          · rcases e11 G with r1_3|b1_3
                            · exact Or.inl (fast9 9923393237025 0 1 3 4 5 8 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_4 (r4_5 G) r5_8 (r8_7 G r7_8) (r7_6 G) r6_10 (r10_0 G r0_10))
                            · exact Or.inr (fast10 151321731085345 0 1 3 2 7 6 4 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_7 (b7_6 G) (b6_4 G b4_6) b4_11 (b11_10 G) (b10_9 G b9_10) (b9_0 G b0_9))
                    · rcases e17 G with r1_9|b1_9
                      · exact Or.inl (fast9 111705390792720 1 5 4 3 10 11 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) (r4_3 G r3_4) r3_10 (r10_11 G) (r11_7 G r7_11) r7_8 (r8_9 G) (r9_1 G r1_9))
                      · exact Or.inr (fast10 167333654578465 0 1 9 3 2 7 6 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_3 G b3_9) (b3_2 G) b2_7 (b7_6 G) b6_10 (b10_11 G) (b11_4 G b4_11) (b4_0 G b0_4))
                · rcases e14 G with r1_6|b1_6
                  · exact Or.inl (fast9 167143791816720 1 6 7 8 5 4 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 (r6_7 G) r7_8 (r8_5 G r5_8) (r5_4 G) (r4_3 G r3_4) r3_10 (r10_11 G) (r11_1 G r1_11))
                  · exact Or.inr (fast10 169831647692065 0 1 6 3 2 8 9 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_3 G b3_6) (b3_2 G) b2_8 (b8_9 G) (b9_4 G b4_9) b4_11 (b11_10 G) (b10_0 G b0_10))
            · rcases e58 G with r9_10|b9_10
              · rcases e4 G with r0_6|b0_6
                · exact Or.inl (fast9 130105450954785 0 1 5 8 9 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 (r8_9 G) r9_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
                · rcases e50 G with r6_10|b6_10
                  · rcases e1 G with r0_3|b0_3
                    · rcases e21 G with r2_5|b2_5
                      · exact Or.inl (fast9 5524207736865 0 1 7 6 10 8 5 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_10 (r10_8 G r8_10) (r8_5 G r5_8) (r5_2 G r2_5) (r2_3 G) (r3_0 G r0_3))
                      · rcases e24 G with r2_8|b2_8
                        · exact Or.inl (fast9 4429808965665 0 1 5 10 6 7 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_10 (r10_6 G r6_10) (r6_7 G) r7_8 (r8_2 G r2_8) (r2_3 G) (r3_0 G r0_3))
                        · rcases e23 G with r2_7|b2_7
                          · exact Or.inl (fast9 6959729252385 0 1 5 8 9 10 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 (r8_9 G) r9_10 (r10_7 G r7_10) (r7_2 G r2_7) (r2_3 G) (r3_0 G r0_3))
                          · rcases e26 G with r2_10|b2_10
                            · exact Or.inl (fast9 7715207288865 0 1 5 8 7 6 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 (r8_7 G r7_8) (r7_6 G) r6_10 (r10_2 G r2_10) (r2_3 G) (r3_0 G r0_3))
                            · rcases e16 G with r1_8|b1_8
                              · rcases e12 G with r1_4|b1_4
                                · exact Or.inl (fast9 8819300339745 0 1 4 5 8 7 6 10 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_8 (r8_7 G r7_8) (r7_6 G) r6_10 (r10_3 G r3_10) (r3_0 G r0_3))
                                · rcases e29 G with r3_5|b3_5
                                  · exact Or.inl (fast9 5940820611105 0 1 7 6 10 9 8 5 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_10 (r10_9 G r9_10) (r9_8 G) (r8_5 G r5_8) (r5_3 G r3_5) (r3_0 G r0_3))
                                  · exact Or.inr (fast10 727833597985 0 1 4 5 3 6 7 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) b3_6 (b6_7 G) (b7_2 G b2_7) b2_8 (b8_9 G) (b9_0 G b0_9))
                              · exact Or.inr (fast10 148722000942625 0 1 8 9 3 2 10 11 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_10 (b10_11 G) (b11_4 G b4_11) b4_6 (b6_0 G b0_6))
                    · rcases e8 G with r0_10|b0_10
                      · rcases e57 G with r8_11|b8_11
                        · rcases e37 G with r4_7|b4_7
                          · exact Or.inl (fast9 116029887086625 0 1 5 4 7 11 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_7 r7_11 (r11_8 G r8_11) (r8_9 G) r9_10 (r10_0 G r0_10))
                          · rcases e21 G with r2_5|b2_5
                            · rcases e12 G with r1_4|b1_4
                              · exact Or.inl (fast9 115472213409825 0 1 4 5 8 11 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_8 r8_11 (r11_7 G r7_11) (r7_6 G) r6_10 (r10_0 G r0_10))
                              · rcases e38 G with r4_8|b4_8
                                · exact Or.inl (fast9 115472212426785 0 1 5 4 8 11 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_8 r8_11 (r11_7 G r7_11) (r7_6 G) r6_10 (r10_0 G r0_10))
                                · rcases e11 G with r1_3|b1_3
                                  · exact Or.inl (fast9 9923392975905 0 1 3 2 5 8 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_5 r5_8 (r8_7 G r7_8) (r7_6 G) r6_10 (r10_0 G r0_10))
                                  · rcases e43 G with r5_7|b5_7
                                    · rcases e32 G with r3_8|b3_8
                                      · exact Or.inl (fast9 9923390886945 0 1 5 2 3 8 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_8 (r8_7 G r7_8) (r7_6 G) r6_10 (r10_0 G r0_10))
                                      · rcases e3 G with r0_5|b0_5
                                        · exact Or.inl (fast9 6958661793825 0 1 7 8 9 10 3 2 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_8 (r8_9 G) r9_10 (r10_3 G r3_10) (r3_2 G) r2_5 (r5_0 G r0_5))
                                        · exact Or.inr (fast10 363053266465 0 1 3 8 9 2 6 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_8 (b8_9 G) (b9_2 G b2_9) b2_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) (b5_0 G b0_5))
                                    · exact Or.inr (fast10 727551849505 0 1 3 2 6 7 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_8 (b8_9 G) (b9_0 G b0_9))
                            · rcases e16 G with r1_8|b1_8
                              · rcases e12 G with r1_4|b1_4
                                · exact Or.inl (fast9 115472213409825 0 1 4 5 8 11 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_8 r8_11 (r11_7 G r7_11) (r7_6 G) r6_10 (r10_0 G r0_10))
                                · rcases e32 G with r3_8|b3_8
                                  · rcases e23 G with r2_7|b2_7
                                    · exact Or.inl (fast9 9914800952865 0 1 5 8 3 2 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 (r8_3 G r3_8) (r3_2 G) r2_7 (r7_6 G) r6_10 (r10_0 G r0_10))
                                    · rcases e26 G with r2_10|b2_10
                                      · rcases e42 G with r5_6|b5_6
                                        · exact Or.inl (fast9 9922786916385 0 1 5 6 7 8 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_6 (r6_7 G) r7_8 (r8_3 G r3_8) (r3_2 G) r2_10 (r10_0 G r0_10))
                                        · rcases e6 G with r0_8|b0_8
                                          · exact Or.inl (fast9 59413440268065 0 1 11 7 6 10 2 3 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_7 G r7_11) (r7_6 G) r6_10 (r10_2 G r2_10) (r2_3 G) r3_8 (r8_0 G r0_8))
                                          · exact Or.inr (fast10 663157441825 0 1 4 5 2 7 6 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_2 G b2_5) b2_7 (b7_6 G) (b6_3 G b3_6) b3_9 (b9_8 G) (b8_0 G b0_8))
                                      · rcases e59 G with r9_11|b9_11
                                        · exact Or.inl (fast9 115811514581025 0 1 5 8 9 11 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 (r8_9 G) r9_11 (r11_7 G r7_11) (r7_6 G) r6_10 (r10_0 G r0_10))
                                        · exact Or.inr (fast10 167814120040225 0 1 4 7 6 3 2 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_10 (b10_11 G) (b11_9 G b9_11) (b9_0 G b0_9))
                                  · rcases e10 G with r1_2|b1_2
                                    · rcases e43 G with r5_7|b5_7
                                      · rcases e31 G with r3_7|b3_7
                                        · exact Or.inl (fast9 10476773720865 0 1 2 3 7 5 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_7 (r7_5 G r5_7) r5_8 (r8_9 G) r9_10 (r10_0 G r0_10))
                                        · exact Or.inr (fast10 727833609505 0 1 4 5 2 6 7 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_2 G b2_5) b2_6 (b6_7 G) (b7_3 G b3_7) b3_8 (b8_9 G) (b9_0 G b0_9))
                                      · exact Or.inr (fast10 727296739105 0 1 4 5 7 6 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_8 (b8_9 G) (b9_0 G b0_9))
                                    · exact Or.inr (fast10 727582081825 0 1 2 5 4 7 6 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_5 (b5_4 G) b4_7 (b7_6 G) (b6_3 G b3_6) b3_8 (b8_9 G) (b9_0 G b0_9))
                              · exact Or.inr (fast10 290068079905 0 1 8 9 2 5 4 7 6 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_2 G b2_9) b2_5 (b5_4 G) b4_7 (b7_6 G) (b6_3 G b3_6) (b3_0 G b0_3))
                        · rcases e5 G with r0_7|b0_7
                          · rcases e40 G with r4_10|b4_10
                            · rcases e59 G with r9_11|b9_11
                              · exact Or.inl (fast9 146744271962145 0 1 5 4 10 8 9 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_8 G r8_10) (r8_9 G) r9_11 (r11_7 G r7_11) (r7_0 G r0_7))
                              · rcases e47 G with r5_11|b5_11
                                · exact Or.inl (fast9 59891444416545 0 1 11 5 4 10 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_5 G r5_11) (r5_4 G) r4_10 (r10_9 G r9_10) (r9_8 G) (r8_7 G r7_8) (r7_0 G r0_7))
                                · rcases e23 G with r2_7|b2_7
                                  · exact Or.inl (fast9 6960266115105 0 1 5 8 9 10 3 2 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 (r8_9 G) r9_10 (r10_3 G r3_10) (r3_2 G) r2_7 (r7_0 G r0_7))
                                  · exact Or.inr (fast10 141464503198465 0 3 2 7 6 4 5 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 (b3_2 G) b2_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_11 (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
                            · rcases e23 G with r2_7|b2_7
                              · exact Or.inl (fast9 6960266115105 0 1 5 8 9 10 3 2 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 (r8_9 G) r9_10 (r10_3 G r3_10) (r3_2 G) r2_7 (r7_0 G r0_7))
                              · exact Or.inr (fast10 149161077252865 0 3 2 7 6 4 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 (b3_2 G) b2_7 (b7_6 G) (b6_4 G b4_6) b4_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
                          · rcases e40 G with r4_10|b4_10
                            · rcases e47 G with r5_11|b5_11
                              · rcases e17 G with r1_9|b1_9
                                · exact Or.inl (fast9 115674077724705 0 1 9 8 5 11 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_5 G r5_8) r5_11 (r11_7 G r7_11) (r7_6 G) r6_10 (r10_0 G r0_10))
                                · exact Or.inr (fast10 88187104298785 0 1 9 8 11 4 2 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_11 (b11_4 G b4_11) (b4_2 G b2_4) (b2_3 G) b3_6 (b6_7 G) (b7_0 G b0_7))
                              · exact Or.inr (fast10 106135777718785 0 2 3 4 5 11 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_4 (b4_5 G) b5_11 (b11_8 G b8_11) (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
                            · exact Or.inr (fast10 111633330614785 0 2 3 4 10 11 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_4 b4_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
                      · rcases e37 G with r4_7|b4_7
                        · rcases e57 G with r8_11|b8_11
                          · exact Or.inl (fast9 165443300163600 1 5 4 7 6 10 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_7 (r7_6 G) r6_10 (r10_9 G r9_10) (r9_8 G) r8_11 (r11_1 G r1_11))
                          · rcases e21 G with r2_5|b2_5
                            · rcases e14 G with r1_6|b1_6
                              · exact Or.inl (fast9 5942240363280 1 5 2 3 10 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_2 G r2_5) (r2_3 G) r3_10 (r10_9 G r9_10) (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_1 G r1_6))
                              · exact Or.inr (fast10 169840237499425 0 1 6 2 3 4 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_2 G b2_6) (b2_3 G) b3_4 b4_9 (b9_8 G) b8_11 (b11_10 G) (b10_0 G b0_10))
                            · exact Or.inr (fast10 169840291947265 0 3 2 5 4 6 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 (b3_2 G) b2_5 (b5_4 G) b4_6 b6_9 (b9_8 G) b8_11 (b11_10 G) (b10_0 G b0_10))
                        · rcases e57 G with r8_11|b8_11
                          · rcases e24 G with r2_8|b2_8
                            · rcases e17 G with r1_9|b1_9
                              · exact Or.inl (fast9 165079332967440 1 9 8 2 3 10 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) r3_10 (r10_6 G r6_10) (r6_7 G) r7_11 (r11_1 G r1_11))
                              · exact Or.inr (fast10 169532929365025 0 1 9 2 3 6 7 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_2 G b2_9) (b2_3 G) b3_6 (b6_7 G) (b7_4 G b4_7) b4_11 (b11_10 G) (b10_0 G b0_10))
                            · exact Or.inr (fast10 169687548175105 0 3 2 8 9 6 7 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 (b3_2 G) b2_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_4 G b4_7) b4_11 (b11_10 G) (b10_0 G b0_10))
                          · exact Or.inr (fast10 169841629868545 0 2 3 4 7 6 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_4 b4_7 (b7_6 G) b6_9 (b9_8 G) b8_11 (b11_10 G) (b10_0 G b0_10))
                  · rcases e16 G with r1_8|b1_8
                    · rcases e10 G with r1_2|b1_2
                      · rcases e37 G with r4_7|b4_7
                        · exact Or.inl (fast9 4769837494800 1 2 3 10 9 8 5 4 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_10 (r10_9 G r9_10) (r9_8 G) (r8_5 G r5_8) (r5_4 G) r4_7 (r7_1 G r1_7))
                        · rcases e12 G with r1_4|b1_4
                          · exact Or.inl (fast9 92390661108240 1 2 3 10 11 7 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_10 (r10_11 G) (r11_7 G r7_11) r7_8 (r8_5 G r5_8) (r5_4 G) (r4_1 G r1_4))
                          · rcases e57 G with r8_11|b8_11
                            · rcases e32 G with r3_8|b3_8
                              · rcases e42 G with r5_6|b5_6
                                · exact Or.inl (fast9 167144932258320 1 2 3 8 5 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_8 (r8_5 G r5_8) r5_6 (r6_7 G) r7_10 (r10_11 G) (r11_1 G r1_11))
                                · rcases e9 G with r0_11|b0_11
                                  · exact Or.inl (fast9 166462194991905 0 1 2 3 8 9 10 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_8 (r8_9 G) r9_10 (r10_7 G r7_10) r7_11 (r11_0 G r0_11))
                                  · rcases e38 G with r4_8|b4_8
                                    · exact Or.inl (fast9 148453672170000 1 2 3 8 4 5 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_8 (r8_4 G r4_8) (r4_5 G) r5_10 (r10_11 G) (r11_7 G r7_11) (r7_1 G r1_7))
                                    · exact Or.inr (fast10 186178376791585 0 1 4 8 9 2 3 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_6 b6_10 (b10_11 G) (b11_0 G b0_11))
                              · exact Or.inr (fast10 76592252684065 0 1 4 11 10 6 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_11 (b11_10 G) (b10_6 G b6_10) (b6_2 G b2_6) (b2_3 G) b3_8 (b8_9 G) (b9_0 G b0_9))
                            · exact Or.inr (fast10 149160020104225 0 1 4 2 3 6 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_2 G b2_4) (b2_3 G) b3_6 b6_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
                      · rcases e38 G with r4_8|b4_8
                        · rcases e3 G with r0_5|b0_5
                          · exact Or.inl (fast9 76309499215905 0 1 7 11 10 9 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_4 G r4_8) (r4_5 G) (r5_0 G r0_5))
                          · exact Or.inr (fast10 148777778889505 0 1 2 3 9 6 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_9 (b9_6 G b6_9) b6_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
                        · exact Or.inr (fast10 130468305978145 0 1 2 3 6 10 11 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_6 b6_10 (b10_11 G) (b11_4 G b4_11) b4_8 (b8_9 G) (b9_0 G b0_9))
                    · exact Or.inr (fast10 150921024070945 0 1 8 9 2 3 4 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_4 b4_11 (b11_10 G) (b10_6 G b6_10) (b6_0 G b0_6))
              · rcases e10 G with r1_2|b1_2
                · rcases e5 G with r0_7|b0_7
                  · rcases e14 G with r1_6|b1_6
                    · rcases e59 G with r9_11|b9_11
                      · exact Or.inl (fast9 146744268571425 0 1 2 3 10 8 9 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_10 (r10_8 G r8_10) (r8_9 G) r9_11 (r11_7 G r7_11) (r7_0 G r0_7))
                      · rcases e43 G with r5_7|b5_7
                        · rcases e24 G with r2_8|b2_8
                          · exact Or.inl (fast9 148453668709665 0 1 5 8 2 3 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 (r8_2 G r2_8) (r2_3 G) r3_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
                          · rcases e47 G with r5_11|b5_11
                            · exact Or.inl (fast9 111087457420065 0 1 2 3 10 11 5 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_10 (r10_11 G) (r11_5 G r5_11) r5_8 (r8_7 G r7_8) (r7_0 G r0_7))
                            · rcases e37 G with r4_7|b4_7
                              · exact Or.inl (fast9 5525751743265 0 1 2 3 10 8 5 4 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_10 (r10_8 G r8_10) (r8_5 G r5_8) (r5_4 G) r4_7 (r7_0 G r0_7))
                              · exact Or.inr (fast10 151321704804865 0 2 3 6 7 4 5 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_11 (b11_10 G) (b10_9 G b9_10) (b9_0 G b0_9))
                        · exact Or.inr (fast10 151321703821825 0 2 3 6 7 5 4 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_11 (b11_10 G) (b10_9 G b9_10) (b9_0 G b0_9))
                    · rcases e47 G with r5_11|b5_11
                      · exact Or.inl (fast9 111087457420065 0 1 2 3 10 11 5 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_10 (r10_11 G) (r11_5 G r5_11) r5_8 (r8_7 G r7_8) (r7_0 G r0_7))
                      · exact Or.inr (fast10 151320345859105 0 1 6 2 3 4 5 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_2 G b2_6) (b2_3 G) b3_4 (b4_5 G) b5_11 (b11_10 G) (b10_9 G b9_10) (b9_0 G b0_9))
                  · rcases e29 G with r3_5|b3_5
                    · rcases e17 G with r1_9|b1_9
                      · exact Or.inl (fast9 111705392689680 1 2 3 5 10 11 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_5 r5_10 (r10_11 G) (r11_7 G r7_11) r7_8 (r8_9 G) (r9_1 G r1_9))
                      · exact Or.inr (fast10 92567970940705 0 1 9 10 11 4 2 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 b9_10 (b10_11 G) (b11_4 G b4_11) (b4_2 G b2_4) (b2_3 G) b3_6 (b6_7 G) (b7_0 G b0_7))
                    · exact Or.inr (fast10 113802293359105 0 2 3 5 4 11 10 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 (b5_4 G) b4_11 (b11_10 G) (b10_9 G b9_10) (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
                · rcases e43 G with r5_7|b5_7
                  · rcases e5 G with r0_7|b0_7
                    · rcases e53 G with r7_9|b7_9
                      · rcases e24 G with r2_8|b2_8
                        · exact Or.inl (fast9 148453668709665 0 1 5 8 2 3 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 (r8_2 G r2_8) (r2_3 G) r3_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
                        · rcases e42 G with r5_6|b5_6
                          · rcases e3 G with r0_5|b0_5
                            · exact Or.inl (fast9 57610419044385 0 1 11 10 8 9 7 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_5 G r5_6) (r5_0 G r0_5))
                            · exact Or.inr (fast10 148846481589025 0 1 2 3 6 9 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_6 b6_9 b9_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
                          · exact Or.inr (fast10 151320378426145 0 1 2 3 6 5 4 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_6 (b6_5 G b5_6) (b5_4 G) b4_11 (b11_10 G) (b10_9 G b9_10) (b9_0 G b0_9))
                      · exact Or.inr (fast10 167608498930465 0 1 2 3 6 7 9 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_6 (b6_7 G) b7_9 b9_10 (b10_11 G) (b11_4 G b4_11) (b4_0 G b0_4))
                    · exact Or.inr (fast10 113802289169185 0 1 2 3 4 11 10 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 b4_11 (b11_10 G) (b10_9 G b9_10) (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
                  · exact Or.inr (fast10 151321703809825 0 1 2 6 7 5 4 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_11 (b11_10 G) (b10_9 G b9_10) (b9_0 G b0_9))
          · rcases e24 G with r2_8|b2_8
            · rcases e3 G with r0_5|b0_5
              · exact Or.inl (fast9 75901476824865 0 1 7 11 10 3 2 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) r2_8 (r8_5 G r5_8) (r5_0 G r0_5))
              · exact Or.inr (fast10 148710653243905 0 2 3 9 6 7 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_9 (b9_6 G b6_9) (b6_7 G) b7_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
            · exact Or.inr (fast10 57901897119745 0 4 11 10 7 6 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 b4_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_8 (b8_9 G) (b9_0 G b0_9))
    · rcases e21 G with r2_5|b2_5
      · rcases e8 G with r0_10|b0_10
        · rcases e12 G with r1_4|b1_4
          · rcases e53 G with r7_9|b7_9
            · exact Or.inl (fast9 151068768141345 0 1 4 5 8 9 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_8 (r8_9 G) (r9_7 G r7_9) r7_11 (r11_10 G) (r10_0 G r0_10))
            · rcases e48 G with r6_8|b6_8
              · exact Or.inl (fast9 150656551944225 0 1 4 5 8 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_8 (r8_6 G r6_8) (r6_7 G) r7_11 (r11_10 G) (r10_0 G r0_10))
              · rcases e50 G with r6_10|b6_10
                · exact Or.inl (fast9 164929012388880 1 4 5 2 3 10 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_10 (r10_6 G r6_10) (r6_7 G) r7_11 (r11_1 G r1_11))
                · rcases e2 G with r0_4|b0_4
                  · exact Or.inl (fast9 75867116627745 0 1 7 11 10 3 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) r2_5 (r5_4 G) (r4_0 G r0_4))
                  · exact Or.inr (fast10 167423848886785 0 2 3 9 8 7 6 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) b6_10 (b10_11 G) (b11_4 G b4_11) (b4_0 G b0_4))
          · rcases e42 G with r5_6|b5_6
            · exact Or.inl (fast9 62673326737185 0 1 11 7 6 5 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_7 G r7_11) (r7_6 G) (r6_5 G r5_6) (r5_2 G r2_5) (r2_3 G) r3_10 (r10_0 G r0_10))
            · exact Or.inr (fast10 581519514145 0 1 4 5 6 7 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 (b6_7 G) b7_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
        · exact Or.inr (fast10 169833006641665 0 2 3 6 7 8 9 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_6 (b6_7 G) b7_8 (b8_9 G) (b9_4 G b4_9) b4_11 (b11_10 G) (b10_0 G b0_10))
      · rcases e8 G with r0_10|b0_10
        · rcases e11 G with r1_3|b1_3
          · rcases e50 G with r6_10|b6_10
            · rcases e12 G with r1_4|b1_4
              · rcases e9 G with r0_11|b0_11
                · exact Or.inl (fast9 164950488317985 0 1 4 5 8 10 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_8 r8_10 (r10_6 G r6_10) (r6_7 G) r7_11 (r11_0 G r0_11))
                · exact Or.inr (fast10 176073350932225 0 9 8 7 6 3 2 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_5 (b5_4 G) b4_11 (b11_0 G b0_11))
              · exact Or.inr (fast10 728118813985 0 1 4 5 2 3 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_6 (b6_7 G) b7_8 (b8_9 G) (b9_0 G b0_9))
            · exact Or.inr (fast10 95286117794305 0 2 5 4 11 10 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 b2_5 (b5_4 G) b4_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) b7_8 (b8_9 G) (b9_0 G b0_9))
          · exact Or.inr (fast10 728120046625 0 1 3 2 5 4 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_5 (b5_4 G) b4_6 (b6_7 G) b7_8 (b8_9 G) (b9_0 G b0_9))
        · exact Or.inr (fast10 169833006641665 0 2 3 6 7 8 9 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_6 (b6_7 G) b7_8 (b8_9 G) (b9_4 G b4_9) b4_11 (b11_10 G) (b10_0 G b0_10))

theorem b910_676 (b0_2 : G.blue 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (r1_5 : G.red 1 5) (_b3_9 : G.blue 3 9) (r7_11 : G.red 7 11) (_r1_7 : G.red 1 7) (b4_9 : G.blue 4 9) (r5_10 : G.red 5 10) (b0_9 : G.blue 0 9) (r1_11 : G.red 1 11) (b6_9 : G.blue 6 9) (b2_9 : G.blue 2 9) (r5_8 : G.red 5 8) (b3_6 : G.blue 3 6) (b4_11 : G.blue 4 11) (r1_10 : G.red 1 10) (b3_10 : G.blue 3 10) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e48 G with r6_8|b6_8
  · rcases e5 G with r0_7|b0_7
    · rcases e2 G with r0_4|b0_4
      · exact Or.inl (fast9 73698795651105 0 1 10 11 7 6 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) r6_8 (r8_5 G r5_8) (r5_4 G) (r4_0 G r0_4))
      · rcases e10 G with r1_2|b1_2
        · rcases e28 G with r3_4|b3_4
          · exact Or.inl (fast9 32621544225 0 1 2 3 4 5 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_4 (r4_5 G) r5_8 (r8_6 G r6_8) (r6_7 G) (r7_0 G r0_7))
          · rcases e47 G with r5_11|b5_11
            · rcases e20 G with r2_4|b2_4
              · exact Or.inl (fast9 148462260978465 0 1 2 4 5 8 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_4 (r4_5 G) r5_8 r8_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
              · rcases e29 G with r3_5|b3_5
                · exact Or.inl (fast9 148462260732705 0 1 2 3 5 8 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 r5_8 r8_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
                · rcases e8 G with r0_10|b0_10
                  · rcases e45 G with r5_9|b5_9
                    · exact Or.inl (fast9 150931428605985 0 1 5 9 8 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) r7_11 (r11_10 G) (r10_0 G r0_10))
                    · rcases e12 G with r1_4|b1_4
                      · exact Or.inl (fast9 150656551944225 0 1 4 5 8 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_8 (r8_6 G r6_8) (r6_7 G) r7_11 (r11_10 G) (r10_0 G r0_10))
                      · rcases e23 G with r2_7|b2_7
                        · exact Or.inl (fast9 150660027777825 0 1 2 7 6 8 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_7 (r7_6 G) r6_8 (r8_5 G r5_8) r5_11 (r11_10 G) (r10_0 G r0_10))
                        · exact Or.inr (fast10 76555795785505 0 1 4 11 10 3 2 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_7 (b7_6 G) b6_9 (b9_0 G b0_9))
                  · rcases e53 G with r7_9|b7_9
                    · rcases e31 G with r3_7|b3_7
                      · exact Or.inl (fast9 167152702206480 1 2 3 7 6 8 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_7 (r7_6 G) r6_8 (r8_5 G r5_8) r5_10 (r10_11 G) (r11_1 G r1_11))
                      · rcases e51 G with r6_11|b6_11
                        · exact Or.inl (fast9 92941317046305 0 1 5 10 11 6 8 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_10 (r10_11 G) (r11_6 G r6_11) r6_8 (r8_9 G) (r9_7 G r7_9) (r7_0 G r0_7))
                        · rcases e38 G with r4_8|b4_8
                          · exact Or.inl (fast9 73699899605025 0 1 10 11 5 4 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) r4_8 (r8_6 G r6_8) (r6_7 G) (r7_0 G r0_7))
                          · exact Or.inr (fast10 169831735570945 0 2 3 5 4 8 9 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 (b5_4 G) b4_8 (b8_9 G) (b9_6 G b6_9) b6_11 (b11_10 G) (b10_0 G b0_10))
                    · rcases e16 G with r1_8|b1_8
                      · rcases e12 G with r1_4|b1_4
                        · exact Or.inl (fast9 94590619287585 0 1 4 5 11 10 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_11 (r11_10 G) (r10_8 G r8_10) (r8_6 G r6_8) (r6_7 G) (r7_0 G r0_7))
                        · rcases e59 G with r9_11|b9_11
                          · exact Or.inl (fast9 92803911647265 0 1 5 10 11 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_10 (r10_11 G) (r11_9 G r9_11) (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_0 G r0_7))
                          · exact Or.inr (fast10 169876526421025 0 1 4 2 3 6 7 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_2 G b2_4) (b2_3 G) b3_6 (b6_7 G) b7_9 b9_11 (b11_10 G) (b10_0 G b0_10))
                      · exact Or.inr (fast10 169612561376545 0 1 8 9 2 3 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_5 (b5_4 G) b4_11 (b11_10 G) (b10_0 G b0_10))
            · rcases e53 G with r7_9|b7_9
              · rcases e14 G with r1_6|b1_6
                · rcases e20 G with r2_4|b2_4
                  · exact Or.inl (fast9 148462260978465 0 1 2 4 5 8 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_4 (r4_5 G) r5_8 r8_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
                  · rcases e29 G with r3_5|b3_5
                    · exact Or.inl (fast9 148462260732705 0 1 2 3 5 8 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 r5_8 r8_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
                    · rcases e8 G with r0_10|b0_10
                      · rcases e38 G with r4_8|b4_8
                        · exact Or.inl (fast9 150656550961185 0 1 5 4 8 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_8 (r8_6 G r6_8) (r6_7 G) r7_11 (r11_10 G) (r10_0 G r0_10))
                        · rcases e12 G with r1_4|b1_4
                          · exact Or.inl (fast9 150656551944225 0 1 4 5 8 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_8 (r8_6 G r6_8) (r6_7 G) r7_11 (r11_10 G) (r10_0 G r0_10))
                          · rcases e54 G with r7_10|b7_10
                            · rcases e51 G with r6_11|b6_11
                              · exact Or.inl (fast9 150995601457185 0 1 5 8 9 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) r6_11 (r11_10 G) (r10_0 G r0_10))
                              · exact Or.inr (fast10 132302273485345 0 1 4 8 9 6 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_8 (b8_9 G) (b9_6 G b6_9) b6_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
                            · exact Or.inr (fast10 94560017685025 0 1 4 5 11 10 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
                      · rcases e31 G with r3_7|b3_7
                        · exact Or.inl (fast9 167152702206480 1 2 3 7 6 8 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_7 (r7_6 G) r6_8 (r8_5 G r5_8) r5_10 (r10_11 G) (r11_1 G r1_11))
                        · exact Or.inr (fast10 169738274025985 0 2 3 7 6 9 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_7 (b7_6 G) b6_9 (b9_4 G b4_9) (b4_5 G) b5_11 (b11_10 G) (b10_0 G b0_10))
                · exact Or.inr (fast10 113936948300065 0 1 6 4 5 11 10 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) b5_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_9 (b9_0 G b0_9))
              · exact Or.inr (fast10 93048728400385 0 2 3 10 11 5 4 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_6 (b6_7 G) b7_9 (b9_0 G b0_9))
        · rcases e37 G with r4_7|b4_7
          · rcases e59 G with r9_11|b9_11
            · exact Or.inl (fast9 92803911647265 0 1 5 10 11 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_10 (r10_11 G) (r11_9 G r9_11) (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_0 G r0_7))
            · rcases e6 G with r0_8|b0_8
              · exact Or.inl (fast9 57215278252065 0 1 11 10 5 4 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) r4_7 (r7_6 G) r6_8 (r8_0 G r0_8))
              · exact Or.inr (fast10 111712234062625 0 1 2 3 10 11 4 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_10 (b10_11 G) (b11_4 G b4_11) b4_6 b6_9 (b9_8 G) (b8_0 G b0_8))
          · exact Or.inr (fast10 111740168127265 0 1 2 3 10 11 4 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_10 (b10_11 G) (b11_4 G b4_11) b4_7 (b7_6 G) b6_9 (b9_0 G b0_9))
    · rcases e45 G with r5_9|b5_9
      · rcases e10 G with r1_2|b1_2
        · rcases e12 G with r1_4|b1_4
          · exact Or.inl (fast9 150931428737040 1 4 5 9 8 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) r5_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) r7_11 (r11_10 G) (r10_1 G r1_10))
          · exact Or.inr (fast10 76418893702945 0 1 4 11 10 3 2 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_9 (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
        · exact Or.inr (fast10 111603266044705 0 1 2 3 10 11 4 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_10 (b10_11 G) (b11_4 G b4_11) b4_9 (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
      · exact Or.inr (fast10 92911575642625 0 2 3 10 11 4 5 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_9 (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
  · rcases e43 G with r5_7|b5_7
    · rcases e17 G with r1_9|b1_9
      · rcases e5 G with r0_7|b0_7
        · rcases e10 G with r1_2|b1_2
          · rcases e28 G with r3_4|b3_4
            · exact Or.inl (fast9 148436492305185 0 1 2 3 4 5 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_4 (r4_5 G) r5_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
            · rcases e42 G with r5_6|b5_6
              · rcases e32 G with r3_8|b3_8
                · exact Or.inl (fast9 148457966813985 0 1 2 3 8 5 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_8 (r8_5 G r5_8) r5_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
                · rcases e3 G with r0_5|b0_5
                  · exact Or.inl (fast9 111276035407905 0 1 9 8 10 11 7 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_5 G r5_6) (r5_0 G r0_5))
                  · rcases e50 G with r6_10|b6_10
                    · exact Or.inl (fast9 148659929874465 0 1 9 8 5 6 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_5 G r5_8) r5_6 r6_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
                    · exact Or.inr (fast10 148794958754305 0 2 3 8 9 6 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_8 (b8_9 G) (b9_6 G b6_9) b6_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
              · exact Or.inr (fast10 93084968169985 0 2 3 10 11 4 5 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_6 b6_8 (b8_9 G) (b9_0 G b0_9))
          · exact Or.inr (fast10 111776658572065 0 1 2 3 10 11 4 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_10 (b10_11 G) (b11_4 G b4_11) b4_6 b6_8 (b8_9 G) (b9_0 G b0_9))
        · exact Or.inr (fast10 92877208564225 0 2 3 10 11 4 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_10 (b10_11 G) (b11_4 G b4_11) b4_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_0 G b0_7))
      · exact Or.inr (fast10 132164817951265 0 1 9 8 6 4 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_6 G b6_8) (b6_4 G b4_6) b4_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
    · exact Or.inr (fast10 93048477725185 0 2 3 10 11 4 5 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_7 (b7_6 G) b6_9 (b9_0 G b0_9))

theorem b910_677 (b0_2 : G.blue 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (r1_5 : G.red 1 5) (b3_9 : G.blue 3 9) (r7_11 : G.red 7 11) (r1_7 : G.red 1 7) (b4_9 : G.blue 4 9) (r5_10 : G.red 5 10) (b0_9 : G.blue 0 9) (r1_11 : G.red 1 11) (b6_9 : G.blue 6 9) (b2_9 : G.blue 2 9) (b5_8 : G.blue 5 8) (r3_7 : G.red 3 7) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e51 G with r6_11|b6_11
  · rcases e20 G with r2_4|b2_4
    · rcases e18 G with r1_10|b1_10
      · exact Or.inl (fast9 150634823373840 1 5 4 2 3 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_7 (r7_6 G) r6_11 (r11_10 G) (r10_1 G r1_10))
      · rcases e57 G with r8_11|b8_11
        · exact Or.inl (fast9 95684162822400 2 3 7 6 11 8 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) r6_11 (r11_8 G r8_11) r8_10 (r10_5 G r5_10) (r5_4 G) (r4_2 G r2_4))
        · exact Or.inr (fast10 74238516501025 0 1 10 11 8 5 4 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_8 G b8_11) (b8_5 G b5_8) (b5_4 G) b4_9 (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
    · rcases e5 G with r0_7|b0_7
      · rcases e28 G with r3_4|b3_4
        · rcases e22 G with r2_6|b2_6
          · exact Or.inl (fast9 140740025144865 0 1 5 4 3 2 6 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_6 r6_11 (r11_7 G r7_11) (r7_0 G r0_7))
          · rcases e24 G with r2_8|b2_8
            · exact Or.inl (fast9 148462257784080 1 5 4 3 2 8 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_8 r8_10 (r10_11 G) (r11_7 G r7_11) (r7_1 G r1_7))
            · rcases e18 G with r1_10|b1_10
              · rcases e45 G with r5_9|b5_9
                · exact Or.inl (fast9 130041278103585 0 1 5 9 8 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_8 G) r8_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_0 G r0_7))
                · rcases e9 G with r0_11|b0_11
                  · exact Or.inl (fast9 161630227095585 0 1 10 5 4 3 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_5 G r5_10) (r5_4 G) (r4_3 G r3_4) r3_7 (r7_6 G) r6_11 (r11_0 G r0_11))
                  · rcases e54 G with r7_10|b7_10
                    · rcases e14 G with r1_6|b1_6
                      · exact Or.inl (fast9 75868775350305 0 1 6 11 10 5 4 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) (r4_3 G r3_4) r3_7 (r7_0 G r0_7))
                      · rcases e26 G with r2_10|b2_10
                        · exact Or.inl (fast9 148436489098785 0 1 5 4 3 2 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
                        · exact Or.inr (fast10 186324327073825 0 1 6 4 5 8 9 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) b5_8 (b8_9 G) (b9_2 G b2_9) b2_10 (b10_11 G) (b11_0 G b0_11))
                    · exact Or.inr (fast10 186094613574145 0 2 3 9 5 4 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_9 (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
              · rcases e41 G with r4_11|b4_11
                · rcases e59 G with r9_11|b9_11
                  · exact Or.inl (fast9 127979693801505 0 1 5 10 8 9 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_10 (r10_8 G r8_10) (r8_9 G) r9_11 (r11_6 G r6_11) (r6_7 G) (r7_0 G r0_7))
                  · exact Or.inr (fast10 74036805110305 0 1 10 11 9 8 5 4 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_6 (b6_2 G b2_6) (b2_0 G b0_2))
                · exact Or.inr (fast10 74384545257505 0 1 10 11 4 5 8 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_8 (b8_2 G b2_8) (b2_3 G) b3_9 (b9_0 G b0_9))
        · rcases e16 G with r1_8|b1_8
          · rcases e45 G with r5_9|b5_9
            · exact Or.inl (fast9 130041278103585 0 1 5 9 8 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_8 G) r8_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_0 G r0_7))
            · rcases e24 G with r2_8|b2_8
              · exact Or.inl (fast9 73707630393360 1 5 10 11 6 7 3 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 r5_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_8 (r8_1 G r1_8))
              · rcases e41 G with r4_11|b4_11
                · exact Or.inl (fast9 127558789496865 0 1 8 10 5 4 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_10 (r10_5 G r5_10) (r5_4 G) r4_11 (r11_6 G r6_11) (r6_7 G) (r7_0 G r0_7))
                · rcases e54 G with r7_10|b7_10
                  · rcases e18 G with r1_10|b1_10
                    · rcases e38 G with r4_8|b4_8
                      · exact Or.inl (fast9 129766400458785 0 1 5 4 8 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_8 r8_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_0 G r0_7))
                      · rcases e21 G with r2_5|b2_5
                        · exact Or.inl (fast9 131981494993680 1 5 2 3 7 6 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_2 G r2_5) (r2_3 G) r3_7 (r7_6 G) r6_11 (r11_10 G) (r10_8 G r8_10) (r8_1 G r1_8))
                        · rcases e53 G with r7_9|b7_9
                          · rcases e2 G with r0_4|b0_4
                            · exact Or.inl (fast9 113538811625505 0 1 8 9 7 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_7 G r7_9) r7_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) (r4_0 G r0_4))
                            · rcases e11 G with r1_3|b1_3
                              · rcases e22 G with r2_6|b2_6
                                · exact Or.inl (fast9 92361496495905 0 1 5 10 11 6 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_10 (r10_11 G) (r11_6 G r6_11) (r6_2 G r2_6) (r2_3 G) r3_7 (r7_0 G r0_7))
                                · rcases e26 G with r2_10|b2_10
                                  · exact Or.inl (fast9 163163525882640 1 3 2 10 8 9 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_10 (r10_8 G r8_10) (r8_9 G) (r9_7 G r7_9) (r7_6 G) r6_11 (r11_1 G r1_11))
                                  · rcases e14 G with r1_6|b1_6
                                    · rcases e9 G with r0_11|b0_11
                                      · exact Or.inl (fast9 163163529019425 0 1 5 10 8 9 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_10 (r10_8 G r8_10) (r8_9 G) (r9_7 G r7_9) (r7_6 G) r6_11 (r11_0 G r0_11))
                                      · rcases e12 G with r1_4|b1_4
                                        · exact Or.inl (fast9 163163529150480 1 4 5 10 8 9 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) r5_10 (r10_8 G r8_10) (r8_9 G) (r9_7 G r7_9) (r7_6 G) r6_11 (r11_1 G r1_11))
                                        · exact Or.inr (fast10 186251261212705 0 1 4 5 8 9 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_10 (b10_11 G) (b11_0 G b0_11))
                                    · exact Or.inr (fast10 111776583058465 0 1 6 2 10 11 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_2 G b2_6) b2_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_8 (b8_9 G) (b9_0 G b0_9))
                              · rcases e26 G with r2_10|b2_10
                                · rcases e37 G with r4_7|b4_7
                                  · rcases e9 G with r0_11|b0_11
                                    · exact Or.inl (fast9 167127113033505 0 1 5 4 7 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_7 (r7_3 G r3_7) (r3_2 G) r2_10 (r10_11 G) (r11_0 G r0_11))
                                    · rcases e58 G with r9_10|b9_10
                                      · exact Or.inl (fast9 8286067971600 1 5 4 7 3 2 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_7 (r7_3 G r3_7) (r3_2 G) r2_10 (r10_9 G r9_10) (r9_8 G) (r8_1 G r1_8))
                                      · exact Or.inr (fast10 186397292311585 0 1 3 2 4 5 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_4 (b4_5 G) b5_8 (b8_9 G) b9_10 (b10_11 G) (b11_0 G b0_11))
                                  · exact Or.inr (fast10 509362189345 0 1 3 2 5 8 9 6 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_5 b5_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_4 G b4_7) (b4_0 G b0_4))
                                · exact Or.inr (fast10 111776532739105 0 1 3 2 10 11 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_8 (b8_9 G) (b9_0 G b0_9))
                          · rcases e26 G with r2_10|b2_10
                            · rcases e9 G with r0_11|b0_11
                              · exact Or.inl (fast9 162729737348385 0 1 5 10 2 3 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_10 (r10_2 G r2_10) (r2_3 G) r3_7 (r7_6 G) r6_11 (r11_0 G r0_11))
                              · rcases e50 G with r6_10|b6_10
                                · rcases e14 G with r1_6|b1_6
                                  · rcases e30 G with r3_6|b3_6
                                    · rcases e2 G with r0_4|b0_4
                                      · exact Or.inl (fast9 113251099164705 0 1 6 3 7 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_3 G r3_6) r3_7 r7_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) (r4_0 G r0_4))
                                      · rcases e59 G with r9_11|b9_11
                                        · exact Or.inl (fast9 127979693801505 0 1 5 10 8 9 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_10 (r10_8 G r8_10) (r8_9 G) r9_11 (r11_6 G r6_11) (r6_7 G) (r7_0 G r0_7))
                                        · rcases e40 G with r4_10|b4_10
                                          · exact Or.inl (fast9 5500111713825 0 1 5 4 10 2 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_2 G r2_10) (r2_3 G) r3_6 (r6_7 G) (r7_0 G r0_7))
                                          · rcases e17 G with r1_9|b1_9
                                            · exact Or.inl (fast9 5723446605345 0 1 9 8 10 2 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_2 G r2_10) (r2_3 G) r3_6 (r6_7 G) (r7_0 G r0_7))
                                            · exact Or.inr (fast10 186049401210145 0 1 9 3 2 8 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_3 G b3_9) (b3_2 G) b2_8 (b8_5 G b5_8) (b5_4 G) b4_10 (b10_11 G) (b11_0 G b0_11))
                                    · exact Or.inr (fast10 176365660353025 0 2 3 6 7 9 8 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_6 (b6_7 G) b7_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_11 (b11_0 G b0_11))
                                  · exact Or.inr (fast10 176266590906145 0 1 6 7 9 3 2 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_9 (b9_3 G b3_9) (b3_2 G) b2_5 (b5_4 G) b4_11 (b11_0 G b0_11))
                                · exact Or.inr (fast10 186324410970625 0 2 3 4 5 8 9 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_4 (b4_5 G) b5_8 (b8_9 G) (b9_6 G b6_9) b6_10 (b10_11 G) (b11_0 G b0_11))
                            · rcases e14 G with r1_6|b1_6
                              · rcases e11 G with r1_3|b1_3
                                · rcases e17 G with r1_9|b1_9
                                  · rcases e12 G with r1_4|b1_4
                                    · rcases e22 G with r2_6|b2_6
                                      · exact Or.inl (fast9 92361496495905 0 1 5 10 11 6 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_10 (r10_11 G) (r11_6 G r6_11) (r6_2 G r2_6) (r2_3 G) r3_7 (r7_0 G r0_7))
                                      · rcases e47 G with r5_11|b5_11
                                        · exact Or.inl (fast9 128868755177505 0 1 9 8 10 5 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_5 G r5_10) r5_11 (r11_6 G r6_11) (r6_7 G) (r7_0 G r0_7))
                                        · exact Or.inr (fast10 169768590188800 2 3 4 6 7 9 8 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 b4_6 (b6_7 G) b7_9 (b9_8 G) (b8_5 G b5_8) b5_11 (b11_10 G) (b10_2 G b2_10))
                                    · rcases e29 G with r3_5|b3_5
                                      · exact Or.inl (fast9 113903692427280 1 5 3 7 6 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_3 G r3_5) r3_7 (r7_6 G) r6_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_1 G r1_9))
                                      · exact Or.inr (fast10 443799542305 0 1 4 6 7 9 8 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 (b6_7 G) b7_9 (b9_8 G) (b8_5 G b5_8) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
                                  · rcases e1 G with r0_3|b0_3
                                    · rcases e22 G with r2_6|b2_6
                                      · exact Or.inl (fast9 92361496495905 0 1 5 10 11 6 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_10 (r10_11 G) (r11_6 G r6_11) (r6_2 G r2_6) (r2_3 G) r3_7 (r7_0 G r0_7))
                                      · rcases e12 G with r1_4|b1_4
                                        · exact Or.inl (fast9 111052943757345 0 1 4 5 10 11 6 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_3 G r3_7) (r3_0 G r0_3))
                                        · rcases e9 G with r0_11|b0_11
                                          · rcases e23 G with r2_7|b2_7
                                            · exact Or.inl (fast9 92360959629345 0 1 5 10 11 6 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_2 G r2_7) (r2_3 G) (r3_0 G r0_3))
                                            · rcases e8 G with r0_10|b0_10
                                              · rcases e50 G with r6_10|b6_10
                                                · rcases e29 G with r3_5|b3_5
                                                  · rcases e2 G with r0_4|b0_4
                                                    · exact Or.inl (fast9 113250864279585 0 1 3 7 6 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_7 (r7_6 G) r6_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) (r4_0 G r0_4))
                                                    · rcases e32 G with r3_8|b3_8
                                                      · exact Or.inl (fast9 129766400213025 0 1 5 3 8 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) r3_8 r8_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_0 G r0_7))
                                                      · exact Or.inr (fast10 711224157985 0 1 4 5 8 3 2 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 (b8_3 G b3_8) (b3_2 G) b2_6 (b6_7 G) b7_9 (b9_0 G b0_9))
                                                  · exact Or.inr (fast10 727267374625 0 1 4 6 7 2 3 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_5 b5_8 (b8_9 G) (b9_0 G b0_9))
                                                · exact Or.inr (fast10 10331414006305 0 1 4 5 8 9 7 6 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) b6_10 (b10_2 G b2_10) (b2_0 G b0_2))
                                              · exact Or.inr (fast10 11431177292065 0 1 4 5 8 9 6 7 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_2 G b2_7) b2_10 (b10_0 G b0_10))
                                          · exact Or.inr (fast10 186251261212705 0 1 4 5 8 9 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_10 (b10_11 G) (b11_0 G b0_11))
                                    · exact Or.inr (fast10 241683573025 0 1 9 7 6 4 5 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_8 (b8_2 G b2_8) (b2_3 G) (b3_0 G b0_3))
                                · exact Or.inr (fast10 711226504225 0 1 3 2 8 5 4 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_8 (b8_5 G b5_8) (b5_4 G) b4_6 (b6_7 G) b7_9 (b9_0 G b0_9))
                              · exact Or.inr (fast10 150977821215265 0 1 6 7 9 5 4 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_9 (b9_5 G b5_9) (b5_4 G) b4_11 (b11_10 G) (b10_2 G b2_10) (b2_0 G b0_2))
                    · exact Or.inr (fast10 74384545257505 0 1 10 11 4 5 8 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_8 (b8_2 G b2_8) (b2_3 G) b3_9 (b9_0 G b0_9))
                  · exact Or.inr (fast10 129992899436800 2 3 9 6 7 10 11 4 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_9 (b9_6 G b6_9) (b6_7 G) b7_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_8 (b8_2 G b2_8))
          · rcases e53 G with r7_9|b7_9
            · rcases e9 G with r0_11|b0_11
              · exact Or.inl (fast9 163163529019425 0 1 5 10 8 9 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_10 (r10_8 G r8_10) (r8_9 G) (r9_7 G r7_9) (r7_6 G) r6_11 (r11_0 G r0_11))
              · rcases e26 G with r2_10|b2_10
                · rcases e54 G with r7_10|b7_10
                  · rcases e41 G with r4_11|b4_11
                    · exact Or.inl (fast9 94560419350305 0 1 5 4 11 10 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_10 G) (r10_2 G r2_10) (r2_3 G) r3_7 (r7_0 G r0_7))
                    · rcases e34 G with r3_10|b3_10
                      · rcases e23 G with r2_7|b2_7
                        · rcases e38 G with r4_8|b4_8
                          · exact Or.inl (fast9 6620963964705 0 1 5 4 8 10 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_8 r8_10 (r10_2 G r2_10) (r2_3 G) r3_7 (r7_0 G r0_7))
                          · rcases e2 G with r0_4|b0_4
                            · exact Or.inl (fast9 60474557793825 0 1 11 6 7 2 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_6 G r6_11) (r6_7 G) (r7_2 G r2_7) r2_10 (r10_5 G r5_10) (r5_4 G) (r4_0 G r0_4))
                            · rcases e30 G with r3_6|b3_6
                              · exact Or.inl (fast9 92361496492065 0 1 5 10 11 6 3 2 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_10 (r10_11 G) (r11_6 G r6_11) (r6_3 G r3_6) (r3_2 G) r2_7 (r7_0 G r0_7))
                              · rcases e40 G with r4_10|b4_10
                                · exact Or.inl (fast9 162729736496400 1 5 4 10 2 3 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_10 (r10_2 G r2_10) (r2_3 G) r3_7 (r7_6 G) r6_11 (r11_1 G r1_11))
                                · exact Or.inr (fast10 186105345893665 0 1 8 9 2 3 6 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_6 (b6_4 G b4_6) b4_10 (b10_11 G) (b11_0 G b0_11))
                        · exact Or.inr (fast10 702382696225 0 1 8 5 4 3 2 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_5 G b5_8) (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_7 (b7_6 G) b6_9 (b9_0 G b0_9))
                      · exact Or.inr (fast10 186242671413025 0 1 8 5 4 9 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_5 G b5_8) (b5_4 G) b4_9 (b9_2 G b2_9) (b2_3 G) b3_10 (b10_11 G) (b11_0 G b0_11))
                  · exact Or.inr (fast10 186244936302625 0 1 8 5 4 9 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_5 G b5_8) (b5_4 G) b4_9 (b9_6 G b6_9) (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
                · exact Or.inr (fast10 186242671409185 0 1 8 5 4 9 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_5 G b5_8) (b5_4 G) b4_9 (b9_3 G b3_9) (b3_2 G) b2_10 (b10_11 G) (b11_0 G b0_11))
            · exact Or.inr (fast10 564624988705 0 1 8 5 4 6 7 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_5 G b5_8) (b5_4 G) b4_6 (b6_7 G) b7_9 (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
      · rcases e10 G with r1_2|b1_2
        · rcases e34 G with r3_10|b3_10
          · rcases e16 G with r1_8|b1_8
            · rcases e45 G with r5_9|b5_9
              · exact Or.inl (fast9 95147491602960 1 2 3 7 11 10 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_7 r7_11 (r11_10 G) (r10_5 G r5_10) r5_9 (r9_8 G) (r8_1 G r1_8))
              · rcases e38 G with r4_8|b4_8
                · exact Or.inl (fast9 94597736313360 1 2 3 7 11 10 5 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_7 r7_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) r4_8 (r8_1 G r1_8))
                · rcases e41 G with r4_11|b4_11
                  · exact Or.inl (fast9 127545904607760 1 2 3 10 5 4 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_10 (r10_5 G r5_10) (r5_4 G) r4_11 (r11_6 G r6_11) (r6_7 G) (r7_1 G r1_7))
                  · rcases e18 G with r1_10|b1_10
                    · rcases e50 G with r6_10|b6_10
                      · rcases e28 G with r3_4|b3_4
                        · exact Or.inl (fast9 164929014608400 1 2 3 4 5 10 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_4 (r4_5 G) r5_10 (r10_6 G r6_10) (r6_7 G) r7_11 (r11_1 G r1_11))
                        · rcases e59 G with r9_11|b9_11
                          · exact Or.inl (fast9 165507722392080 1 2 3 7 6 10 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_7 (r7_6 G) r6_10 (r10_8 G r8_10) (r8_9 G) r9_11 (r11_1 G r1_11))
                          · rcases e9 G with r0_11|b0_11
                            · rcases e26 G with r2_10|b2_10
                              · exact Or.inl (fast9 162729737348385 0 1 5 10 2 3 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_10 (r10_2 G r2_10) (r2_3 G) r3_7 (r7_6 G) r6_11 (r11_0 G r0_11))
                              · exact Or.inr (fast10 74249941615105 0 2 10 11 4 5 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 b2_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
                            · rcases e54 G with r7_10|b7_10
                              · rcases e26 G with r2_10|b2_10
                                · rcases e35 G with r3_11|b3_11
                                  · rcases e2 G with r0_4|b0_4
                                    · exact Or.inl (fast9 7698033230625 0 1 2 3 7 6 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_7 (r7_6 G) r6_10 (r10_5 G r5_10) (r5_4 G) (r4_0 G r0_4))
                                    · rcases e40 G with r4_10|b4_10
                                      · exact Or.inl (fast9 113250865263120 1 2 3 7 6 11 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_7 (r7_6 G) r6_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) (r5_1 G r1_5))
                                      · rcases e22 G with r2_6|b2_6
                                        · rcases e53 G with r7_9|b7_9
                                          · exact Or.inl (fast9 163163525886480 1 2 3 10 8 9 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_10 (r10_8 G r8_10) (r8_9 G) (r9_7 G r7_9) (r7_6 G) r6_11 (r11_1 G r1_11))
                                          · rcases e32 G with r3_8|b3_8
                                            · exact Or.inl (fast9 73707378738960 1 5 10 11 7 6 2 3 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 r5_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_8 (r8_1 G r1_8))
                                            · exact Or.inr (fast10 186179970937345 0 2 3 8 9 7 6 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) b4_10 (b10_11 G) (b11_0 G b0_11))
                                        · exact Or.inr (fast10 176575290430465 0 7 6 2 3 4 5 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_4 (b4_5 G) b5_8 (b8_9 G) b9_11 (b11_0 G b0_11))
                                  · exact Or.inr (fast10 70951406744065 0 2 3 11 4 5 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_11 (b11_4 G b4_11) (b4_5 G) b5_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
                                · exact Or.inr (fast10 74249941615105 0 2 10 11 4 5 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 b2_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
                              · exact Or.inr (fast10 151142589018625 0 2 3 4 5 8 9 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_4 (b4_5 G) b5_8 (b8_9 G) b9_11 (b11_10 G) (b10_7 G b7_10) (b7_0 G b0_7))
                      · exact Or.inr (fast10 132219114238465 0 2 3 9 5 4 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_9 (b9_5 G b5_9) (b5_4 G) b4_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_0 G b0_7))
                    · exact Or.inr (fast10 74219870582305 0 1 10 11 4 2 3 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_4 G b4_11) (b4_2 G b2_4) (b2_3 G) b3_9 (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
            · exact Or.inr (fast10 565480617505 0 1 8 5 4 2 3 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_5 G b5_8) (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_9 (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
          · rcases e59 G with r9_11|b9_11
            · rcases e8 G with r0_10|b0_10
              · exact Or.inl (fast9 115965459186465 0 1 2 3 7 11 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_7 r7_11 (r11_9 G r9_11) (r9_8 G) r8_10 (r10_0 G r0_10))
              · exact Or.inr (fast10 11502515165185 0 7 6 4 5 8 9 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_10 (b10_0 G b0_10))
            · rcases e12 G with r1_4|b1_4
              · exact Or.inl (fast9 113250864280080 1 2 3 7 6 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_7 (r7_6 G) r6_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) (r4_1 G r1_4))
              · exact Or.inr (fast10 130294963459105 0 1 4 2 3 10 11 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_2 G b2_4) (b2_3 G) b3_10 (b10_11 G) (b11_9 G b9_11) (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
        · exact Or.inr (fast10 372210418465 0 1 2 3 9 8 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
  · rcases e8 G with r0_10|b0_10
    · rcases e20 G with r2_4|b2_4
      · exact Or.inl (fast9 150634975487265 0 1 5 4 2 3 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_7 r7_11 (r11_10 G) (r10_0 G r0_10))
      · rcases e18 G with r1_10|b1_10
        · rcases e26 G with r2_10|b2_10
          · rcases e5 G with r0_7|b0_7
            · rcases e28 G with r3_4|b3_4
              · exact Or.inl (fast9 148436489098785 0 1 5 4 3 2 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
              · rcases e14 G with r1_6|b1_6
                · rcases e41 G with r4_11|b4_11
                  · exact Or.inl (fast9 97858148923425 0 1 5 4 11 7 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_7 G r7_11) (r7_3 G r3_7) (r3_2 G) r2_10 (r10_0 G r0_10))
                  · rcases e38 G with r4_8|b4_8
                    · exact Or.inl (fast9 6620963964705 0 1 5 4 8 10 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_8 r8_10 (r10_2 G r2_10) (r2_3 G) r3_7 (r7_0 G r0_7))
                    · rcases e2 G with r0_4|b0_4
                      · exact Or.inl (fast9 7697714468385 0 1 6 7 3 2 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_10 (r10_5 G r5_10) (r5_4 G) (r4_0 G r0_4))
                      · rcases e17 G with r1_9|b1_9
                        · rcases e52 G with r7_8|b7_8
                          · rcases e30 G with r3_6|b3_6
                            · exact Or.inl (fast9 10120385820705 0 1 9 8 7 6 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_10 (r10_0 G r0_10))
                            · rcases e9 G with r0_11|b0_11
                              · exact Or.inl (fast9 167350447925025 0 1 9 8 7 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_7 G r7_8) (r7_3 G r3_7) (r3_2 G) r2_10 (r10_11 G) (r11_0 G r0_11))
                              · rcases e54 G with r7_10|b7_10
                                · rcases e40 G with r4_10|b4_10
                                  · exact Or.inl (fast9 5052762907920 1 5 4 10 2 3 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_10 (r10_2 G r2_10) (r2_3 G) r3_7 r7_8 (r8_9 G) (r9_1 G r1_9))
                                  · exact Or.inr (fast10 186186907267585 0 2 3 6 9 8 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_6 b6_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_10 (b10_11 G) (b11_0 G b0_11))
                                · exact Or.inr (fast10 186253521990145 0 2 3 4 8 9 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_4 b4_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
                          · rcases e12 G with r1_4|b1_4
                            · rcases e34 G with r3_10|b3_10
                              · rcases e21 G with r2_5|b2_5
                                · exact Or.inl (fast9 150634976470305 0 1 4 5 2 3 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_7 r7_11 (r11_10 G) (r10_0 G r0_10))
                                · rcases e9 G with r0_11|b0_11
                                  · exact Or.inl (fast9 163829384443425 0 1 4 5 10 2 3 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_10 (r10_2 G r2_10) (r2_3 G) r3_7 r7_11 (r11_0 G r0_11))
                                  · exact Or.inr (fast10 176366543852545 0 4 5 2 3 9 8 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) b6_11 (b11_0 G b0_11))
                              · exact Or.inr (fast10 93087091536385 0 2 3 10 11 4 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_10 (b10_11 G) (b11_4 G b4_11) b4_6 (b6_7 G) b7_8 (b8_9 G) (b9_0 G b0_9))
                            · exact Or.inr (fast10 572963133985 0 1 4 5 8 7 6 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 (b8_7 G b7_8) (b7_6 G) b6_9 (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                        · rcases e35 G with r3_11|b3_11
                          · rcases e52 G with r7_8|b7_8
                            · rcases e45 G with r5_9|b5_9
                              · exact Or.inl (fast9 10193571182625 0 1 5 9 8 7 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_8 G) (r8_7 G r7_8) (r7_3 G r3_7) (r3_2 G) r2_10 (r10_0 G r0_10))
                              · rcases e59 G with r9_11|b9_11
                                · exact Or.inl (fast9 115965241085985 0 1 6 7 3 11 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_3 G r3_7) r3_11 (r11_9 G r9_11) (r9_8 G) r8_10 (r10_0 G r0_10))
                                · rcases e30 G with r3_6|b3_6
                                  · rcases e37 G with r4_7|b4_7
                                    · exact Or.inl (fast9 9897050929185 0 1 5 4 7 6 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_7 (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_10 (r10_0 G r0_10))
                                    · rcases e21 G with r2_5|b2_5
                                      · exact Or.inl (fast9 9931947267105 0 1 5 2 3 6 7 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_6 (r6_7 G) r7_8 r8_10 (r10_0 G r0_10))
                                      · rcases e58 G with r9_10|b9_10
                                        · exact Or.inl (fast9 7114932110625 0 1 6 3 2 10 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_3 G r3_6) (r3_2 G) r2_10 (r10_9 G r9_10) (r9_8 G) (r8_7 G r7_8) (r7_0 G r0_7))
                                        · exact Or.inr (fast10 92567115438625 0 1 9 10 11 6 7 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 b9_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_4 G b4_7) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
                                  · exact Or.inr (fast10 123368780503585 0 1 9 8 5 4 11 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_11 (b11_6 G b6_11) (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
                            · exact Or.inr (fast10 233345423905 0 1 9 6 7 8 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_6 G b6_9) (b6_7 G) b7_8 (b8_5 G b5_8) (b5_4 G) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
                          · exact Or.inr (fast10 140960949770785 0 1 9 8 5 4 6 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_6 b6_11 (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                · rcases e41 G with r4_11|b4_11
                  · exact Or.inl (fast9 97858148923425 0 1 5 4 11 7 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_7 G r7_11) (r7_3 G r3_7) (r3_2 G) r2_10 (r10_0 G r0_10))
                  · exact Or.inr (fast10 70948621752865 0 1 6 11 4 5 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_11 (b11_4 G b4_11) (b4_5 G) b5_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
            · rcases e41 G with r4_11|b4_11
              · exact Or.inl (fast9 97858148923425 0 1 5 4 11 7 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_7 G r7_11) (r7_3 G r3_7) (r3_2 G) r2_10 (r10_0 G r0_10))
              · exact Or.inr (fast10 141036683211265 0 2 3 9 8 5 4 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_11 (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
          · rcases e37 G with r4_7|b4_7
            · rcases e14 G with r1_6|b1_6
              · rcases e45 G with r5_9|b5_9
                · exact Or.inl (fast9 10412131418145 0 1 6 7 4 5 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_4 G r4_7) (r4_5 G) r5_9 (r9_8 G) r8_10 (r10_0 G r0_10))
                · rcases e17 G with r1_9|b1_9
                  · rcases e24 G with r2_8|b2_8
                    · exact Or.inl (fast9 9931309999905 0 1 5 4 7 3 2 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_7 (r7_3 G r3_7) (r3_2 G) r2_8 r8_10 (r10_0 G r0_10))
                    · rcases e34 G with r3_10|b3_10
                      · rcases e5 G with r0_7|b0_7
                        · rcases e21 G with r2_5|b2_5
                          · exact Or.inl (fast9 9896735377185 0 1 6 7 4 5 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_4 G r4_7) (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_10 (r10_0 G r0_10))
                          · rcases e27 G with r2_11|b2_11
                            · exact Or.inl (fast9 150634438616865 0 1 5 4 7 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_7 (r7_3 G r3_7) (r3_2 G) r2_11 (r11_10 G) (r10_0 G r0_10))
                            · rcases e22 G with r2_6|b2_6
                              · exact Or.inl (fast9 9897050933025 0 1 5 4 7 6 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_7 (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_10 (r10_0 G r0_10))
                              · rcases e9 G with r0_11|b0_11
                                · exact Or.inl (fast9 164052725071905 0 1 9 8 10 5 4 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_5 G r5_10) (r5_4 G) r4_7 r7_11 (r11_0 G r0_11))
                                · rcases e10 G with r1_2|b1_2
                                  · exact Or.inl (fast9 8350496797200 1 2 3 7 4 5 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_7 (r7_4 G r4_7) (r4_5 G) r5_10 (r10_8 G r8_10) (r8_9 G) (r9_1 G r1_9))
                                  · exact Or.inr (fast10 176291386508065 0 1 2 3 9 8 5 4 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_6 b6_11 (b11_0 G b0_11))
                        · exact Or.inr (fast10 76592747841025 0 7 6 11 10 2 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 (b7_6 G) b6_11 (b11_10 G) (b10_2 G b2_10) b2_4 (b4_5 G) b5_8 (b8_9 G) (b9_0 G b0_9))
                      · exact Or.inr (fast10 93084935729665 0 2 3 10 11 6 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_10 (b10_11 G) (b11_6 G b6_11) (b6_4 G b4_6) (b4_5 G) b5_8 (b8_9 G) (b9_0 G b0_9))
                  · exact Or.inr (fast10 150856554383905 0 1 9 8 5 4 6 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_6 b6_11 (b11_10 G) (b10_2 G b2_10) (b2_0 G b0_2))
              · exact Or.inr (fast10 76592210970145 0 1 6 11 10 2 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_11 (b11_10 G) (b10_2 G b2_10) b2_4 (b4_5 G) b5_8 (b8_9 G) (b9_0 G b0_9))
            · exact Or.inr (fast10 74394831880705 0 2 10 11 6 7 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 b2_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_8 (b8_9 G) (b9_0 G b0_9))
        · exact Or.inr (fast10 74320205711905 0 1 10 11 6 4 5 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_6 G b6_11) (b6_4 G b4_6) (b4_5 G) b5_8 (b8_9 G) (b9_2 G b2_9) (b2_0 G b0_2))
    · exact Or.inr (fast10 169621284401665 0 2 3 9 8 5 4 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_6 b6_11 (b11_10 G) (b10_0 G b0_10))

theorem b910_678 (b0_2 : G.blue 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (r1_5 : G.red 1 5) (b3_9 : G.blue 3 9) (r7_11 : G.red 7 11) (r1_7 : G.red 1 7) (b4_9 : G.blue 4 9) (r5_10 : G.red 5 10) (b0_9 : G.blue 0 9) (_r1_11 : G.red 1 11) (b6_9 : G.blue 6 9) (b2_9 : G.blue 2 9) (b5_8 : G.blue 5 8) (b3_7 : G.blue 3 7) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e16 G with r1_8|b1_8
  · rcases e41 G with r4_11|b4_11
    · rcases e8 G with r0_10|b0_10
      · rcases e10 G with r1_2|b1_2
        · rcases e30 G with r3_6|b3_6
          · rcases e20 G with r2_4|b2_4
            · exact Or.inl (fast9 9896485934625 0 1 7 6 3 2 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_4 (r4_5 G) r5_10 (r10_0 G r0_10))
            · rcases e53 G with r7_9|b7_9
              · exact Or.inl (fast9 10412695241505 0 1 2 3 6 7 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_6 (r6_7 G) r7_9 (r9_8 G) r8_10 (r10_0 G r0_10))
              · rcases e11 G with r1_3|b1_3
                · exact Or.inl (fast9 115450139062305 0 1 3 6 7 11 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_6 (r6_7 G) r7_11 (r11_4 G r4_11) (r4_5 G) r5_10 (r10_0 G r0_10))
                · exact Or.inr (fast10 654000405025 0 1 3 7 6 4 5 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_8 (b8_9 G) (b9_2 G b2_9) (b2_0 G b0_2))
          · rcases e53 G with r7_9|b7_9
            · exact Or.inl (fast9 98373544968225 0 1 5 4 11 7 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_7 G r7_11) r7_9 (r9_8 G) r8_10 (r10_0 G r0_10))
            · rcases e14 G with r1_6|b1_6
              · rcases e57 G with r8_11|b8_11
                · rcases e45 G with r5_9|b5_9
                  · exact Or.inl (fast9 98364473475105 0 1 6 7 11 8 9 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_11 (r11_8 G r8_11) (r8_9 G) (r9_5 G r5_9) r5_10 (r10_0 G r0_10))
                  · rcases e48 G with r6_8|b6_8
                    · exact Or.inl (fast9 97892626071585 0 1 5 4 11 7 6 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_7 G r7_11) (r7_6 G) r6_8 r8_10 (r10_0 G r0_10))
                    · rcases e17 G with r1_9|b1_9
                      · exact Or.inl (fast9 78719006081040 1 6 7 11 4 5 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 (r6_7 G) r7_11 (r11_4 G r4_11) (r4_5 G) r5_10 (r10_8 G r8_10) (r8_9 G) (r9_1 G r1_9))
                      · exact Or.inr (fast10 234198702625 0 1 9 4 5 8 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_4 G b4_9) (b4_5 G) b5_8 (b8_6 G b6_8) (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
                · rcases e34 G with r3_10|b3_10
                  · exact Or.inl (fast9 127545652949520 1 2 3 10 5 4 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_10 (r10_5 G r5_10) (r5_4 G) r4_11 (r11_7 G r7_11) (r7_6 G) (r6_1 G r1_6))
                  · exact Or.inr (fast10 74378505560320 2 3 10 11 8 5 4 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_10 (b10_11 G) (b11_8 G b8_11) (b8_5 G b5_8) (b5_4 G) b4_6 (b6_7 G) b7_9 (b9_2 G b2_9))
              · exact Or.inr (fast10 509009500705 0 1 6 4 5 8 9 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) b5_8 (b8_9 G) (b9_7 G b7_9) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
        · exact Or.inr (fast10 727301178145 0 1 2 3 7 6 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_8 (b8_9 G) (b9_0 G b0_9))
      · rcases e50 G with r6_10|b6_10
        · rcases e59 G with r9_11|b9_11
          · exact Or.inl (fast9 78437245190160 1 5 4 11 9 8 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_11 (r11_9 G r9_11) (r9_8 G) r8_10 (r10_6 G r6_10) (r6_7 G) (r7_1 G r1_7))
          · rcases e3 G with r0_5|b0_5
            · exact Or.inl (fast9 127557938184225 0 1 8 10 6 7 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_10 (r10_6 G r6_10) (r6_7 G) r7_11 (r11_4 G r4_11) (r4_5 G) (r5_0 G r0_5))
            · exact Or.inr (fast10 169875958097665 0 5 4 6 7 3 2 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_9 b9_11 (b11_10 G) (b10_0 G b0_10))
        · rcases e47 G with r5_11|b5_11
          · rcases e2 G with r0_4|b0_4
            · rcases e51 G with r6_11|b6_11
              · rcases e10 G with r1_2|b1_2
                · rcases e35 G with r3_11|b3_11
                  · rcases e57 G with r8_11|b8_11
                    · exact Or.inl (fast9 95683290415905 0 1 2 3 11 8 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_11 (r11_8 G r8_11) r8_10 (r10_5 G r5_10) (r5_4 G) (r4_0 G r0_4))
                    · exact Or.inr (fast10 169360315789825 0 2 3 7 6 4 5 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_8 b8_11 (b11_10 G) (b10_0 G b0_10))
                  · exact Or.inr (fast10 76592261313025 0 2 3 11 10 6 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_11 (b11_10 G) (b10_6 G b6_10) (b6_4 G b4_6) (b4_5 G) b5_8 (b8_9 G) (b9_0 G b0_9))
                · exact Or.inr (fast10 727301178145 0 1 2 3 7 6 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_8 (b8_9 G) (b9_0 G b0_9))
              · exact Or.inr (fast10 169621284401665 0 2 3 9 8 5 4 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_6 b6_11 (b11_10 G) (b10_0 G b0_10))
            · exact Or.inr (fast10 11358195316225 0 4 5 8 9 2 3 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) b5_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_7 (b7_6 G) b6_10 (b10_0 G b0_10))
          · exact Or.inr (fast10 169738274025985 0 2 3 7 6 9 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_7 (b7_6 G) b6_9 (b9_4 G b4_9) (b4_5 G) b5_11 (b11_10 G) (b10_0 G b0_10))
    · rcases e18 G with r1_10|b1_10
      · rcases e50 G with r6_10|b6_10
        · rcases e9 G with r0_11|b0_11
          · rcases e26 G with r2_10|b2_10
            · rcases e12 G with r1_4|b1_4
              · rcases e30 G with r3_6|b3_6
                · exact Or.inl (fast9 162729989006625 0 1 5 10 2 3 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_10 (r10_2 G r2_10) (r2_3 G) r3_6 (r6_7 G) r7_11 (r11_0 G r0_11))
                · rcases e45 G with r5_9|b5_9
                  · exact Or.inl (fast9 165225364979745 0 1 5 9 8 10 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_8 G) r8_10 (r10_6 G r6_10) (r6_7 G) r7_11 (r11_0 G r0_11))
                  · rcases e11 G with r1_3|b1_3
                    · rcases e53 G with r7_9|b7_9
                      · exact Or.inl (fast9 164336186176545 0 1 3 2 10 8 9 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_10 (r10_8 G r8_10) (r8_9 G) (r9_7 G r7_9) r7_11 (r11_0 G r0_11))
                      · rcases e8 G with r0_10|b0_10
                        · rcases e22 G with r2_6|b2_6
                          · exact Or.inl (fast9 163829501855265 0 1 4 5 10 2 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_10 (r10_2 G r2_10) r2_6 (r6_7 G) r7_11 (r11_0 G r0_11))
                          · rcases e54 G with r7_10|b7_10
                            · rcases e28 G with r3_4|b3_4
                              · exact Or.inl (fast9 164929014607905 0 1 3 4 5 10 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_4 (r4_5 G) r5_10 (r10_6 G r6_10) (r6_7 G) r7_11 (r11_0 G r0_11))
                              · rcases e17 G with r1_9|b1_9
                                · rcases e48 G with r6_8|b6_8
                                  · exact Or.inl (fast9 163855267279905 0 1 3 2 10 8 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_10 (r10_8 G r8_10) (r8_6 G r6_8) (r6_7 G) r7_11 (r11_0 G r0_11))
                                  · rcases e42 G with r5_6|b5_6
                                    · exact Or.inl (fast9 163829503767585 0 1 3 2 10 5 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_10 (r10_5 G r5_10) r5_6 (r6_7 G) r7_11 (r11_0 G r0_11))
                                    · rcases e34 G with r3_10|b3_10
                                      · rcases e20 G with r2_4|b2_4
                                        · exact Or.inl (fast9 166028409910305 0 1 3 2 4 5 10 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_4 (r4_5 G) r5_10 (r10_7 G r7_10) r7_11 (r11_0 G r0_11))
                                        · rcases e14 G with r1_6|b1_6
                                          · rcases e38 G with r4_8|b4_8
                                            · exact Or.inl (fast9 164950487334945 0 1 5 4 8 10 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_8 r8_10 (r10_6 G r6_10) (r6_7 G) r7_11 (r11_0 G r0_11))
                                            · rcases e21 G with r2_5|b2_5
                                              · exact Or.inl (fast9 164929014346785 0 1 3 2 5 10 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_5 r5_10 (r10_6 G r6_10) (r6_7 G) r7_11 (r11_0 G r0_11))
                                              · rcases e10 G with r1_2|b1_2
                                                · rcases e58 G with r9_10|b9_10
                                                  · rcases e24 G with r2_8|b2_8
                                                    · exact Or.inl (fast9 165289786344225 0 1 2 8 9 10 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_8 (r8_9 G) r9_10 (r10_6 G r6_10) (r6_7 G) r7_11 (r11_0 G r0_11))
                                                    · rcases e32 G with r3_8|b3_8
                                                      · exact Or.inl (fast9 166462194991905 0 1 2 3 8 9 10 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_8 (r8_9 G) r9_10 (r10_7 G r7_10) r7_11 (r11_0 G r0_11))
                                                      · rcases e57 G with r8_11|b8_11
                                                        · exact Or.inl (fast9 128197878362640 1 2 3 10 6 7 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_10 (r10_6 G r6_10) (r6_7 G) r7_11 (r11_8 G r8_11) (r8_9 G) (r9_1 G r1_9))
                                                        · exact Or.inr (fast10 141464502219265 0 2 3 7 6 5 4 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_11 (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
                                                  · exact Or.inr (fast10 151321452163585 0 2 3 7 6 5 4 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_11 (b11_10 G) (b10_9 G b9_10) (b9_0 G b0_9))
                                                · exact Or.inr (fast10 719816311585 0 1 2 3 4 5 8 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 (b4_5 G) b5_8 (b8_6 G b6_8) (b6_7 G) b7_9 (b9_0 G b0_9))
                                          · exact Or.inr (fast10 509009500705 0 1 6 4 5 8 9 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) b5_8 (b8_9 G) (b9_7 G b7_9) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
                                      · exact Or.inr (fast10 93048729383425 0 2 3 10 11 4 5 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_6 (b6_7 G) b7_9 (b9_0 G b0_9))
                                · exact Or.inr (fast10 225642445345 0 1 9 8 5 4 3 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) (b4_3 G b3_4) b3_7 (b7_6 G) (b6_2 G b2_6) (b2_0 G b0_2))
                            · exact Or.inr (fast10 130430986105345 0 2 3 6 7 10 11 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_6 (b6_7 G) b7_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_9 (b9_0 G b0_9))
                        · exact Or.inr (fast10 169738524701185 0 2 3 6 7 9 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_6 (b6_7 G) b7_9 (b9_5 G b5_9) (b5_4 G) b4_11 (b11_10 G) (b10_0 G b0_10))
                    · exact Or.inr (fast10 654000405025 0 1 3 7 6 4 5 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_8 (b8_9 G) (b9_2 G b2_9) (b2_0 G b0_2))
              · exact Or.inr (fast10 436061051425 0 1 4 5 8 9 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
            · exact Or.inr (fast10 169695038152960 2 3 7 6 9 8 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 (b7_6 G) b6_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_11 (b11_10 G) (b10_2 G b2_10))
          · exact Or.inr (fast10 176365408694785 0 2 3 7 6 9 8 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_7 (b7_6 G) b6_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_11 (b11_0 G b0_11))
        · exact Or.inr (fast10 111777405149440 2 3 7 6 10 11 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 (b7_6 G) b6_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_8 (b8_9 G) (b9_2 G b2_9))
      · exact Or.inr (fast10 74247106304545 0 1 10 11 4 5 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
  · exact Or.inr (fast10 702063937825 0 1 8 5 4 6 7 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_5 G b5_8) (b5_4 G) b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_9 (b9_0 G b0_9))

theorem b910_679 (b0_2 : G.blue 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (r1_5 : G.red 1 5) (b3_9 : G.blue 3 9) (r7_11 : G.red 7 11) (r1_7 : G.red 1 7) (b4_9 : G.blue 4 9) (r5_10 : G.red 5 10) (b0_9 : G.blue 0 9) (b1_11 : G.blue 1 11) (r3_7 : G.red 3 7) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e50 G with r6_10|b6_10
  · rcases e20 G with r2_4|b2_4
    · rcases e25 G with r2_9|b2_9
      · exact Or.inl (fast9 8068501013520 1 5 4 2 9 8 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) (r4_2 G r2_4) r2_9 (r9_8 G) r8_10 (r10_6 G r6_10) (r6_7 G) (r7_1 G r1_7))
      · rcases e1 G with r0_3|b0_3
        · exact Or.inl (fast9 5498437343265 0 1 7 6 10 5 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_10 (r10_5 G r5_10) (r5_4 G) (r4_2 G r2_4) (r2_3 G) (r3_0 G r0_3))
        · rcases e54 G with r7_10|b7_10
          · rcases e6 G with r0_8|b0_8
            · exact Or.inl (fast9 8836630209825 0 1 5 4 2 3 7 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_7 r7_10 (r10_8 G r8_10) (r8_0 G r0_8))
            · rcases e47 G with r5_11|b5_11
              · rcases e32 G with r3_8|b3_8
                · exact Or.inl (fast9 7724903650320 1 5 4 2 3 8 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_8 r8_10 (r10_6 G r6_10) (r6_7 G) (r7_1 G r1_7))
                · rcases e51 G with r6_11|b6_11
                  · rcases e4 G with r0_6|b0_6
                    · exact Or.inl (fast9 8798126499105 0 1 5 4 2 3 7 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_7 r7_10 (r10_6 G r6_10) (r6_0 G r0_6))
                    · rcases e26 G with r2_10|b2_10
                      · rcases e2 G with r0_4|b0_4
                        · exact Or.inl (fast9 4399744776225 0 1 5 10 6 7 3 2 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_10 (r10_6 G r6_10) (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_4 (r4_0 G r0_4))
                        · rcases e34 G with r3_10|b3_10
                          · exact Or.inl (fast9 129744924529680 1 5 4 2 3 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_1 G r1_7))
                          · rcases e44 G with r5_8|b5_8
                            · exact Or.inl (fast9 94588946161920 2 3 7 6 11 10 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) r6_11 (r11_10 G) (r10_8 G r8_10) (r8_5 G r5_8) (r5_4 G) (r4_2 G r2_4))
                            · exact Or.inr (fast10 57698600637985 0 1 11 10 3 2 9 4 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_9 (b9_4 G b4_9) (b4_5 G) b5_8 (b8_0 G b0_8))
                      · exact Or.inr (fast10 57754593617185 0 1 11 10 2 3 8 9 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_8 (b8_9 G) (b9_4 G b4_9) b4_6 (b6_0 G b0_6))
                  · rcases e45 G with r5_9|b5_9
                    · exact Or.inl (fast9 6005245681920 2 3 7 6 10 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) r6_10 (r10_8 G r8_10) (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_2 G r2_4))
                    · exact Or.inr (fast10 53292027976225 0 1 11 6 4 5 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_6 G b6_11) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
              · rcases e30 G with r3_6|b3_6
                · exact Or.inl (fast9 148436588647440 1 5 4 2 3 6 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_6 r6_10 (r10_11 G) (r11_7 G r7_11) (r7_1 G r1_7))
                · exact Or.inr (fast10 53438088312865 0 1 11 5 4 6 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_5 G b5_11) (b5_4 G) b4_6 (b6_3 G b3_6) (b3_2 G) b2_9 (b9_8 G) (b8_0 G b0_8))
          · exact Or.inr (fast10 57725803800865 0 1 11 10 7 6 4 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) b4_9 (b9_2 G b2_9) (b2_3 G) (b3_0 G b0_3))
    · rcases e44 G with r5_8|b5_8
      · rcases e25 G with r2_9|b2_9
        · rcases e1 G with r0_3|b0_3
          · exact Or.inl (fast9 6005236733985 0 1 7 6 10 8 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_10 (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9) (r2_3 G) (r3_0 G r0_3))
          · rcases e54 G with r7_10|b7_10
            · rcases e28 G with r3_4|b3_4
              · exact Or.inl (fast9 9240892884240 1 5 4 3 2 9 8 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_9 (r9_8 G) r8_10 (r10_7 G r7_10) (r7_1 G r1_7))
              · rcases e40 G with r4_10|b4_10
                · exact Or.inl (fast9 4834256455440 1 5 4 10 8 9 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_10 (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_7 (r7_1 G r1_7))
                · rcases e48 G with r6_8|b6_8
                  · rcases e9 G with r0_11|b0_11
                    · exact Or.inl (fast9 158692602312225 0 1 5 8 9 2 3 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_7 r7_11 (r11_0 G r0_11))
                    · rcases e4 G with r0_6|b0_6
                      · exact Or.inl (fast9 363078907425 0 1 5 8 9 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_7 (r7_6 G) (r6_0 G r0_6))
                      · rcases e57 G with r8_11|b8_11
                        · exact Or.inl (fast9 74103488808720 1 5 10 11 8 9 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 r5_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_7 (r7_1 G r1_7))
                        · rcases e5 G with r0_7|b0_7
                          · exact Or.inl (fast9 4834257307425 0 1 5 10 8 9 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_10 (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_7 (r7_0 G r0_7))
                          · exact Or.inr (fast10 53140171286305 0 1 11 8 9 3 2 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_8 G b8_11) (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_4 b4_6 (b6_7 G) (b7_0 G b0_7))
                  · exact Or.inr (fast10 57754526259745 0 1 11 10 4 6 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_4 G b4_10) b4_6 b6_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
            · exact Or.inr (fast10 57863242749985 0 1 11 10 7 6 4 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) (b4_2 G b2_4) (b2_3 G) b3_9 (b9_0 G b0_9))
        · rcases e54 G with r7_10|b7_10
          · rcases e1 G with r0_3|b0_3
            · rcases e24 G with r2_8|b2_8
              · exact Or.inl (fast9 5528501655585 0 1 7 6 10 5 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_10 (r10_5 G r5_10) r5_8 (r8_2 G r2_8) (r2_3 G) (r3_0 G r0_3))
              · rcases e27 G with r2_11|b2_11
                · exact Or.inl (fast9 127545046505505 0 1 5 10 6 7 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_10 (r10_6 G r6_10) (r6_7 G) r7_11 (r11_2 G r2_11) (r2_3 G) (r3_0 G r0_3))
                · rcases e22 G with r2_6|b2_6
                  · exact Or.inl (fast9 5516469245985 0 1 5 8 10 7 6 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 r8_10 (r10_7 G r7_10) (r7_6 G) (r6_2 G r2_6) (r2_3 G) (r3_0 G r0_3))
                  · rcases e40 G with r4_10|b4_10
                    · rcases e52 G with r7_8|b7_8
                      · rcases e21 G with r2_5|b2_5
                        · exact Or.inl (fast9 5498438326305 0 1 7 6 10 4 5 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_10 (r10_4 G r4_10) (r4_5 G) (r5_2 G r2_5) (r2_3 G) (r3_0 G r0_3))
                        · rcases e34 G with r3_10|b3_10
                          · rcases e49 G with r6_9|b6_9
                            · exact Or.inl (fast9 9158853169185 0 1 5 8 9 6 7 10 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) r7_10 (r10_3 G r3_10) (r3_0 G r0_3))
                            · rcases e53 G with r7_9|b7_9
                              · exact Or.inl (fast9 6006515208225 0 1 5 4 10 8 9 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_8 G r8_10) (r8_9 G) (r9_7 G r7_9) (r7_3 G r3_7) (r3_0 G r0_3))
                              · rcases e26 G with r2_10|b2_10
                                · exact Or.inl (fast9 7715207288865 0 1 5 8 7 6 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 (r8_7 G r7_8) (r7_6 G) r6_10 (r10_2 G r2_10) (r2_3 G) (r3_0 G r0_3))
                                · exact Or.inr (fast10 57864356300065 0 1 11 10 2 5 4 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_2 G b2_10) b2_5 (b5_4 G) b4_6 (b6_7 G) b7_9 (b9_0 G b0_9))
                          · rcases e53 G with r7_9|b7_9
                            · exact Or.inl (fast9 6006515208225 0 1 5 4 10 8 9 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_8 G r8_10) (r8_9 G) (r9_7 G r7_9) (r7_3 G r3_7) (r3_0 G r0_3))
                            · exact Or.inr (fast10 57864350029345 0 1 11 10 3 2 4 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_4 b4_6 (b6_7 G) b7_9 (b9_0 G b0_9))
                      · rcases e21 G with r2_5|b2_5
                        · exact Or.inl (fast9 5498438326305 0 1 7 6 10 4 5 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_10 (r10_4 G r4_10) (r4_5 G) (r5_2 G r2_5) (r2_3 G) (r3_0 G r0_3))
                        · exact Or.inr (fast10 53504678167585 0 1 11 2 5 4 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_2 G b2_11) b2_5 (b5_4 G) b4_6 (b6_7 G) b7_8 (b8_9 G) (b9_0 G b0_9))
                    · rcases e23 G with r2_7|b2_7
                      · exact Or.inl (fast9 5516720904225 0 1 5 8 10 6 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 r8_10 (r10_6 G r6_10) (r6_7 G) (r7_2 G r2_7) (r2_3 G) (r3_0 G r0_3))
                      · exact Or.inr (fast10 57863779489825 0 1 11 10 4 6 7 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_4 G b4_10) b4_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_9 (b9_0 G b0_9))
            · rcases e40 G with r4_10|b4_10
              · rcases e24 G with r2_8|b2_8
                · rcases e6 G with r0_8|b0_8
                  · exact Or.inl (fast9 5537826895905 0 1 5 4 10 7 3 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_7 G r7_10) (r7_3 G r3_7) (r3_2 G) r2_8 (r8_0 G r0_8))
                  · rcases e17 G with r1_9|b1_9
                    · exact Or.inl (fast9 5052226037520 1 5 4 10 7 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_10 (r10_7 G r7_10) (r7_3 G r3_7) (r3_2 G) r2_8 (r8_9 G) (r9_1 G r1_9))
                    · rcases e51 G with r6_11|b6_11
                      · exact Or.inl (fast9 94597535965440 2 3 7 6 11 10 4 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) r6_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) r5_8 (r8_2 G r2_8))
                      · rcases e29 G with r3_5|b3_5
                        · rcases e18 G with r1_10|b1_10
                          · rcases e49 G with r6_9|b6_9
                            · exact Or.inl (fast9 10331663381520 1 5 3 2 8 9 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_3 G r3_5) (r3_2 G) r2_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) r7_10 (r10_1 G r1_10))
                            · rcases e53 G with r7_9|b7_9
                              · exact Or.inl (fast9 10331411723280 1 5 3 2 8 9 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_3 G r3_5) (r3_2 G) r2_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) r6_10 (r10_1 G r1_10))
                              · rcases e3 G with r0_5|b0_5
                                · exact Or.inl (fast9 7723166483745 0 1 7 3 2 8 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_8 r8_10 (r10_4 G r4_10) (r4_5 G) (r5_0 G r0_5))
                                · exact Or.inr (fast10 53190295386145 0 1 11 6 7 9 3 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_6 G b6_11) (b6_7 G) b7_9 (b9_3 G b3_9) (b3_2 G) b2_4 (b4_5 G) (b5_0 G b0_5))
                          · exact Or.inr (fast10 74328788338465 0 1 10 11 6 4 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_6 G b6_11) (b6_4 G b4_6) (b4_2 G b2_4) (b2_3 G) b3_9 (b9_8 G) (b8_0 G b0_8))
                        · exact Or.inr (fast10 53438056855585 0 1 11 6 4 5 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_6 G b6_11) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_9 (b9_8 G) (b8_0 G b0_8))
                · rcases e51 G with r6_11|b6_11
                  · rcases e10 G with r1_2|b1_2
                    · exact Or.inl (fast9 113250865263120 1 2 3 7 6 11 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_7 (r7_6 G) r6_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) (r5_1 G r1_5))
                    · rcases e5 G with r0_7|b0_7
                      · rcases e59 G with r9_11|b9_11
                        · exact Or.inl (fast9 146744271962145 0 1 5 4 10 8 9 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_8 G r8_10) (r8_9 G) r9_11 (r11_7 G r7_11) (r7_0 G r0_7))
                        · rcases e49 G with r6_9|b6_9
                          · exact Or.inl (fast9 6006917824545 0 1 5 4 10 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_8 G r8_10) (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_0 G r0_7))
                          · rcases e17 G with r1_9|b1_9
                            · exact Or.inl (fast9 7922475466785 0 1 9 8 5 4 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) r4_10 (r10_6 G r6_10) (r6_7 G) (r7_0 G r0_7))
                            · rcases e29 G with r3_5|b3_5
                              · rcases e22 G with r2_6|b2_6
                                · exact Or.inl (fast9 148436589495585 0 1 5 3 2 6 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_6 r6_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
                                · rcases e58 G with r9_10|b9_10
                                  · exact Or.inl (fast9 130105702613025 0 1 5 8 9 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 (r8_9 G) r9_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_0 G r0_7))
                                  · rcases e23 G with r2_7|b2_7
                                    · rcases e4 G with r0_6|b0_6
                                      · exact Or.inl (fast9 148435834520865 0 1 5 3 2 7 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_7 r7_10 (r10_11 G) (r11_6 G r6_11) (r6_0 G r0_6))
                                      · rcases e32 G with r3_8|b3_8
                                        · exact Or.inl (fast9 129766400213025 0 1 5 3 8 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) r3_8 r8_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_0 G r0_7))
                                        · exact Or.inr (fast10 57544140224545 0 1 11 10 9 8 3 2 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_4 b4_6 (b6_0 G b0_6))
                                    · exact Or.inr (fast10 57520467388705 0 1 11 10 9 4 6 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_9 G b9_10) (b9_4 G b4_9) b4_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) (b3_0 G b0_3))
                              · rcases e53 G with r7_9|b7_9
                                · rcases e4 G with r0_6|b0_6
                                  · exact Or.inl (fast9 6006666166305 0 1 5 4 10 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_8 G r8_10) (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_0 G r0_6))
                                  · exact Or.inr (fast10 53073087657505 0 1 11 9 8 2 3 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_9 G b9_11) (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_5 (b5_4 G) b4_6 (b6_0 G b0_6))
                                · exact Or.inr (fast10 362515309345 0 1 2 8 9 7 6 4 5 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_0 G b0_3))
                      · rcases e26 G with r2_10|b2_10
                        · rcases e58 G with r9_10|b9_10
                          · rcases e47 G with r5_11|b5_11
                            · exact Or.inl (fast9 98437234172160 2 3 7 6 11 5 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) r6_11 (r11_5 G r5_11) r5_8 (r8_9 G) r9_10 (r10_2 G r2_10))
                            · rcases e57 G with r8_11|b8_11
                              · exact Or.inl (fast9 127915268440080 1 5 4 10 9 8 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_10 (r10_9 G r9_10) (r9_8 G) r8_11 (r11_6 G r6_11) (r6_7 G) (r7_1 G r1_7))
                              · exact Or.inr (fast10 105852312224545 0 1 2 9 8 11 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_9 (b9_8 G) b8_11 (b11_5 G b5_11) (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
                          · exact Or.inr (fast10 57521037928225 0 1 11 10 9 3 2 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_9 G b9_10) (b9_3 G b3_9) (b3_2 G) b2_4 b4_6 (b6_7 G) (b7_0 G b0_7))
                        · exact Or.inr (fast10 57658476881185 0 1 11 10 2 3 9 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_9 (b9_4 G b4_9) b4_6 (b6_7 G) (b7_0 G b0_7))
                  · rcases e45 G with r5_9|b5_9
                    · rcases e6 G with r0_8|b0_8
                      · exact Or.inl (fast9 6086848806945 0 1 7 6 10 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_10 (r10_4 G r4_10) (r4_5 G) r5_9 (r9_8 G) (r8_0 G r0_8))
                      · rcases e21 G with r2_5|b2_5
                        · rcases e18 G with r1_10|b1_10
                          · rcases e2 G with r0_4|b0_4
                            · exact Or.inl (fast9 8797824832545 0 1 5 2 3 7 6 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_7 (r7_6 G) r6_10 (r10_4 G r4_10) (r4_0 G r0_4))
                            · rcases e52 G with r7_8|b7_8
                              · rcases e9 G with r0_11|b0_11
                                · exact Or.inl (fast9 167127498642465 0 1 5 2 3 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_7 (r7_6 G) r6_10 (r10_11 G) (r11_0 G r0_11))
                                · rcases e4 G with r0_6|b0_6
                                  · exact Or.inl (fast9 131943160108065 0 1 5 2 3 7 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_7 r7_11 (r11_10 G) (r10_6 G r6_10) (r6_0 G r0_6))
                                  · rcases e34 G with r3_10|b3_10
                                    · rcases e17 G with r1_9|b1_9
                                      · exact Or.inl (fast9 8350861378320 1 5 2 3 7 6 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_2 G r2_5) (r2_3 G) r3_7 (r7_6 G) r6_10 (r10_8 G r8_10) (r8_9 G) (r9_1 G r1_9))
                                      · rcases e58 G with r9_10|b9_10
                                        · rcases e10 G with r1_2|b1_2
                                          · exact Or.inl (fast9 7178057429520 1 2 3 7 6 10 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_7 (r7_6 G) r6_10 (r10_8 G r8_10) (r8_9 G) (r9_5 G r5_9) (r5_1 G r1_5))
                                          · rcases e8 G with r0_10|b0_10
                                            · exact Or.inl (fast9 10477039014945 0 1 5 2 3 7 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_7 r7_8 (r8_9 G) r9_10 (r10_0 G r0_10))
                                            · rcases e43 G with r5_7|b5_7
                                              · rcases e32 G with r3_8|b3_8
                                                · exact Or.inl (fast9 8132925342480 1 5 2 3 8 9 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_2 G r2_5) (r2_3 G) r3_8 (r8_9 G) r9_10 (r10_6 G r6_10) (r6_7 G) (r7_1 G r1_7))
                                                · exact Or.inr (fast10 169758717068065 0 1 2 3 8 9 4 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 (b8_9 G) (b9_4 G b4_9) b4_6 b6_11 (b11_10 G) (b10_0 G b0_10))
                                              · exact Or.inr (fast10 176267764056865 0 1 2 3 9 4 5 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_9 (b9_4 G b4_9) (b4_5 G) b5_7 (b7_6 G) b6_11 (b11_0 G b0_11))
                                        · rcases e43 G with r5_7|b5_7
                                          · rcases e5 G with r0_7|b0_7
                                            · exact Or.inl (fast9 3816353187105 0 1 10 3 2 5 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_3 G r3_10) (r3_2 G) r2_5 r5_9 (r9_8 G) (r8_7 G r7_8) (r7_0 G r0_7))
                                            · exact Or.inr (fast10 57521037928225 0 1 11 10 9 3 2 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_9 G b9_10) (b9_3 G b3_9) (b3_2 G) b2_4 b4_6 (b6_7 G) (b7_0 G b0_7))
                                          · exact Or.inr (fast10 176130325103905 0 1 9 3 2 4 5 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_3 G b3_9) (b3_2 G) b2_4 (b4_5 G) b5_7 (b7_6 G) b6_11 (b11_0 G b0_11))
                                    · exact Or.inr (fast10 57754593613345 0 1 11 10 3 2 8 9 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_8 (b8_9 G) (b9_4 G b4_9) b4_6 (b6_0 G b0_6))
                              · exact Or.inr (fast10 53284774250785 0 1 11 6 7 8 9 3 2 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_6 G b6_11) (b6_7 G) b7_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_4 (b4_0 G b0_4))
                          · exact Or.inr (fast10 74328788338465 0 1 10 11 6 4 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_6 G b6_11) (b6_4 G b4_6) (b4_2 G b2_4) (b2_3 G) b3_9 (b9_8 G) (b8_0 G b0_8))
                        · exact Or.inr (fast10 53438056859425 0 1 11 6 4 5 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_6 G b6_11) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_9 (b9_8 G) (b8_0 G b0_8))
                    · exact Or.inr (fast10 53292027980065 0 1 11 6 4 5 9 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_6 G b6_11) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) (b3_0 G b0_3))
              · rcases e53 G with r7_9|b7_9
                · rcases e48 G with r6_8|b6_8
                  · rcases e9 G with r0_11|b0_11
                    · exact Or.inl (fast9 167488275873825 0 1 5 8 9 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) r6_10 (r10_11 G) (r11_0 G r0_11))
                    · rcases e4 G with r0_6|b0_6
                      · exact Or.inl (fast9 132303937339425 0 1 5 8 9 7 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 (r8_9 G) (r9_7 G r7_9) r7_11 (r11_10 G) (r10_6 G r6_10) (r6_0 G r0_6))
                      · rcases e52 G with r7_8|b7_8
                        · rcases e23 G with r2_7|b2_7
                          · rcases e28 G with r3_4|b3_4
                            · exact Or.inl (fast9 148458065568000 2 3 4 5 8 6 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 (r4_5 G) r5_8 (r8_6 G r6_8) r6_10 (r10_11 G) (r11_7 G r7_11) (r7_2 G r2_7))
                            · rcases e57 G with r8_11|b8_11
                              · rcases e2 G with r0_4|b0_4
                                · exact Or.inl (fast9 113272053891105 0 1 7 6 8 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_8 r8_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) (r4_0 G r0_4))
                                · rcases e10 G with r1_2|b1_2
                                  · exact Or.inl (fast9 131968332214800 1 2 3 7 6 8 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_7 (r7_6 G) r6_8 r8_11 (r11_10 G) (r10_5 G r5_10) (r5_1 G r1_5))
                                  · rcases e11 G with r1_3|b1_3
                                    · exact Or.inl (fast9 131968332210960 1 3 2 7 6 8 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_7 (r7_6 G) r6_8 r8_11 (r11_10 G) (r10_5 G r5_10) (r5_1 G r1_5))
                                    · rcases e49 G with r6_9|b6_9
                                      · rcases e21 G with r2_5|b2_5
                                        · exact Or.inl (fast9 132311644381440 2 3 7 6 9 8 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) r6_9 (r9_8 G) r8_11 (r11_10 G) (r10_5 G r5_10) (r5_2 G r2_5))
                                        · rcases e6 G with r0_8|b0_8
                                          · exact Or.inl (fast9 92949118451745 0 1 5 10 11 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) r6_9 (r9_8 G) (r8_0 G r0_8))
                                          · exact Or.inr (fast10 57836036261665 0 1 11 10 4 5 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_9 (b9_8 G) (b8_0 G b0_8))
                                      · rcases e43 G with r5_7|b5_7
                                        · rcases e24 G with r2_8|b2_8
                                          · rcases e5 G with r0_7|b0_7
                                            · exact Or.inl (fast9 92387165636385 0 1 5 10 11 8 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_10 (r10_11 G) (r11_8 G r8_11) (r8_2 G r2_8) (r2_3 G) r3_7 (r7_0 G r0_7))
                                            · exact Or.inr (fast10 57727196165665 0 1 11 10 4 2 3 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_4 G b4_10) (b4_2 G b2_4) (b2_3 G) b3_9 (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
                                          · exact Or.inr (fast10 186251374769185 0 1 3 2 8 9 6 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_8 (b8_9 G) (b9_6 G b6_9) (b6_4 G b4_6) b4_10 (b10_11 G) (b11_0 G b0_11))
                                        · exact Or.inr (fast10 186094045365025 0 1 2 9 6 7 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_9 (b9_6 G b6_9) (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_10 (b10_11 G) (b11_0 G b0_11))
                              · rcases e21 G with r2_5|b2_5
                                · rcases e5 G with r0_7|b0_7
                                  · rcases e11 G with r1_3|b1_3
                                    · exact Or.inl (fast9 7724906591265 0 1 3 2 5 8 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_5 r5_8 r8_10 (r10_6 G r6_10) (r6_7 G) (r7_0 G r0_7))
                                    · exact Or.inr (fast10 132310930895905 0 1 3 2 9 8 11 10 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_9 (b9_8 G) b8_11 (b11_10 G) (b10_4 G b4_10) b4_6 (b6_0 G b0_6))
                                  · exact Or.inr (fast10 53140171290145 0 1 11 8 9 2 3 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_8 G b8_11) (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_4 b4_6 (b6_7 G) (b7_0 G b0_7))
                                · exact Or.inr (fast10 53137512163105 0 1 11 8 9 3 2 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_8 G b8_11) (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_5 (b5_4 G) b4_6 (b6_0 G b0_6))
                          · exact Or.inr (fast10 57863779489825 0 1 11 10 4 6 7 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_4 G b4_10) b4_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_9 (b9_0 G b0_9))
                        · exact Or.inr (fast10 57692584740385 0 1 11 10 4 2 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_4 G b4_10) (b4_2 G b2_4) b2_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
                  · exact Or.inr (fast10 57754526263585 0 1 11 10 4 6 8 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_4 G b4_10) b4_6 b6_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) (b3_0 G b0_3))
                · exact Or.inr (fast10 57726340540705 0 1 11 10 4 6 7 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_4 G b4_10) b4_6 (b6_7 G) b7_9 (b9_2 G b2_9) (b2_3 G) (b3_0 G b0_3))
          · exact Or.inr (fast10 57863242749985 0 1 11 10 7 6 4 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) (b4_2 G b2_4) (b2_3 G) b3_9 (b9_0 G b0_9))
      · rcases e54 G with r7_10|b7_10
        · rcases e40 G with r4_10|b4_10
          · rcases e51 G with r6_11|b6_11
            · rcases e25 G with r2_9|b2_9
              · exact Or.inl (fast9 4834256455440 1 5 4 10 8 9 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_10 (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_7 (r7_1 G r1_7))
              · rcases e5 G with r0_7|b0_7
                · rcases e34 G with r3_10|b3_10
                  · rcases e22 G with r2_6|b2_6
                    · exact Or.inl (fast9 5500111709985 0 1 5 4 10 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_3 G r3_10) (r3_2 G) r2_6 (r6_7 G) (r7_0 G r0_7))
                    · rcases e27 G with r2_11|b2_11
                      · exact Or.inl (fast9 146237465847585 0 1 5 4 10 3 2 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_3 G r3_10) (r3_2 G) r2_11 (r11_7 G r7_11) (r7_0 G r0_7))
                      · rcases e4 G with r0_6|b0_6
                        · rcases e21 G with r2_5|b2_5
                          · exact Or.inl (fast9 148435834524705 0 1 5 2 3 7 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_7 r7_10 (r10_11 G) (r11_6 G r6_11) (r6_0 G r0_6))
                          · rcases e52 G with r7_8|b7_8
                            · rcases e45 G with r5_9|b5_9
                              · exact Or.inl (fast9 148732187246625 0 1 5 9 8 7 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_8 G) (r8_7 G r7_8) r7_10 (r10_11 G) (r11_6 G r6_11) (r6_0 G r0_6))
                              · rcases e24 G with r2_8|b2_8
                                · exact Or.inl (fast9 5534337230625 0 1 5 4 10 3 2 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_3 G r3_10) (r3_2 G) r2_8 (r8_7 G r7_8) (r7_0 G r0_7))
                                · rcases e59 G with r9_11|b9_11
                                  · exact Or.inl (fast9 146742007037985 0 1 5 4 10 8 9 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_8 G r8_10) (r8_9 G) r9_11 (r11_6 G r6_11) (r6_0 G r0_6))
                                  · rcases e37 G with r4_7|b4_7
                                    · exact Or.inl (fast9 148435566354465 0 1 5 4 7 3 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_7 (r7_3 G r3_7) r3_10 (r10_11 G) (r11_6 G r6_11) (r6_0 G r0_6))
                                    · exact Or.inr (fast10 53504110953505 0 1 11 2 6 7 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_2 G b2_11) b2_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_8 (b8_9 G) (b9_0 G b0_9))
                            · exact Or.inr (fast10 53504678167585 0 1 11 2 5 4 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_2 G b2_11) b2_5 (b5_4 G) b4_6 (b6_7 G) b7_8 (b8_9 G) (b9_0 G b0_9))
                        · exact Or.inr (fast10 53219116536865 0 1 11 2 3 9 8 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_2 G b2_11) (b2_3 G) b3_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_6 (b6_0 G b0_6))
                  · exact Or.inr (fast10 57900462986785 0 1 11 10 3 2 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_4 (b4_5 G) b5_8 (b8_9 G) (b9_0 G b0_9))
                · rcases e27 G with r2_11|b2_11
                  · rcases e34 G with r3_10|b3_10
                    · exact Or.inl (fast9 127545901274640 1 5 4 10 3 2 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_10 (r10_3 G r3_10) (r3_2 G) r2_11 (r11_6 G r6_11) (r6_7 G) (r7_1 G r1_7))
                    · exact Or.inr (fast10 57900462986785 0 1 11 10 3 2 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_4 (b4_5 G) b5_8 (b8_9 G) (b9_0 G b0_9))
                  · exact Or.inr (fast10 53148768535585 0 1 11 2 9 8 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_2 G b2_11) b2_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
            · exact Or.inr (fast10 53356452485665 0 1 11 6 4 5 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_6 G b6_11) (b6_4 G b4_6) (b4_5 G) b5_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
          · exact Or.inr (fast10 57754431887905 0 1 11 10 4 5 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
        · exact Or.inr (fast10 57863242749985 0 1 11 10 7 6 4 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) (b4_2 G b2_4) (b2_3 G) b3_9 (b9_0 G b0_9))
  · rcases e38 G with r4_8|b4_8
    · rcases e21 G with r2_5|b2_5
      · rcases e32 G with r3_8|b3_8
        · rcases e49 G with r6_9|b6_9
          · exact Or.inl (fast9 132230862086400 2 3 8 9 6 7 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) r7_11 (r11_10 G) (r10_5 G r5_10) (r5_2 G r2_5))
          · rcases e54 G with r7_10|b7_10
            · rcases e6 G with r0_8|b0_8
              · exact Or.inl (fast9 131981663818785 0 1 5 2 3 7 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_7 r7_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
              · rcases e20 G with r2_4|b2_4
                · exact Or.inl (fast9 148462257787920 1 5 4 2 3 8 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_8 r8_10 (r10_11 G) (r11_7 G r7_11) (r7_1 G r1_7))
                · exact Or.inr (fast10 57836113921825 0 1 11 10 6 4 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_6 G b6_10) (b6_4 G b4_6) (b4_2 G b2_4) (b2_3 G) b3_9 (b9_8 G) (b8_0 G b0_8))
            · exact Or.inr (fast10 57725803797025 0 1 11 10 7 6 4 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) b4_9 (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
        · exact Or.inr (fast10 57690085038625 0 1 11 10 6 4 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_6 G b6_10) (b6_4 G b4_6) b4_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
      · exact Or.inr (fast10 57861891069985 0 1 11 10 6 4 5 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_6 G b6_10) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_9 (b9_0 G b0_9))
    · exact Or.inr (fast10 57754509548065 0 1 11 10 6 4 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_6 G b6_10) (b6_4 G b4_6) b4_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))

theorem b910_680 (b0_2 : G.blue 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (r1_5 : G.red 1 5) (b3_9 : G.blue 3 9) (r7_11 : G.red 7 11) (r1_7 : G.red 1 7) (b4_9 : G.blue 4 9) (r5_10 : G.red 5 10) (b0_9 : G.blue 0 9) (b1_11 : G.blue 1 11) (b3_7 : G.blue 3 7) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e24 G with r2_8|b2_8
  · rcases e58 G with r9_10|b9_10
    · rcases e50 G with r6_10|b6_10
      · rcases e57 G with r8_11|b8_11
        · rcases e28 G with r3_4|b3_4
          · exact Or.inl (fast9 7724903646480 1 5 4 3 2 8 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_8 r8_10 (r10_6 G r6_10) (r6_7 G) (r7_1 G r1_7))
          · rcases e1 G with r0_3|b0_3
            · exact Or.inl (fast9 5940812224545 0 1 7 6 10 9 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_10 (r10_9 G r9_10) (r9_8 G) (r8_2 G r2_8) (r2_3 G) (r3_0 G r0_3))
            · rcases e47 G with r5_11|b5_11
              · rcases e20 G with r2_4|b2_4
                · exact Or.inl (fast9 8132925522960 1 5 4 2 8 9 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) (r4_2 G r2_4) r2_8 (r8_9 G) r9_10 (r10_6 G r6_10) (r6_7 G) (r7_1 G r1_7))
                · rcases e40 G with r4_10|b4_10
                  · rcases e30 G with r3_6|b3_6
                    · exact Or.inl (fast9 4422073808400 1 5 4 10 8 2 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_10 (r10_8 G r8_10) (r8_2 G r2_8) (r2_3 G) r3_6 (r6_7 G) (r7_1 G r1_7))
                    · rcases e6 G with r0_8|b0_8
                      · exact Or.inl (fast9 146275684319265 0 1 5 4 10 6 7 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_6 G r6_10) (r6_7 G) r7_11 (r11_8 G r8_11) (r8_0 G r0_8))
                      · rcases e54 G with r7_10|b7_10
                        · rcases e51 G with r6_11|b6_11
                          · exact Or.inl (fast9 127915268440080 1 5 4 10 9 8 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_10 (r10_9 G r9_10) (r9_8 G) r8_11 (r11_6 G r6_11) (r6_7 G) (r7_1 G r1_7))
                          · exact Or.inr (fast10 53439392933665 0 1 11 6 7 3 2 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_6 G b6_11) (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_4 b4_9 (b9_8 G) (b8_0 G b0_8))
                        · exact Or.inr (fast10 57837372335905 0 1 11 10 7 3 2 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_7 G b7_10) (b7_3 G b3_7) (b3_2 G) b2_4 b4_9 (b9_8 G) (b8_0 G b0_8))
                  · rcases e49 G with r6_9|b6_9
                    · rcases e6 G with r0_8|b0_8
                      · exact Or.inl (fast9 92949118451745 0 1 5 10 11 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) r6_9 (r9_8 G) (r8_0 G r0_8))
                      · exact Or.inr (fast10 57838009679905 0 1 11 10 4 6 7 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_4 G b4_10) b4_6 (b6_7 G) (b7_3 G b3_7) b3_9 (b9_8 G) (b8_0 G b0_8))
                    · exact Or.inr (fast10 57864098248225 0 1 11 10 4 2 3 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_4 G b4_10) (b4_2 G b2_4) (b2_3 G) b3_7 (b7_6 G) b6_9 (b9_0 G b0_9))
              · rcases e48 G with r6_8|b6_8
                · rcases e6 G with r0_8|b0_8
                  · rcases e26 G with r2_10|b2_10
                    · rcases e20 G with r2_4|b2_4
                      · exact Or.inl (fast9 5537092012065 0 1 7 6 10 5 4 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_10 (r10_5 G r5_10) (r5_4 G) (r4_2 G r2_4) r2_8 (r8_0 G r0_8))
                      · rcases e29 G with r3_5|b3_5
                        · exact Or.inl (fast9 5537091581985 0 1 7 6 10 5 3 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_10 (r10_5 G r5_10) (r5_3 G r3_5) (r3_2 G) r2_8 (r8_0 G r0_8))
                        · rcases e49 G with r6_9|b6_9
                          · exact Or.inl (fast9 92949118451745 0 1 5 10 11 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) r6_9 (r9_8 G) (r8_0 G r0_8))
                          · exact Or.inr (fast10 53466055931425 0 1 11 5 4 2 3 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_5 G b5_11) (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_7 (b7_6 G) b6_9 (b9_0 G b0_9))
                    · exact Or.inr (fast10 57863813293345 0 1 11 10 2 3 7 6 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) b4_9 (b9_0 G b0_9))
                  · exact Or.inr (fast10 53439967363105 0 1 11 5 4 6 7 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_5 G b5_11) (b5_4 G) b4_6 (b6_7 G) (b7_3 G b3_7) b3_9 (b9_8 G) (b8_0 G b0_8))
                · exact Or.inr (fast10 53504425418785 0 1 11 5 4 3 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_5 G b5_11) (b5_4 G) (b4_3 G b3_4) b3_7 (b7_6 G) b6_8 (b8_9 G) (b9_0 G b0_9))
        · exact Or.inr (fast10 53139600742945 0 1 11 8 9 4 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_8 G b8_11) (b8_9 G) (b9_4 G b4_9) b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
      · rcases e29 G with r3_5|b3_5
        · exact Or.inl (fast9 148870279476240 1 5 3 2 8 9 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_3 G r3_5) (r3_2 G) r2_8 (r8_9 G) r9_10 (r10_11 G) (r11_7 G r7_11) (r7_1 G r1_7))
        · exact Or.inr (fast10 57863502917665 0 1 11 10 6 7 3 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_3 G b3_7) b3_5 (b5_4 G) b4_9 (b9_0 G b0_9))
    · exact Or.inr (fast10 57520467384865 0 1 11 10 9 4 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_9 G b9_10) (b9_4 G b4_9) b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
  · rcases e50 G with r6_10|b6_10
    · rcases e41 G with r4_11|b4_11
      · rcases e26 G with r2_10|b2_10
        · rcases e57 G with r8_11|b8_11
          · rcases e58 G with r9_10|b9_10
            · exact Or.inl (fast9 78501669699600 1 5 4 11 8 9 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_11 (r11_8 G r8_11) (r8_9 G) r9_10 (r10_6 G r6_10) (r6_7 G) (r7_1 G r1_7))
            · exact Or.inr (fast10 57520467384865 0 1 11 10 9 4 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_9 G b9_10) (b9_4 G b4_9) b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
          · exact Or.inr (fast10 53139600742945 0 1 11 8 9 4 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_8 G b8_11) (b8_9 G) (b9_4 G b4_9) b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
        · exact Or.inr (fast10 57863813293345 0 1 11 10 2 3 7 6 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) b4_9 (b9_0 G b0_9))
      · exact Or.inr (fast10 53504102397985 0 1 11 4 6 7 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_4 G b4_11) b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_8 (b8_9 G) (b9_0 G b0_9))
    · exact Or.inr (fast10 57902148646945 0 1 11 10 6 7 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_8 (b8_9 G) (b9_0 G b0_9))

theorem b910_681 (b0_2 : G.blue 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (r1_5 : G.red 1 5) (b3_9 : G.blue 3 9) (r7_11 : G.red 7 11) (r1_7 : G.red 1 7) (b4_9 : G.blue 4 9) (b5_10 : G.blue 5 10) (r0_11 : G.red 0 11) (r1_6 : G.red 1 6) (r7_8 : G.red 7 8) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e25 G with r2_9|b2_9
  · rcases e20 G with r2_4|b2_4
    · exact Or.inl (fast9 158774206924065 0 1 5 4 2 9 8 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_2 G r2_4) r2_9 (r9_8 G) (r8_7 G r7_8) r7_11 (r11_0 G r0_11))
    · rcases e29 G with r3_5|b3_5
      · exact Or.inl (fast9 158774206678305 0 1 5 3 2 9 8 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_9 (r9_8 G) (r8_7 G r7_8) r7_11 (r11_0 G r0_11))
      · rcases e30 G with r3_6|b3_6
        · exact Or.inl (fast9 158774253864225 0 1 6 3 2 9 8 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_3 G r3_6) (r3_2 G) r2_9 (r9_8 G) (r8_7 G r7_8) r7_11 (r11_0 G r0_11))
        · rcases e57 G with r8_11|b8_11
          · rcases e28 G with r3_4|b3_4
            · exact Or.inl (fast9 158845073905185 0 1 5 4 3 2 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_9 (r9_8 G) r8_11 (r11_0 G r0_11))
            · rcases e1 G with r0_3|b0_3
              · exact Or.inl (fast9 88468860475425 0 1 6 7 11 8 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_11 (r11_8 G r8_11) (r8_9 G) (r9_2 G r2_9) (r2_3 G) (r3_0 G r0_3))
              · rcases e54 G with r7_10|b7_10
                · rcases e11 G with r1_3|b1_3
                  · exact Or.inl (fast9 167497013670945 0 1 3 2 9 8 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_9 (r9_8 G) (r8_7 G r7_8) r7_10 (r10_11 G) (r11_0 G r0_11))
                  · rcases e53 G with r7_9|b7_9
                    · rcases e21 G with r2_5|b2_5
                      · exact Or.inl (fast9 167497016804385 0 1 5 2 9 8 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) r2_9 (r9_8 G) (r8_7 G r7_8) r7_10 (r10_11 G) (r11_0 G r0_11))
                      · rcases e6 G with r0_8|b0_8
                        · rcases e40 G with r4_10|b4_10
                          · exact Or.inl (fast9 164344242634785 0 1 5 4 10 7 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_7 G r7_10) r7_9 (r9_8 G) r8_11 (r11_0 G r0_11))
                          · rcases e35 G with r3_11|b3_11
                            · exact Or.inl (fast9 158764590204705 0 1 6 7 8 9 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_11 (r11_0 G r0_11))
                            · rcases e23 G with r2_7|b2_7
                              · exact Or.inl (fast9 167569273128225 0 1 6 7 2 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_2 G r2_7) r2_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                              · exact Or.inr (fast10 75868859218465 0 1 3 11 10 5 4 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_6 (b6_7 G) (b7_2 G b2_7) (b2_0 G b0_2))
                        · rcases e27 G with r2_11|b2_11
                          · exact Or.inl (fast9 164335162755105 0 1 6 7 10 8 9 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_10 (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9) r2_11 (r11_0 G r0_11))
                          · exact Or.inr (fast10 95219432829985 0 1 3 2 11 10 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_9 (b9_8 G) (b8_0 G b0_8))
                    · rcases e44 G with r5_8|b5_8
                      · rcases e35 G with r3_11|b3_11
                        · exact Or.inl (fast9 158764590204705 0 1 6 7 8 9 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_11 (r11_0 G r0_11))
                        · rcases e7 G with r0_9|b0_9
                          · exact Or.inl (fast9 167278075183185 0 9 8 5 1 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_9 (r9_8 G) (r8_5 G r5_8) (r5_1 G r1_5) r1_6 (r6_7 G) r7_10 (r10_11 G) (r11_0 G r0_11))
                          · exact Or.inr (fast10 76556053983265 0 1 3 11 10 5 4 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_6 (b6_7 G) b7_9 (b9_0 G b0_9))
                      · exact Or.inr (fast10 443799910945 0 1 3 6 7 9 8 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_6 (b6_7 G) b7_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) (b4_2 G b2_4) (b2_0 G b0_2))
                · rcases e19 G with r1_11|b1_11
                  · rcases e6 G with r0_8|b0_8
                    · rcases e48 G with r6_8|b6_8
                      · rcases e34 G with r3_10|b3_10
                        · exact Or.inl (fast9 167486595036705 0 1 6 8 9 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_10 (r10_11 G) (r11_0 G r0_11))
                        · rcases e40 G with r4_10|b4_10
                          · exact Or.inl (fast9 163855270674465 0 1 5 4 10 8 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_8 G r8_10) (r8_6 G r6_8) (r6_7 G) r7_11 (r11_0 G r0_11))
                          · rcases e31 G with r3_7|b3_7
                            · exact Or.inl (fast9 158846194570785 0 1 6 7 3 2 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_9 (r9_8 G) r8_11 (r11_0 G r0_11))
                            · rcases e16 G with r1_8|b1_8
                              · rcases e35 G with r3_11|b3_11
                                · exact Or.inl (fast9 158764590204705 0 1 6 7 8 9 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_11 (r11_0 G r0_11))
                                · rcases e17 G with r1_9|b1_9
                                  · rcases e11 G with r1_3|b1_3
                                    · exact Or.inl (fast9 158701306524705 0 1 3 2 9 8 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) r7_11 (r11_0 G r0_11))
                                    · rcases e27 G with r2_11|b2_11
                                      · rcases e21 G with r2_5|b2_5
                                        · exact Or.inl (fast9 158701309658145 0 1 5 2 9 8 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) r2_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) r7_11 (r11_0 G r0_11))
                                        · exact Or.inr (fast10 75868040346145 0 1 3 11 10 7 6 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) (b2_0 G b0_2))
                                      · exact Or.inr (fast10 167127751670305 0 1 3 5 4 6 7 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_5 (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_2 G b2_11) (b2_0 G b0_2))
                                  · exact Or.inr (fast10 6805247007265 0 1 9 4 5 10 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_4 G b4_9) (b4_5 G) b5_10 (b10_7 G b7_10) (b7_6 G) (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
                              · exact Or.inr (fast10 7986498345505 0 1 8 9 4 5 10 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_10 (b10_7 G b7_10) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
                      · rcases e18 G with r1_10|b1_10
                        · rcases e27 G with r2_11|b2_11
                          · rcases e31 G with r3_7|b3_7
                            · exact Or.inl (fast9 158846194570785 0 1 6 7 3 2 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_9 (r9_8 G) r8_11 (r11_0 G r0_11))
                            · rcases e8 G with r0_10|b0_10
                              · exact Or.inl (fast9 151068008777505 0 1 6 7 8 9 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_8 (r8_9 G) (r9_2 G r2_9) r2_11 (r11_10 G) (r10_0 G r0_10))
                              · exact Or.inr (fast10 11440052580865 0 2 3 5 4 9 8 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 (b5_4 G) b4_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) b7_10 (b10_0 G b0_10))
                          · exact Or.inr (fast10 186189100622080 2 3 5 4 9 8 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 (b5_4 G) b4_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) b7_10 (b10_11 G) (b11_2 G b2_11))
                        · exact Or.inr (fast10 3878460693025 0 1 10 5 4 6 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_5 G b5_10) (b5_4 G) b4_6 b6_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                    · exact Or.inr (fast10 7259911893505 0 2 3 6 7 10 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_6 (b6_7 G) b7_10 (b10_5 G b5_10) (b5_4 G) b4_9 (b9_8 G) (b8_0 G b0_8))
                  · exact Or.inr (fast10 57176056494625 0 1 11 10 7 6 3 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_3 G b3_6) b3_5 (b5_4 G) (b4_2 G b2_4) (b2_0 G b0_2))
          · rcases e23 G with r2_7|b2_7
            · exact Or.inl (fast9 167569273128225 0 1 6 7 2 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_2 G r2_7) r2_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
            · exact Or.inr (fast10 92868621902080 2 3 5 10 11 8 9 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 b5_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_4 G b4_9) b4_6 (b6_7 G) (b7_2 G b2_7))
  · rcases e5 G with r0_7|b0_7
    · rcases e38 G with r4_8|b4_8
      · exact Or.inl (fast9 167156425031745 0 7 6 1 5 4 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_6 G) (r6_1 G r1_6) r1_5 (r5_4 G) r4_8 r8_10 (r10_11 G) (r11_0 G r0_11))
      · rcases e35 G with r3_11|b3_11
        · rcases e20 G with r2_4|b2_4
          · exact Or.inl (fast9 158330267273025 0 7 6 1 5 4 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_6 G) (r6_1 G r1_6) r1_5 (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_11 (r11_0 G r0_11))
          · rcases e28 G with r3_4|b3_4
            · exact Or.inl (fast9 113286476746785 0 1 5 4 3 11 10 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_3 G r3_4) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_7 G r7_8) (r7_0 G r0_7))
            · rcases e21 G with r2_5|b2_5
              · exact Or.inl (fast9 113286476485665 0 1 5 2 3 11 10 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_7 G r7_8) (r7_0 G r0_7))
              · rcases e53 G with r7_9|b7_9
                · rcases e22 G with r2_6|b2_6
                  · exact Or.inl (fast9 113286523671585 0 1 6 2 3 11 10 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) (r2_3 G) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_7 G r7_8) (r7_0 G r0_7))
                  · rcases e31 G with r3_7|b3_7
                    · rcases e45 G with r5_9|b5_9
                      · exact Or.inl (fast9 130041143918625 0 1 5 9 8 10 11 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_8 G) r8_10 (r10_11 G) (r11_3 G r3_11) r3_7 (r7_0 G r0_7))
                      · rcases e19 G with r1_11|b1_11
                        · rcases e26 G with r2_10|b2_10
                          · exact Or.inl (fast9 164949343110945 0 1 6 7 8 10 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_8 r8_10 (r10_2 G r2_10) (r2_3 G) r3_11 (r11_0 G r0_11))
                          · rcases e24 G with r2_8|b2_8
                            · exact Or.inl (fast9 167156956288545 0 1 6 7 3 2 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_8 r8_10 (r10_11 G) (r11_0 G r0_11))
                            · rcases e4 G with r0_6|b0_6
                              · rcases e40 G with r4_10|b4_10
                                · exact Or.inl (fast9 6006666166305 0 1 5 4 10 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_8 G r8_10) (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_0 G r0_6))
                                · rcases e10 G with r1_2|b1_2
                                  · exact Or.inl (fast9 167569491247905 0 1 2 3 7 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_7 r7_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                                  · rcases e47 G with r5_11|b5_11
                                    · exact Or.inl (fast9 76375410081825 0 1 5 11 10 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_0 G r0_6))
                                    · rcases e17 G with r1_9|b1_9
                                      · exact Or.inl (fast9 111276311212065 0 1 9 8 10 11 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_11 G) (r11_3 G r3_11) r3_7 (r7_6 G) (r6_0 G r0_6))
                                      · rcases e8 G with r0_10|b0_10
                                        · rcases e2 G with r0_4|b0_4
                                          · exact Or.inl (fast9 150634790809665 0 4 5 1 6 7 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) (r5_1 G r1_5) r1_6 (r6_7 G) (r7_3 G r3_7) r3_11 (r11_10 G) (r10_0 G r0_10))
                                          · rcases e30 G with r3_6|b3_6
                                            · exact Or.inl (fast9 167569541578785 0 1 6 3 7 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_3 G r3_6) r3_7 r7_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                                            · rcases e54 G with r7_10|b7_10
                                              · rcases e32 G with r3_8|b3_8
                                                · exact Or.inl (fast9 151003584294945 0 1 6 7 9 8 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_9 (r9_8 G) (r8_3 G r3_8) r3_11 (r11_10 G) (r10_0 G r0_10))
                                                · exact Or.inr (fast10 151066892714785 0 1 2 3 8 9 5 11 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 (b8_9 G) (b9_5 G b5_9) b5_11 (b11_10 G) (b10_4 G b4_10) (b4_0 G b0_4))
                                              · exact Or.inr (fast10 148435774358305 0 1 2 3 6 7 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_6 (b6_7 G) b7_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_0 G b0_4))
                                        · exact Or.inr (fast10 169831605551905 0 1 2 3 4 8 9 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 b4_8 (b8_9 G) (b9_5 G b5_9) b5_11 (b11_10 G) (b10_0 G b0_10))
                              · rcases e37 G with r4_7|b4_7
                                · exact Or.inl (fast9 167569494638625 0 1 5 4 7 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_7 r7_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                                · rcases e10 G with r1_2|b1_2
                                  · exact Or.inl (fast9 167569491247905 0 1 2 3 7 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_7 r7_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                                  · rcases e57 G with r8_11|b8_11
                                    · rcases e59 G with r9_11|b9_11
                                      · rcases e41 G with r4_11|b4_11
                                        · exact Or.inl (fast9 95140239900705 0 1 5 4 11 10 8 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_7 G r7_9) (r7_0 G r0_7))
                                        · rcases e29 G with r3_5|b3_5
                                          · exact Or.inl (fast9 167569494392865 0 1 5 3 7 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) r3_7 r7_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                                          · exact Or.inr (fast10 444971107105 0 1 2 3 5 9 8 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 b5_9 (b9_8 G) (b8_4 G b4_8) b4_7 (b7_6 G) (b6_0 G b0_6))
                                      · exact Or.inr (fast10 113593471812385 0 1 2 3 9 11 10 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_9 b9_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_6 (b6_0 G b0_6))
                                    · exact Or.inr (fast10 94577771414305 0 1 2 8 11 10 5 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_8 b8_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_7 (b7_6 G) (b6_0 G b0_6))
                        · exact Or.inr (fast10 57754430904865 0 1 11 10 5 4 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                    · rcases e57 G with r8_11|b8_11
                      · rcases e40 G with r4_10|b4_10
                        · exact Or.inl (fast9 164336189571105 0 1 5 4 10 8 9 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_8 G r8_10) (r8_9 G) (r9_7 G r7_9) r7_11 (r11_0 G r0_11))
                        · rcases e19 G with r1_11|b1_11
                          · rcases e27 G with r2_11|b2_11
                            · rcases e29 G with r3_5|b3_5
                              · exact Or.inl (fast9 106135355933985 0 1 5 3 2 11 8 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_11 (r11_8 G r8_11) (r8_9 G) (r9_7 G r7_9) (r7_0 G r0_7))
                              · rcases e17 G with r1_9|b1_9
                                · rcases e30 G with r3_6|b3_6
                                  · exact Or.inl (fast9 106135403119905 0 1 6 3 2 11 8 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_3 G r3_6) (r3_2 G) r2_11 (r11_8 G r8_11) (r8_9 G) (r9_7 G r7_9) (r7_0 G r0_7))
                                  · rcases e1 G with r0_3|b0_3
                                    · exact Or.inl (fast9 129764971026465 0 1 6 7 8 10 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_8 r8_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) (r3_0 G r0_3))
                                    · rcases e51 G with r6_11|b6_11
                                      · rcases e2 G with r0_4|b0_4
                                        · exact Or.inl (fast9 167157529968705 0 4 5 1 6 7 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) (r5_1 G r1_5) r1_6 (r6_7 G) r7_8 r8_10 (r10_11 G) (r11_0 G r0_11))
                                        · rcases e16 G with r1_8|b1_8
                                          · rcases e34 G with r3_10|b3_10
                                            · exact Or.inl (fast9 164949343107105 0 1 6 7 8 10 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_8 r8_10 (r10_3 G r3_10) (r3_2 G) r2_11 (r11_0 G r0_11))
                                            · rcases e26 G with r2_10|b2_10
                                              · exact Or.inl (fast9 164949343110945 0 1 6 7 8 10 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_8 r8_10 (r10_2 G r2_10) (r2_3 G) r3_11 (r11_0 G r0_11))
                                              · rcases e41 G with r4_11|b4_11
                                                · exact Or.inl (fast9 95140239900705 0 1 5 4 11 10 8 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_7 G r7_9) (r7_0 G r0_7))
                                                · rcases e10 G with r1_2|b1_2
                                                  · exact Or.inl (fast9 95140236509985 0 1 2 3 11 10 8 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_7 G r7_9) (r7_0 G r0_7))
                                                  · rcases e42 G with r5_6|b5_6
                                                    · exact Or.inl (fast9 167569561485345 0 1 5 6 7 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_6 (r6_7 G) r7_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                                                    · exact Or.inr (fast10 167127218275105 0 1 2 3 7 6 5 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 (b7_6 G) (b6_5 G b5_6) b5_10 (b10_11 G) (b11_4 G b4_11) (b4_0 G b0_4))
                                          · exact Or.inr (fast10 290319738145 0 1 8 9 2 5 4 6 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_2 G b2_9) b2_5 (b5_4 G) b4_6 (b6_7 G) (b7_3 G b3_7) (b3_0 G b0_3))
                                      · exact Or.inr (fast10 95284729749760 2 3 7 6 11 10 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 (b7_6 G) b6_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_8 (b8_9 G) (b9_2 G b2_9))
                                · exact Or.inr (fast10 225643428385 0 1 9 8 4 5 3 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_3 G b3_5) b3_7 (b7_6 G) (b6_2 G b2_6) (b2_0 G b0_2))
                            · exact Or.inr (fast10 186187680006400 2 6 7 3 9 8 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b2_6 (b6_7 G) (b7_3 G b3_7) b3_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_10 (b10_11 G) (b11_2 G b2_11))
                          · exact Or.inr (fast10 57176908790305 0 1 11 10 5 4 3 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_3 G b3_4) b3_7 (b7_6 G) (b6_2 G b2_6) (b2_0 G b0_2))
                      · exact Or.inr (fast10 149160798265600 2 3 7 6 4 5 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_2 G b2_9))
                · rcases e19 G with r1_11|b1_11
                  · rcases e4 G with r0_6|b0_6
                    · rcases e45 G with r5_9|b5_9
                      · exact Or.inl (fast9 130041026445345 0 1 5 9 8 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_8 G) r8_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
                      · rcases e22 G with r2_6|b2_6
                        · exact Or.inl (fast9 113286523671585 0 1 6 2 3 11 10 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) (r2_3 G) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_7 G r7_8) (r7_0 G r0_7))
                        · rcases e18 G with r1_10|b1_10
                          · rcases e24 G with r2_8|b2_8
                            · exact Or.inl (fast9 126463315567905 0 1 10 8 2 3 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_2 G r2_8) (r2_3 G) r3_11 (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
                            · rcases e57 G with r8_11|b8_11
                              · rcases e41 G with r4_11|b4_11
                                · exact Or.inl (fast9 94590366646305 0 1 5 4 11 10 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_10 G) (r10_8 G r8_10) (r8_7 G r7_8) (r7_6 G) (r6_0 G r0_6))
                                · rcases e29 G with r3_5|b3_5
                                  · exact Or.inl (fast9 94590366400545 0 1 5 3 11 10 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_7 G r7_8) (r7_6 G) (r6_0 G r0_6))
                                  · exact Or.inr (fast10 93022670168320 2 3 5 10 11 4 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 b5_10 (b10_11 G) (b11_4 G b4_11) b4_6 (b6_7 G) b7_9 (b9_8 G) (b8_2 G b2_8))
                              · exact Or.inr (fast10 111633083080960 2 3 4 5 10 11 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 (b4_5 G) b5_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_2 G b2_6))
                          · exact Or.inr (fast10 3850274970145 0 1 10 5 4 6 7 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_5 G b5_10) (b5_4 G) b4_6 (b6_7 G) b7_9 (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                    · rcases e18 G with r1_10|b1_10
                      · rcases e59 G with r9_11|b9_11
                        · rcases e27 G with r2_11|b2_11
                          · rcases e34 G with r3_10|b3_10
                            · exact Or.inl (fast9 164949343107105 0 1 6 7 8 10 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_8 r8_10 (r10_3 G r3_10) (r3_2 G) r2_11 (r11_0 G r0_11))
                            · exact Or.inr (fast10 4980456436225 0 2 3 10 5 4 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_10 (b10_5 G b5_10) (b5_4 G) b4_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_0 G b0_6))
                          · exact Or.inr (fast10 57757014557185 0 2 11 10 5 4 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 b2_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_0 G b0_6))
                        · exact Or.inr (fast10 130294717100545 0 2 3 4 5 10 11 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_4 (b4_5 G) b5_10 (b10_11 G) (b11_9 G b9_11) (b9_7 G b7_9) (b7_6 G) (b6_0 G b0_6))
                      · exact Or.inr (fast10 3850878940705 0 1 10 5 4 2 3 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_5 G b5_10) (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_9 (b9_7 G b7_9) (b7_6 G) (b6_0 G b0_6))
                  · exact Or.inr (fast10 57795350497825 0 1 11 10 5 4 6 7 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_6 (b6_7 G) b7_9 (b9_2 G b2_9) (b2_0 G b0_2))
        · rcases e17 G with r1_9|b1_9
          · rcases e43 G with r5_7|b5_7
            · rcases e40 G with r4_10|b4_10
              · exact Or.inl (fast9 167350454648865 0 1 9 8 7 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_7 G r7_8) (r7_5 G r5_7) (r5_4 G) r4_10 (r10_11 G) (r11_0 G r0_11))
              · rcases e4 G with r0_6|b0_6
                · exact Or.inl (fast9 167568992108625 0 6 7 5 1 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_7 G) (r7_5 G r5_7) (r5_1 G r1_5) r1_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                · rcases e23 G with r2_7|b2_7
                  · rcases e11 G with r1_3|b1_3
                    · exact Or.inl (fast9 167568685941585 0 7 2 3 1 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_2 G r2_7) (r2_3 G) (r3_1 G r1_3) r1_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                    · exact Or.inr (fast10 76519144110625 0 1 3 11 10 5 4 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_8 (b8_9 G) (b9_2 G b2_9) (b2_0 G b0_2))
                  · rcases e12 G with r1_4|b1_4
                    · exact Or.inl (fast9 167568689332305 0 7 5 4 1 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_5 G r5_7) (r5_4 G) (r4_1 G r1_4) r1_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                    · exact Or.inr (fast10 111053262518305 0 1 4 5 10 11 3 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_7 (b7_6 G) (b6_0 G b0_6))
            · exact Or.inr (fast10 57902187946240 2 3 11 10 5 7 6 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_10 G) (b10_5 G b5_10) b5_7 (b7_6 G) (b6_4 G b4_6) b4_8 (b8_9 G) (b9_2 G b2_9))
          · exact Or.inr (fast10 148657414707745 0 1 9 8 4 5 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
    · rcases e59 G with r9_11|b9_11
      · rcases e40 G with r4_10|b4_10
        · exact Or.inl (fast9 127979441291280 1 5 4 10 8 9 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_10 (r10_8 G r8_10) (r8_9 G) r9_11 (r11_7 G r7_11) (r7_6 G) (r6_1 G r1_6))
        · rcases e35 G with r3_11|b3_11
          · rcases e20 G with r2_4|b2_4
            · exact Or.inl (fast9 106070930576400 1 5 4 2 3 11 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_11 (r11_9 G r9_11) (r9_8 G) (r8_7 G r7_8) (r7_1 G r1_7))
            · rcases e48 G with r6_8|b6_8
              · rcases e21 G with r2_5|b2_5
                · exact Or.inl (fast9 88405864104720 1 5 2 3 11 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_2 G r2_5) (r2_3 G) r3_11 (r11_9 G r9_11) (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_1 G r1_7))
                · rcases e28 G with r3_4|b3_4
                  · exact Or.inl (fast9 88405864300560 1 5 4 3 11 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) (r4_3 G r3_4) r3_11 (r11_9 G r9_11) (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_1 G r1_7))
                  · rcases e50 G with r6_10|b6_10
                    · rcases e38 G with r4_8|b4_8
                      · exact Or.inl (fast9 167148973719585 0 1 5 4 8 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_8 (r8_7 G r7_8) (r7_6 G) r6_10 (r10_11 G) (r11_0 G r0_11))
                      · rcases e11 G with r1_3|b1_3
                        · rcases e26 G with r2_10|b2_10
                          · exact Or.inl (fast9 164407153800225 0 1 3 2 10 6 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_10 (r10_6 G r6_10) r6_8 (r8_9 G) r9_11 (r11_0 G r0_11))
                          · rcases e17 G with r1_9|b1_9
                            · rcases e22 G with r2_6|b2_6
                              · exact Or.inl (fast9 158911189496865 0 1 3 2 6 7 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_6 (r6_7 G) r7_8 (r8_9 G) r9_11 (r11_0 G r0_11))
                              · rcases e23 G with r2_7|b2_7
                                · exact Or.inl (fast9 158910937838625 0 1 3 2 7 6 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_7 (r7_6 G) r6_8 (r8_9 G) r9_11 (r11_0 G r0_11))
                                · rcases e19 G with r1_11|b1_11
                                  · rcases e37 G with r4_7|b4_7
                                    · exact Or.inl (fast9 158910941233185 0 1 5 4 7 6 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_7 (r7_6 G) r6_8 (r8_9 G) r9_11 (r11_0 G r0_11))
                                    · rcases e8 G with r0_10|b0_10
                                      · exact Or.inl (fast9 80635729293345 0 1 3 11 9 8 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_11 (r11_9 G r9_11) (r9_8 G) (r8_7 G r7_8) (r7_6 G) r6_10 (r10_0 G r0_10))
                                      · exact Or.inr (fast10 11438095094785 0 7 6 2 3 9 8 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_10 (b10_0 G b0_10))
                                  · exact Or.inr (fast10 57658476881185 0 1 11 10 2 3 9 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_9 (b9_4 G b4_9) b4_6 (b6_7 G) (b7_0 G b0_7))
                            · exact Or.inr (fast10 6806071428385 0 1 9 3 2 10 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_3 G b3_9) (b3_2 G) b2_10 (b10_5 G b5_10) (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
                        · rcases e44 G with r5_8|b5_8
                          · rcases e49 G with r6_9|b6_9
                            · rcases e2 G with r0_4|b0_4
                              · exact Or.inl (fast9 88404444905505 0 1 6 7 11 9 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_11 (r11_9 G r9_11) (r9_8 G) (r8_5 G r5_8) (r5_4 G) (r4_0 G r0_4))
                              · rcases e22 G with r2_6|b2_6
                                · exact Or.inl (fast9 158348300289825 0 1 5 8 7 6 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 (r8_7 G r7_8) (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_11 (r11_0 G r0_11))
                                · exact Or.inr (fast10 299195840545 0 1 3 9 8 4 5 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_2 G b2_5) b2_6 (b6_7 G) (b7_0 G b0_7))
                            · exact Or.inr (fast10 582661583905 0 1 3 2 5 4 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_5 (b5_4 G) b4_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
                          · exact Or.inr (fast10 509647270945 0 1 3 2 5 8 9 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_5 b5_8 (b8_9 G) (b9_4 G b4_9) b4_6 (b6_7 G) (b7_0 G b0_7))
                    · rcases e16 G with r1_8|b1_8
                      · rcases e10 G with r1_2|b1_2
                        · rcases e6 G with r0_8|b0_8
                          · rcases e17 G with r1_9|b1_9
                            · rcases e22 G with r2_6|b2_6
                              · exact Or.inl (fast9 123734585271585 0 1 7 6 2 3 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_11 (r11_9 G r9_11) (r9_8 G) (r8_0 G r0_8))
                              · rcases e30 G with r3_6|b3_6
                                · exact Or.inl (fast9 158911189500705 0 1 2 3 6 7 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_6 (r6_7 G) r7_8 (r8_9 G) r9_11 (r11_0 G r0_11))
                                · rcases e38 G with r4_8|b4_8
                                  · exact Or.inl (fast9 70400261763600 1 2 3 11 7 6 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_11 (r11_7 G r7_11) (r7_6 G) r6_8 (r8_4 G r4_8) (r4_5 G) (r5_1 G r1_5))
                                  · exact Or.inr (fast10 9095288861185 0 2 3 9 8 4 5 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_10 (b10_6 G b6_10) (b6_7 G) (b7_0 G b0_7))
                            · exact Or.inr (fast10 9005094556705 0 1 9 2 3 4 5 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_2 G b2_9) (b2_3 G) b3_4 (b4_5 G) b5_10 (b10_6 G b6_10) (b6_7 G) (b7_0 G b0_7))
                          · exact Or.inr (fast10 5060065330945 0 7 6 10 4 5 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 (b7_6 G) b6_10 (b10_4 G b4_10) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_9 (b9_8 G) (b8_0 G b0_8))
                        · exact Or.inr (fast10 9142533505825 0 1 2 3 9 4 5 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_9 (b9_4 G b4_9) (b4_5 G) b5_10 (b10_6 G b6_10) (b6_7 G) (b7_0 G b0_7))
                      · exact Or.inr (fast10 9086691665185 0 1 8 9 2 3 4 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_4 b4_10 (b10_6 G b6_10) (b6_7 G) (b7_0 G b0_7))
              · rcases e34 G with r3_10|b3_10
                · rcases e27 G with r2_11|b2_11
                  · exact Or.inl (fast9 164949343107105 0 1 6 7 8 10 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_8 r8_10 (r10_3 G r3_10) (r3_2 G) r2_11 (r11_0 G r0_11))
                  · exact Or.inr (fast10 57692841705985 0 2 11 10 5 4 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 b2_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_0 G b0_7))
                · exact Or.inr (fast10 4916283585025 0 2 3 10 5 4 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_10 (b10_5 G b5_10) (b5_4 G) b4_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_0 G b0_7))
          · rcases e49 G with r6_9|b6_9
            · rcases e38 G with r4_8|b4_8
              · exact Or.inl (fast9 158902636511265 0 1 5 4 8 7 6 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_8 (r8_7 G r7_8) (r7_6 G) r6_9 r9_11 (r11_0 G r0_11))
              · rcases e10 G with r1_2|b1_2
                · rcases e30 G with r3_6|b3_6
                  · exact Or.inl (fast9 158911189500705 0 1 2 3 6 7 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_6 (r6_7 G) r7_8 (r8_9 G) r9_11 (r11_0 G r0_11))
                  · rcases e43 G with r5_7|b5_7
                    · exact Or.inl (fast9 167569309827105 0 1 5 7 6 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_7 (r7_6 G) r6_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                    · exact Or.inr (fast10 57902187946240 2 3 11 10 5 7 6 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_10 G) (b10_5 G b5_10) b5_7 (b7_6 G) (b6_4 G b4_6) b4_8 (b8_9 G) (b9_2 G b2_9))
                · exact Or.inr (fast10 94560843219745 0 1 2 3 11 10 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
            · exact Or.inr (fast10 76418900242945 0 2 3 11 10 5 4 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_9 (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
      · exact Or.inr (fast10 94835721122305 0 2 3 9 11 10 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_9 b9_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))

theorem b910_682 (b0_2 : G.blue 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (r1_5 : G.red 1 5) (b3_9 : G.blue 3 9) (r7_11 : G.red 7 11) (_r1_7 : G.red 1 7) (b4_9 : G.blue 4 9) (b5_10 : G.blue 5 10) (_r0_11 : G.red 0 11) (r1_6 : G.red 1 6) (b7_8 : G.blue 7 8) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e27 G with r2_11|b2_11
  · rcases e8 G with r0_10|b0_10
    · rcases e32 G with r3_8|b3_8
      · exact Or.inl (fast9 97892018714145 0 1 6 7 11 2 3 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_11 (r11_2 G r2_11) (r2_3 G) r3_8 r8_10 (r10_0 G r0_10))
      · rcases e25 G with r2_9|b2_9
        · exact Or.inl (fast9 98373055022625 0 1 6 7 11 2 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_11 (r11_2 G r2_11) r2_9 (r9_8 G) r8_10 (r10_0 G r0_10))
        · rcases e59 G with r9_11|b9_11
          · rcases e35 G with r3_11|b3_11
            · rcases e28 G with r3_4|b3_4
              · exact Or.inl (fast9 115964120420385 0 1 5 4 3 11 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_3 G r3_4) r3_11 (r11_9 G r9_11) (r9_8 G) r8_10 (r10_0 G r0_10))
              · rcases e18 G with r1_10|b1_10
                · rcases e20 G with r2_4|b2_4
                  · exact Or.inl (fast9 115964120401185 0 1 5 4 2 11 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_2 G r2_4) r2_11 (r11_9 G r9_11) (r9_8 G) r8_10 (r10_0 G r0_10))
                  · rcases e30 G with r3_6|b3_6
                    · exact Or.inl (fast9 115964167341345 0 1 6 3 2 11 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_3 G r3_6) (r3_2 G) r2_11 (r11_9 G r9_11) (r9_8 G) r8_10 (r10_0 G r0_10))
                    · rcases e23 G with r2_7|b2_7
                      · exact Or.inl (fast9 115965241066785 0 1 6 7 2 11 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_2 G r2_7) r2_11 (r11_9 G r9_11) (r9_8 G) r8_10 (r10_0 G r0_10))
                      · rcases e19 G with r1_11|b1_11
                        · rcases e51 G with r6_11|b6_11
                          · rcases e29 G with r3_5|b3_5
                            · exact Or.inl (fast9 115964120155425 0 1 5 3 2 11 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_11 (r11_9 G r9_11) (r9_8 G) r8_10 (r10_0 G r0_10))
                            · rcases e17 G with r1_9|b1_9
                              · rcases e57 G with r8_11|b8_11
                                · rcases e31 G with r3_7|b3_7
                                  · exact Or.inl (fast9 133076390794785 0 1 6 7 3 2 11 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_11 (r11_8 G r8_11) r8_10 (r10_0 G r0_10))
                                  · rcases e22 G with r2_6|b2_6
                                    · exact Or.inl (fast9 115964167345185 0 1 6 2 3 11 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) (r2_3 G) r3_11 (r11_9 G r9_11) (r9_8 G) r8_10 (r10_0 G r0_10))
                                    · rcases e12 G with r1_4|b1_4
                                      · rcases e21 G with r2_5|b2_5
                                        · exact Or.inl (fast9 133075271116065 0 1 4 5 2 3 11 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_11 (r11_8 G r8_11) r8_10 (r10_0 G r0_10))
                                        · rcases e41 G with r4_11|b4_11
                                          · rcases e42 G with r5_6|b5_6
                                            · exact Or.inl (fast9 133076965589025 0 1 4 5 6 7 11 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_6 (r6_7 G) r7_11 (r11_8 G r8_11) r8_10 (r10_0 G r0_10))
                                            · rcases e11 G with r1_3|b1_3
                                              · rcases e43 G with r5_7|b5_7
                                                · exact Or.inl (fast9 133076713930785 0 1 4 5 7 6 11 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_7 (r7_6 G) r6_11 (r11_8 G r8_11) r8_10 (r10_0 G r0_10))
                                                · rcases e45 G with r5_9|b5_9
                                                  · exact Or.inl (fast9 80779751534625 0 1 3 11 4 5 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_11 (r11_4 G r4_11) (r4_5 G) r5_9 (r9_8 G) r8_10 (r10_0 G r0_10))
                                                  · rcases e16 G with r1_8|b1_8
                                                    · rcases e49 G with r6_9|b6_9
                                                      · exact Or.inl (fast9 98372031624225 0 1 3 2 11 6 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_11 (r11_6 G r6_11) r6_9 (r9_8 G) r8_10 (r10_0 G r0_10))
                                                      · rcases e53 G with r7_9|b7_9
                                                        · exact Or.inl (fast9 98373541573665 0 1 3 2 11 7 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_11 (r11_7 G r7_11) r7_9 (r9_8 G) r8_10 (r10_0 G r0_10))
                                                        · rcases e37 G with r4_7|b4_7
                                                          · exact Or.inl (fast9 115965274816545 0 1 4 7 6 11 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_7 (r7_6 G) r6_11 (r11_9 G r9_11) (r9_8 G) r8_10 (r10_0 G r0_10))
                                                          · rcases e10 G with r1_2|b1_2
                                                            · rcases e50 G with r6_10|b6_10
                                                              · exact Or.inl (fast9 78719603454480 1 2 3 11 7 6 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_11 (r11_7 G r7_11) (r7_6 G) r6_10 (r10_8 G r8_10) (r8_9 G) (r9_1 G r1_9))
                                                              · rcases e47 G with r5_11|b5_11
                                                                · rcases e54 G with r7_10|b7_10
                                                                  · exact Or.inl (fast9 78719855112720 1 2 3 11 6 7 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_11 (r11_6 G r6_11) (r6_7 G) r7_10 (r10_8 G r8_10) (r8_9 G) (r9_1 G r1_9))
                                                                  · rcases e6 G with r0_8|b0_8
                                                                    · rcases e2 G with r0_4|b0_4
                                                                      · exact Or.inl (fast9 123733716133185 0 4 5 1 2 3 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) (r5_1 G r1_5) r1_2 (r2_3 G) r3_11 (r11_9 G r9_11) (r9_8 G) (r8_0 G r0_8))
                                                                      · exact Or.inr (fast10 9158860091905 0 2 3 8 9 6 7 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) b7_10 (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
                                                                    · exact Or.inr (fast10 7260765172225 0 2 3 4 5 10 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_4 (b4_5 G) b5_10 (b10_6 G b6_10) (b6_7 G) b7_9 (b9_8 G) (b8_0 G b0_8))
                                                                · exact Or.inr (fast10 95286118785280 2 3 4 5 11 10 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 (b4_5 G) b5_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) b7_8 (b8_9 G) (b9_2 G b2_9))
                                                            · rcases e3 G with r0_5|b0_5
                                                              · rcases e4 G with r0_6|b0_6
                                                                · exact Or.inl (fast9 130041025396785 0 5 1 9 8 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_1 G r1_5) r1_9 (r9_8 G) r8_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
                                                                · exact Or.inr (fast10 654888485665 0 1 2 3 4 5 7 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 (b4_5 G) b5_7 b7_8 (b8_9 G) (b9_6 G b6_9) (b6_0 G b0_6))
                                                              · exact Or.inr (fast10 654825571105 0 1 2 3 4 6 7 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 b4_6 (b6_7 G) b7_8 (b8_9 G) (b9_5 G b5_9) (b5_0 G b0_5))
                                                    · exact Or.inr (fast10 563806116385 0 1 8 7 6 4 5 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                                              · exact Or.inr (fast10 654820260385 0 1 3 4 5 6 7 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_4 (b4_5 G) b5_6 (b6_7 G) b7_8 (b8_9 G) (b9_2 G b2_9) (b2_0 G b0_2))
                                          · exact Or.inr (fast10 93087094677760 2 3 5 10 11 4 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 b5_10 (b10_11 G) (b11_4 G b4_11) b4_6 (b6_7 G) b7_8 (b8_9 G) (b9_2 G b2_9))
                                      · exact Or.inr (fast10 654819154465 0 1 4 5 3 6 7 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) b3_6 (b6_7 G) b7_8 (b8_9 G) (b9_2 G b2_9) (b2_0 G b0_2))
                                · exact Or.inr (fast10 92868621902080 2 3 5 10 11 8 9 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 b5_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_4 G b4_9) b4_6 (b6_7 G) (b7_2 G b2_7))
                              · exact Or.inr (fast10 225895209505 0 1 9 8 3 5 4 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_3 G b3_8) b3_5 (b5_4 G) b4_6 (b6_7 G) (b7_2 G b2_7) (b2_0 G b0_2))
                          · exact Or.inr (fast10 111778793201920 2 3 4 5 10 11 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 (b4_5 G) b5_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) b7_8 (b8_9 G) (b9_2 G b2_9))
                        · exact Or.inr (fast10 57177160448545 0 1 11 10 5 4 3 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_3 G b3_4) b3_6 (b6_7 G) (b7_2 G b2_7) (b2_0 G b0_2))
                · exact Or.inr (fast10 3334878894625 0 1 10 5 4 6 7 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_5 G b5_10) (b5_4 G) b4_6 (b6_7 G) b7_8 (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
            · exact Or.inr (fast10 57902724686080 2 3 11 10 5 4 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_6 (b6_7 G) b7_8 (b8_9 G) (b9_2 G b2_9))
          · exact Or.inr (fast10 167827012460800 2 3 8 7 6 4 5 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_8 (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_11 G) (b11_9 G b9_11) (b9_2 G b2_9))
    · exact Or.inr (fast10 11293207048705 0 2 3 9 8 7 6 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_0 G b0_10))
  · exact Or.inr (fast10 186042255089920 2 3 9 8 7 6 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_11 G) (b11_2 G b2_11))

theorem b910_683 (b0_2 : G.blue 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (r1_5 : G.red 1 5) (b3_9 : G.blue 3 9) (_r7_11 : G.red 7 11) (r1_7 : G.red 1 7) (b4_9 : G.blue 4 9) (b5_10 : G.blue 5 10) (r0_11 : G.red 0 11) (b1_6 : G.blue 1 6) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e32 G with r3_8|b3_8
  · rcases e59 G with r9_11|b9_11
    · rcases e20 G with r2_4|b2_4
      · exact Or.inl (fast9 158909498418465 0 1 5 4 2 3 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_8 (r8_9 G) r9_11 (r11_0 G r0_11))
      · rcases e54 G with r7_10|b7_10
        · rcases e51 G with r6_11|b6_11
          · rcases e28 G with r3_4|b3_4
            · exact Or.inl (fast9 123581646454800 1 5 4 3 8 9 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) (r4_3 G r3_4) r3_8 (r8_9 G) r9_11 (r11_6 G r6_11) (r6_7 G) (r7_1 G r1_7))
            · rcases e21 G with r2_5|b2_5
              · exact Or.inl (fast9 123581646258960 1 5 2 3 8 9 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_2 G r2_5) (r2_3 G) r3_8 (r8_9 G) r9_11 (r11_6 G r6_11) (r6_7 G) (r7_1 G r1_7))
              · rcases e38 G with r4_8|b4_8
                · exact Or.inl (fast9 164950235676705 0 1 5 4 8 10 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_8 r8_10 (r10_7 G r7_10) (r7_6 G) r6_11 (r11_0 G r0_11))
                · rcases e43 G with r5_7|b5_7
                  · rcases e31 G with r3_7|b3_7
                    · rcases e10 G with r1_2|b1_2
                      · exact Or.inl (fast9 165507906945825 0 1 2 3 7 10 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_7 r7_10 (r10_8 G r8_10) (r8_9 G) r9_11 (r11_0 G r0_11))
                      · rcases e8 G with r0_10|b0_10
                        · exact Or.inl (fast9 151140976054305 0 1 5 7 3 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_7 (r7_3 G r3_7) r3_8 (r8_9 G) r9_11 (r11_10 G) (r10_0 G r0_10))
                        · rcases e27 G with r2_11|b2_11
                          · rcases e53 G with r7_9|b7_9
                            · exact Or.inl (fast9 158700118505505 0 1 5 7 9 8 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_7 r7_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) r2_11 (r11_0 G r0_11))
                            · exact Or.inr (fast10 11340451693345 0 1 2 3 9 7 6 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_9 (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_0 G b0_10))
                          · exact Or.inr (fast10 169758632998945 0 1 6 4 8 9 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) b4_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_11 (b11_10 G) (b10_0 G b0_10))
                    · exact Or.inr (fast10 443515689505 0 1 6 7 3 9 8 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) b3_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_2 G b2_5) (b2_0 G b0_2))
                  · exact Or.inr (fast10 580950333985 0 1 6 7 5 4 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
          · exact Or.inr (fast10 76416115251745 0 1 6 11 10 5 4 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_9 (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
        · exact Or.inr (fast10 6048444815905 0 1 6 7 10 5 4 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_10 (b10_5 G b5_10) (b5_4 G) b4_9 (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
    · exact Or.inr (fast10 130292183767585 0 1 6 4 5 10 11 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) b5_10 (b10_11 G) (b11_9 G b9_11) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
  · rcases e50 G with r6_10|b6_10
    · rcases e59 G with r9_11|b9_11
      · rcases e43 G with r5_7|b5_7
        · exact Or.inl (fast9 165507725525025 0 1 5 7 6 10 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_7 (r7_6 G) r6_10 (r10_8 G r8_10) (r8_9 G) r9_11 (r11_0 G r0_11))
        · exact Or.inr (fast10 516525824545 0 1 6 7 5 4 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
      · exact Or.inr (fast10 130292183767585 0 1 6 4 5 10 11 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) b5_10 (b10_11 G) (b11_9 G b9_11) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
    · exact Or.inr (fast10 4913498593825 0 1 6 10 5 4 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_10 (b10_5 G b5_10) (b5_4 G) b4_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))

theorem b910_684 (b0_2 : G.blue 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (r1_5 : G.red 1 5) (b3_9 : G.blue 3 9) (r7_11 : G.red 7 11) (r1_7 : G.red 1 7) (b4_9 : G.blue 4 9) (b5_10 : G.blue 5 10) (b0_11 : G.blue 0 11) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e48 G with r6_8|b6_8
  · rcases e32 G with r3_8|b3_8
    · rcases e53 G with r7_9|b7_9
      · rcases e20 G with r2_4|b2_4
        · exact Or.inl (fast9 148462257787920 1 5 4 2 3 8 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_8 r8_10 (r10_11 G) (r11_7 G r7_11) (r7_1 G r1_7))
        · rcases e14 G with r1_6|b1_6
          · rcases e41 G with r4_11|b4_11
            · exact Or.inl (fast9 76375409229840 1 5 4 11 10 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_1 G r1_6))
            · rcases e40 G with r4_10|b4_10
              · exact Or.inl (fast9 92876136710160 1 5 4 10 11 7 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_10 (r10_11 G) (r11_7 G r7_11) r7_9 (r9_8 G) (r8_6 G r6_8) (r6_1 G r1_6))
              · rcases e23 G with r2_7|b2_7
                · rcases e28 G with r3_4|b3_4
                  · exact Or.inl (fast9 517159994640 1 5 4 3 2 7 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_7 r7_9 (r9_8 G) (r8_6 G r6_8) (r6_1 G r1_6))
                  · rcases e19 G with r1_11|b1_11
                    · rcases e1 G with r0_3|b0_3
                      · exact Or.inl (fast9 111069783693345 0 1 6 8 10 11 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_8 r8_10 (r10_11 G) (r11_7 G r7_11) (r7_2 G r2_7) (r2_3 G) (r3_0 G r0_3))
                      · rcases e21 G with r2_5|b2_5
                        · exact Or.inl (fast9 129766147506960 1 5 2 3 8 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_2 G r2_5) (r2_3 G) r3_8 r8_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_1 G r1_6))
                        · rcases e5 G with r0_7|b0_7
                          · rcases e17 G with r1_9|b1_9
                            · rcases e26 G with r2_10|b2_10
                              · exact Or.inl (fast9 148453715891745 0 1 6 8 3 2 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_8 (r8_3 G r3_8) (r3_2 G) r2_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
                              · rcases e16 G with r1_8|b1_8
                                · rcases e29 G with r3_5|b3_5
                                  · exact Or.inl (fast9 167157277144080 1 5 3 2 7 6 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_3 G r3_5) (r3_2 G) r2_7 (r7_6 G) r6_8 r8_10 (r10_11 G) (r11_1 G r1_11))
                                  · rcases e22 G with r2_6|b2_6
                                    · exact Or.inl (fast9 148462305825825 0 1 6 2 3 8 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) (r2_3 G) r3_8 r8_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
                                    · rcases e52 G with r7_8|b7_8
                                      · rcases e11 G with r1_3|b1_3
                                        · rcases e6 G with r0_8|b0_8
                                          · rcases e27 G with r2_11|b2_11
                                            · exact Or.inl (fast9 94590614909985 0 1 3 2 11 10 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_11 (r11_10 G) (r10_8 G r8_10) (r8_6 G r6_8) (r6_7 G) (r7_0 G r0_7))
                                            · rcases e25 G with r2_9|b2_9
                                              · exact Or.inl (fast9 132325258048545 0 1 3 2 9 7 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_9 (r9_7 G r7_9) r7_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                                              · rcases e50 G with r6_10|b6_10
                                                · exact Or.inl (fast9 113289828774945 0 1 3 2 7 11 10 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_7 r7_11 (r11_10 G) (r10_6 G r6_10) r6_8 (r8_0 G r0_8))
                                                · rcases e12 G with r1_4|b1_4
                                                  · rcases e44 G with r5_8|b5_8
                                                    · exact Or.inl (fast9 94589147489040 1 3 2 7 11 10 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_7 r7_11 (r11_10 G) (r10_8 G r8_10) (r8_5 G r5_8) (r5_4 G) (r4_1 G r1_4))
                                                    · exact Or.inr (fast10 186113958818305 0 2 3 9 8 5 4 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_6 b6_10 (b10_11 G) (b11_0 G b0_11))
                                                  · rcases e49 G with r6_9|b6_9
                                                    · exact Or.inl (fast9 167569306690320 1 3 2 7 6 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_7 (r7_6 G) r6_9 (r9_8 G) r8_10 (r10_11 G) (r11_1 G r1_11))
                                                    · exact Or.inr (fast10 186298640065825 0 1 4 5 2 3 9 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_9 (b9_6 G b6_9) b6_10 (b10_11 G) (b11_0 G b0_11))
                                          · exact Or.inr (fast10 186032322987265 0 8 9 3 2 6 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_6 (b6_4 G b4_6) (b4_5 G) b5_10 (b10_11 G) (b11_0 G b0_11))
                                        · rcases e37 G with r4_7|b4_7
                                          · exact Or.inl (fast9 167156908254480 1 5 4 7 2 3 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_7 (r7_2 G r2_7) (r2_3 G) r3_8 r8_10 (r10_11 G) (r11_1 G r1_11))
                                          · exact Or.inr (fast10 185819168453665 0 1 3 2 6 7 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_10 (b10_11 G) (b11_0 G b0_11))
                                      · exact Or.inr (fast10 186115546427905 0 2 3 9 8 7 6 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) b4_10 (b10_11 G) (b11_0 G b0_11))
                                · exact Or.inr (fast10 186105236772385 0 1 8 9 3 2 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_4 (b4_5 G) b5_10 (b10_11 G) (b11_0 G b0_11))
                            · rcases e50 G with r6_10|b6_10
                              · exact Or.inl (fast9 57202874284065 0 1 11 10 6 8 3 2 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_6 G r6_10) r6_8 (r8_3 G r3_8) (r3_2 G) r2_7 (r7_0 G r0_7))
                              · exact Or.inr (fast10 186023764509985 0 1 9 3 2 5 4 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_3 G b3_9) (b3_2 G) b2_5 (b5_4 G) b4_6 b6_10 (b10_11 G) (b11_0 G b0_11))
                          · rcases e58 G with r9_10|b9_10
                            · exact Or.inl (fast9 167633412445200 1 6 7 2 3 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_8 (r8_9 G) r9_10 (r10_11 G) (r11_1 G r1_11))
                            · exact Or.inr (fast10 186367813645825 0 7 6 4 5 2 3 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_9 b9_10 (b10_11 G) (b11_0 G b0_11))
                    · rcases e6 G with r0_8|b0_8
                      · rcases e49 G with r6_9|b6_9
                        · rcases e44 G with r5_8|b5_8
                          · rcases e1 G with r0_3|b0_3
                            · exact Or.inl (fast9 362760149025 0 1 5 8 9 6 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_2 G r2_7) (r2_3 G) (r3_0 G r0_3))
                            · rcases e8 G with r0_10|b0_10
                              · exact Or.inl (fast9 150652155090465 0 1 5 8 3 2 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 (r8_3 G r3_8) (r3_2 G) r2_7 r7_11 (r11_10 G) (r10_0 G r0_10))
                              · rcases e52 G with r7_8|b7_8
                                · rcases e29 G with r3_5|b3_5
                                  · exact Or.inl (fast9 590141736225 0 1 5 3 2 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_7 (r7_6 G) r6_9 (r9_8 G) (r8_0 G r0_8))
                                  · rcases e5 G with r0_7|b0_7
                                    · rcases e21 G with r2_5|b2_5
                                      · exact Or.inl (fast9 509359445025 0 1 5 2 3 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_0 G r0_7))
                                      · rcases e16 G with r1_8|b1_8
                                        · rcases e38 G with r4_8|b4_8
                                          · rcases e54 G with r7_10|b7_10
                                            · rcases e47 G with r5_11|b5_11
                                              · exact Or.inl (fast9 75906570815265 0 1 5 11 10 7 2 3 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_11 (r11_10 G) (r10_7 G r7_10) (r7_2 G r2_7) (r2_3 G) r3_8 (r8_0 G r0_8))
                                              · rcases e27 G with r2_11|b2_11
                                                · exact Or.inl (fast9 140761382545185 0 1 5 4 8 3 2 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_8 (r8_3 G r3_8) (r3_2 G) r2_11 (r11_7 G r7_11) (r7_0 G r0_7))
                                                · rcases e35 G with r3_11|b3_11
                                                  · exact Or.inl (fast9 131965289521185 0 1 5 4 8 3 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_8 (r8_3 G r3_8) r3_11 (r11_10 G) (r10_7 G r7_10) (r7_0 G r0_7))
                                                  · rcases e26 G with r2_10|b2_10
                                                    · exact Or.inl (fast9 8819987212065 0 1 5 4 8 3 2 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_8 (r8_3 G r3_8) (r3_2 G) r2_10 (r10_7 G r7_10) (r7_0 G r0_7))
                                                    · rcases e57 G with r8_11|b8_11
                                                      · rcases e34 G with r3_10|b3_10
                                                        · exact Or.inl (fast9 148457963937825 0 1 5 4 8 3 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_8 (r8_3 G r3_8) r3_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
                                                        · rcases e50 G with r6_10|b6_10
                                                          · exact Or.inl (fast9 148458064576545 0 1 5 4 8 6 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_8 (r8_6 G r6_8) r6_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
                                                          · rcases e37 G with r4_7|b4_7
                                                            · exact Or.inl (fast9 581047641360 1 5 4 7 2 3 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_7 (r7_2 G r2_7) (r2_3 G) r3_8 (r8_9 G) (r9_6 G r6_9) (r6_1 G r1_6))
                                                            · exact Or.inr (fast10 63773979661345 0 1 11 2 3 5 4 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_2 G b2_11) (b2_3 G) b3_5 (b5_4 G) b4_7 (b7_6 G) b6_10 (b10_0 G b0_10))
                                                      · exact Or.inr (fast10 64132461651745 0 1 11 8 9 3 2 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_8 G b8_11) (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_4 (b4_5 G) b5_10 (b10_0 G b0_10))
                                            · exact Or.inr (fast10 57176056375585 0 1 11 10 7 6 4 5 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) (b2_3 G) (b3_0 G b0_3))
                                          · exact Or.inr (fast10 57754430904865 0 1 11 10 5 4 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                                        · exact Or.inr (fast10 186105236772385 0 1 8 9 3 2 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_4 (b4_5 G) b5_10 (b10_11 G) (b11_0 G b0_11))
                                    · exact Or.inr (fast10 57177445787425 0 1 11 10 5 3 2 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_5 G b5_10) (b5_3 G b3_5) (b3_2 G) b2_4 b4_6 (b6_7 G) (b7_0 G b0_7))
                                · exact Or.inr (fast10 53358073518625 0 1 11 4 6 7 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_4 G b4_11) b4_6 (b6_7 G) b7_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                          · exact Or.inr (fast10 57754431887905 0 1 11 10 4 5 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                        · exact Or.inr (fast10 57724483574305 0 1 11 10 5 4 6 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_6 b6_9 (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                      · exact Or.inr (fast10 57836035278625 0 1 11 10 5 4 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_9 (b9_8 G) (b8_0 G b0_8))
                · rcases e4 G with r0_6|b0_6
                  · rcases e11 G with r1_3|b1_3
                    · rcases e44 G with r5_8|b5_8
                      · rcases e26 G with r2_10|b2_10
                        · exact Or.inl (fast9 6006662771745 0 1 3 2 10 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_10 (r10_8 G r8_10) (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_0 G r0_6))
                        · rcases e27 G with r2_11|b2_11
                          · exact Or.inl (fast9 88478087918625 0 1 3 2 11 7 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_11 (r11_7 G r7_11) r7_9 (r9_8 G) (r8_6 G r6_8) (r6_0 G r0_6))
                          · rcases e16 G with r1_8|b1_8
                            · rcases e21 G with r2_5|b2_5
                              · exact Or.inl (fast9 509109875745 0 1 3 2 5 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_5 r5_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_0 G r0_6))
                              · rcases e7 G with r0_9|b0_9
                                · rcases e28 G with r3_4|b3_4
                                  · exact Or.inl (fast9 646515535905 0 1 3 4 5 8 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_4 (r4_5 G) r5_8 (r8_6 G r6_8) (r6_7 G) r7_9 (r9_0 G r0_9))
                                  · rcases e18 G with r1_10|b1_10
                                    · exact Or.inl (fast9 76519976235105 0 6 7 11 10 1 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_7 G) r7_11 (r11_10 G) (r10_1 G r1_10) r1_3 r3_8 (r8_9 G) (r9_0 G r0_9))
                                    · rcases e51 G with r6_11|b6_11
                                      · exact Or.inl (fast9 111688594501665 0 1 3 8 10 11 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_8 r8_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) r7_9 (r9_0 G r0_9))
                                      · exact Or.inr (fast10 179222698354465 0 1 10 5 4 3 2 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_5 G b5_10) (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_7 (b7_6 G) b6_11 (b11_0 G b0_11))
                                · exact Or.inr (fast10 185956355748865 0 9 3 2 7 6 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_9 (b9_3 G b3_9) (b3_2 G) b2_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_11 G) (b11_0 G b0_11))
                            · exact Or.inr (fast10 186105236772385 0 1 8 9 3 2 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_4 (b4_5 G) b5_10 (b10_11 G) (b11_0 G b0_11))
                      · exact Or.inr (fast10 129968551502080 2 3 9 8 5 10 11 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_9 (b9_8 G) (b8_5 G b5_8) b5_10 (b10_11 G) (b11_4 G b4_11) b4_6 (b6_7 G) (b7_2 G b2_7))
                    · exact Or.inr (fast10 185818916795425 0 1 3 2 7 6 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_11 G) (b11_0 G b0_11))
                  · exact Or.inr (fast10 186230629684225 0 6 7 2 3 9 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_9 (b9_4 G b4_9) (b4_5 G) b5_10 (b10_11 G) (b11_0 G b0_11))
          · rcases e22 G with r2_6|b2_6
            · rcases e16 G with r1_8|b1_8
              · rcases e28 G with r3_4|b3_4
                · exact Or.inl (fast9 590392542480 1 5 4 3 2 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_6 (r6_7 G) r7_9 (r9_8 G) (r8_1 G r1_8))
                · rcases e43 G with r5_7|b5_7
                  · rcases e41 G with r4_11|b4_11
                    · exact Or.inl (fast9 70408844052240 1 5 4 11 7 6 2 3 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_11 (r11_7 G r7_11) (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_8 (r8_1 G r1_8))
                    · rcases e8 G with r0_10|b0_10
                      · exact Or.inl (fast9 9931125192225 0 1 5 7 6 2 3 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_7 (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_8 r8_10 (r10_0 G r0_10))
                      · rcases e52 G with r7_8|b7_8
                        · rcases e1 G with r0_3|b0_3
                          · exact Or.inl (fast9 370561554465 0 1 5 7 9 8 6 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_7 r7_9 (r9_8 G) (r8_6 G r6_8) (r6_2 G r2_6) (r2_3 G) (r3_0 G r0_3))
                          · rcases e59 G with r9_11|b9_11
                            · rcases e40 G with r4_10|b4_10
                              · exact Or.inl (fast9 4422073804560 1 5 4 10 8 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_10 (r10_8 G r8_10) (r8_3 G r3_8) (r3_2 G) r2_6 (r6_7 G) (r7_1 G r1_7))
                              · rcases e7 G with r0_9|b0_9
                                · exact Or.inl (fast9 653995832865 0 1 5 7 6 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_7 (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_8 (r8_9 G) (r9_0 G r0_9))
                                · rcases e54 G with r7_10|b7_10
                                  · rcases e23 G with r2_7|b2_7
                                    · rcases e4 G with r0_6|b0_6
                                      · exact Or.inl (fast9 370595100705 0 1 5 7 9 8 3 2 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_7 r7_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) r2_6 (r6_0 G r0_6))
                                      · rcases e37 G with r4_7|b4_7
                                        · rcases e51 G with r6_11|b6_11
                                          · rcases e29 G with r3_5|b3_5
                                            · exact Or.inl (fast9 123735409439760 1 5 3 2 6 7 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_3 G r3_5) (r3_2 G) r2_6 (r6_7 G) r7_11 (r11_9 G r9_11) (r9_8 G) (r8_1 G r1_8))
                                            · rcases e21 G with r2_5|b2_5
                                              · exact Or.inl (fast9 123581646258960 1 5 2 3 8 9 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_2 G r2_5) (r2_3 G) r3_8 (r8_9 G) r9_11 (r11_6 G r6_11) (r6_7 G) (r7_1 G r1_7))
                                              · rcases e11 G with r1_3|b1_3
                                                · exact Or.inl (fast9 132393776194320 1 3 2 6 7 9 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_6 (r6_7 G) r7_9 r9_11 (r11_10 G) (r10_8 G r8_10) (r8_1 G r1_8))
                                                · rcases e57 G with r8_11|b8_11
                                                  · rcases e6 G with r0_8|b0_8
                                                    · exact Or.inl (fast9 40100988705 0 1 5 4 7 6 2 3 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_7 (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_8 (r8_0 G r0_8))
                                                    · exact Or.inr (fast10 130403802821665 0 1 3 2 5 10 11 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_5 b5_10 (b10_11 G) (b11_4 G b4_11) b4_9 (b9_8 G) (b8_0 G b0_8))
                                                  · exact Or.inr (fast10 149159925855265 0 1 3 2 4 5 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_4 (b4_5 G) b5_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
                                          · exact Or.inr (fast10 76553554204705 0 1 6 11 10 5 4 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_9 (b9_0 G b0_9))
                                        · rcases e26 G with r2_10|b2_10
                                          · exact Or.inl (fast9 130331657110800 1 5 7 6 2 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 r5_7 (r7_6 G) (r6_2 G r2_6) r2_10 (r10_11 G) (r11_9 G r9_11) (r9_8 G) (r8_1 G r1_8))
                                          · exact Or.inr (fast10 8384906893345 0 1 6 7 4 5 10 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_10 (b10_2 G b2_10) (b2_3 G) b3_9 (b9_0 G b0_9))
                                    · exact Or.inr (fast10 185818598040865 0 1 6 7 2 3 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_4 (b4_5 G) b5_10 (b10_11 G) (b11_0 G b0_11))
                                  · exact Or.inr (fast10 6185883768865 0 1 6 7 10 5 4 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_10 (b10_5 G b5_10) (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_9 (b9_0 G b0_9))
                            · exact Or.inr (fast10 130292183767585 0 1 6 4 5 10 11 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) b5_10 (b10_11 G) (b11_9 G b9_11) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                        · exact Or.inr (fast10 176356776835105 0 1 6 7 8 9 3 2 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_4 b4_11 (b11_0 G b0_11))
                  · rcases e59 G with r9_11|b9_11
                    · rcases e6 G with r0_8|b0_8
                      · rcases e40 G with r4_10|b4_10
                        · exact Or.inl (fast9 111091345784865 0 1 5 4 10 11 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) r6_8 (r8_0 G r0_8))
                        · rcases e11 G with r1_3|b1_3
                          · exact Or.inl (fast9 123735407342625 0 1 3 2 6 7 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_6 (r6_7 G) r7_11 (r11_9 G r9_11) (r9_8 G) (r8_0 G r0_8))
                          · exact Or.inr (fast10 185819453535265 0 1 3 2 4 6 7 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_4 b4_6 (b6_7 G) (b7_5 G b5_7) b5_10 (b10_11 G) (b11_0 G b0_11))
                      · exact Or.inr (fast10 662554707745 0 1 6 7 5 4 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_9 (b9_8 G) (b8_0 G b0_8))
                    · exact Or.inr (fast10 130292183767585 0 1 6 4 5 10 11 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) b5_10 (b10_11 G) (b11_9 G b9_11) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
              · exact Or.inr (fast10 186105236772385 0 1 8 9 3 2 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_4 (b4_5 G) b5_10 (b10_11 G) (b11_0 G b0_11))
            · exact Or.inr (fast10 186229841155105 0 1 6 2 3 9 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_2 G b2_6) (b2_3 G) b3_9 (b9_4 G b4_9) (b4_5 G) b5_10 (b10_11 G) (b11_0 G b0_11))
      · exact Or.inr (fast10 186093794701825 0 2 3 9 7 6 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_9 (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_11 G) (b11_0 G b0_11))
    · rcases e27 G with r2_11|b2_11
      · rcases e53 G with r7_9|b7_9
        · rcases e10 G with r1_2|b1_2
          · rcases e14 G with r1_6|b1_6
            · rcases e54 G with r7_10|b7_10
              · rcases e1 G with r0_3|b0_3
                · exact Or.inl (fast9 123507740547105 0 1 6 8 9 7 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_8 (r8_9 G) (r9_7 G r7_9) r7_11 (r11_2 G r2_11) (r2_3 G) (r3_0 G r0_3))
                · rcases e28 G with r3_4|b3_4
                  · exact Or.inl (fast9 113251998450960 1 5 4 3 2 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_1 G r1_6))
                  · rcases e49 G with r6_9|b6_9
                    · rcases e38 G with r4_8|b4_8
                      · exact Or.inl (fast9 53220107354640 1 2 11 7 6 9 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 r2_11 (r11_7 G r7_11) (r7_6 G) r6_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) (r5_1 G r1_5))
                      · rcases e5 G with r0_7|b0_7
                        · exact Or.inl (fast9 76375658595105 0 1 2 11 10 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_0 G r0_7))
                        · rcases e30 G with r3_6|b3_6
                          · exact Or.inl (fast9 148805919978000 1 2 3 6 9 8 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_6 r6_9 (r9_8 G) r8_10 (r10_11 G) (r11_7 G r7_11) (r7_1 G r1_7))
                          · exact Or.inr (fast10 186251852857345 0 7 6 3 8 9 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 (b7_6 G) (b6_3 G b3_6) b3_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_10 (b10_11 G) (b11_0 G b0_11))
                    · exact Or.inr (fast10 186178351870465 0 2 3 8 9 6 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_8 (b8_9 G) (b9_6 G b6_9) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_11 G) (b11_0 G b0_11))
              · exact Or.inr (fast10 186180507677185 0 2 3 8 9 4 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_8 (b8_9 G) (b9_4 G b4_9) b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
            · rcases e31 G with r3_7|b3_7
              · rcases e43 G with r5_7|b5_7
                · rcases e7 G with r0_9|b0_9
                  · exact Or.inl (fast9 113903874884385 0 1 2 3 7 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_7 r7_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                  · rcases e22 G with r2_6|b2_6
                    · rcases e40 G with r4_10|b4_10
                      · exact Or.inl (fast9 7723518800400 1 2 3 7 6 8 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_7 (r7_6 G) r6_8 r8_10 (r10_4 G r4_10) (r4_5 G) (r5_1 G r1_5))
                      · rcases e45 G with r5_9|b5_9
                        · exact Or.inl (fast9 95138903765520 1 2 3 7 11 10 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_7 r7_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_5 G r5_9) (r5_1 G r1_5))
                        · rcases e37 G with r4_7|b4_7
                          · exact Or.inl (fast9 57198069154320 1 2 11 10 8 6 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 r2_11 (r11_10 G) (r10_8 G r8_10) (r8_6 G r6_8) (r6_7 G) (r7_4 G r4_7) (r4_5 G) (r5_1 G r1_5))
                          · exact Or.inr (fast10 516526807585 0 1 6 7 4 5 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                    · exact Or.inr (fast10 186229841155105 0 1 6 2 3 9 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_2 G b2_6) (b2_3 G) b3_9 (b9_4 G b4_9) (b4_5 G) b5_10 (b10_11 G) (b11_0 G b0_11))
                · exact Or.inr (fast10 516525824545 0 1 6 7 5 4 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
              · exact Or.inr (fast10 186230914895905 0 1 6 7 3 9 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) b3_9 (b9_4 G b4_9) (b4_5 G) b5_10 (b10_11 G) (b11_0 G b0_11))
          · exact Or.inr (fast10 186251265655585 0 1 2 3 8 9 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_10 (b10_11 G) (b11_0 G b0_11))
        · exact Or.inr (fast10 186093794701825 0 2 3 9 7 6 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_9 (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_11 G) (b11_0 G b0_11))
      · rcases e7 G with r0_9|b0_9
        · rcases e37 G with r4_7|b4_7
          · exact Or.inl (fast9 113903878275105 0 1 5 4 7 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_7 r7_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
          · rcases e42 G with r5_6|b5_6
            · exact Or.inl (fast9 113903945121825 0 1 5 6 7 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_6 (r6_7 G) r7_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
            · exact Or.inr (fast10 186106964680960 2 3 8 9 4 7 6 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_8 (b8_9 G) (b9_4 G b4_9) b4_7 (b7_6 G) (b6_5 G b5_6) b5_10 (b10_11 G) (b11_2 G b2_11))
        · rcases e14 G with r1_6|b1_6
          · rcases e53 G with r7_9|b7_9
            · rcases e4 G with r0_6|b0_6
              · rcases e11 G with r1_3|b1_3
                · rcases e23 G with r2_7|b2_7
                  · exact Or.inl (fast9 113285550584865 0 1 3 2 7 11 10 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_7 r7_11 (r11_10 G) (r10_8 G r8_10) (r8_6 G r6_8) (r6_0 G r0_6))
                  · exact Or.inr (fast10 185956355748865 0 9 3 2 7 6 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_9 (b9_3 G b3_9) (b3_2 G) b2_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_11 G) (b11_0 G b0_11))
                · exact Or.inr (fast10 167486552422945 0 1 3 8 9 4 5 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_10 (b10_11 G) (b11_2 G b2_11) (b2_0 G b0_2))
              · exact Or.inr (fast10 111776561858305 0 6 4 5 10 11 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_6 (b6_4 G b4_6) (b4_5 G) b5_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_8 (b8_9 G) (b9_0 G b0_9))
            · exact Or.inr (fast10 186093794701825 0 2 3 9 7 6 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_9 (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_11 G) (b11_0 G b0_11))
          · exact Or.inr (fast10 130429622720545 0 1 6 4 5 10 11 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) b5_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_9 (b9_0 G b0_9))
  · exact Or.inr (fast10 186113927361025 0 2 3 9 8 6 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_9 (b9_8 G) (b8_6 G b6_8) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_11 G) (b11_0 G b0_11))
end WildCycles.Offset
