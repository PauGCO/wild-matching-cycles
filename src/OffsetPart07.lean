import OffsetRules
set_option autoImplicit false
set_option maxHeartbeats 80000000
set_option maxRecDepth 8192
namespace WildCycles.Offset
variable (G : Game 12)

theorem b910_145 (r0_2 : G.red 0 2) (r4_6 : G.red 4 6) (b1_5 : G.blue 1 5) (b3_7 : G.blue 3 7) (b8_10 : G.blue 8 10) (r0_9 : G.red 0 9) (b2_4 : G.blue 2 4) (r1_11 : G.red 1 11) (r6_9 : G.red 6 9) (r6_11 : G.red 6 11) (b3_5 : G.blue 3 5) (r6_10 : G.red 6 10) (b5_8 : G.blue 5 8) (b3_8 : G.blue 3 8) (r7_11 : G.red 7 11) (b3_4 : G.blue 3 4) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e53 G with r7_9|b7_9
  · rcases e21 G with r2_5|b2_5
    · rcases e33 G with r3_9|b3_9
      · exact Or.inl (fast9 53395107186465 0 1 11 6 4 5 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_6 G r6_11) (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_9 (r9_0 G r0_9))
      · rcases e9 G with r0_11|b0_11
        · rcases e24 G with r2_8|b2_8
          · exact Or.inl (fast9 53429466892065 0 1 11 6 4 5 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_6 G r6_11) (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5) r2_8 (r8_9 G) (r9_0 G r0_9))
          · rcases e38 G with r4_8|b4_8
            · exact Or.inl (fast9 53146001279265 0 1 11 6 9 8 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_6 G r6_11) r6_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) (r5_2 G r2_5) (r2_0 G r0_2))
            · rcases e11 G with r1_3|b1_3
              · exact Or.inl (fast9 620745864225 0 1 3 2 5 4 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_5 (r5_4 G) r4_6 (r6_7 G) r7_9 (r9_0 G r0_9))
              · rcases e8 G with r0_10|b0_10
                · rcases e34 G with r3_10|b3_10
                  · exact Or.inl (fast9 62672236545825 0 1 11 6 4 5 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_6 G r6_11) (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_10 (r10_0 G r0_10))
                  · rcases e39 G with r4_9|b4_9
                    · exact Or.inl (fast9 53190293129505 0 1 11 6 7 9 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_6 G r6_11) (r6_7 G) r7_9 (r9_4 G r4_9) (r4_5 G) (r5_2 G r2_5) (r2_0 G r0_2))
                    · rcases e59 G with r9_11|b9_11
                      · exact Or.inl (fast9 53052887730465 0 1 11 9 7 6 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_9 G r9_11) (r9_7 G r7_9) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5) (r2_0 G r0_2))
                      · rcases e6 G with r0_8|b0_8
                        · rcases e3 G with r0_5|b0_5
                          · exact Or.inl (fast9 111641033375745 0 5 4 6 10 11 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) r4_6 r6_10 (r10_11 G) (r11_7 G r7_11) r7_9 (r9_8 G) (r8_0 G r0_8))
                          · exact Or.inr (fast10 130313613816865 0 1 3 2 8 10 11 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_8 b8_10 (b10_11 G) (b11_9 G b9_11) (b9_4 G b4_9) (b4_5 G) (b5_0 G b0_5))
                        · exact Or.inr (fast10 151157082449185 0 1 5 4 2 3 9 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_9 b9_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))
                · rcases e59 G with r9_11|b9_11
                  · exact Or.inl (fast9 53052887730465 0 1 11 9 7 6 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_9 G r9_11) (r9_7 G r7_9) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5) (r2_0 G r0_2))
                  · exact Or.inr (fast10 169904617894945 0 1 3 2 4 5 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_4 (b4_5 G) b5_8 (b8_9 G) b9_11 (b11_10 G) (b10_0 G b0_10))
        · exact Or.inr (fast10 186332864603425 0 1 5 4 2 3 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
    · rcases e34 G with r3_10|b3_10
      · rcases e24 G with r2_8|b2_8
        · exact Or.inl (fast9 58927018436385 0 1 11 6 10 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_6 G r6_11) r6_10 (r10_3 G r3_10) (r3_2 G) r2_8 (r8_9 G) (r9_0 G r0_9))
        · rcases e14 G with r1_6|b1_6
          · exact Or.inl (fast9 113525968111905 0 1 6 9 7 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_9 (r9_7 G r7_9) r7_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
          · rcases e41 G with r4_11|b4_11
            · exact Or.inl (fast9 92979717353985 0 2 3 10 11 4 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_10 (r10_11 G) (r11_4 G r4_11) r4_6 (r6_7 G) r7_9 (r9_0 G r0_9))
            · exact Or.inr (fast10 75894658139920 1 5 4 11 10 8 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_2 G b2_8) (b2_3 G) b3_7 (b7_6 G) (b6_1 G b1_6))
      · rcases e48 G with r6_8|b6_8
        · rcases e33 G with r3_9|b3_9
          · exact Or.inl (fast9 53284521937185 0 1 11 7 6 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_7 G r7_11) (r7_6 G) r6_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
          · rcases e54 G with r7_10|b7_10
            · rcases e3 G with r0_5|b0_5
              · exact Or.inl (fast9 53147126464545 0 1 11 7 9 8 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_7 G r7_11) r7_9 (r9_8 G) (r8_6 G r6_8) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
              · rcases e41 G with r4_11|b4_11
                · rcases e14 G with r1_6|b1_6
                  · rcases e24 G with r2_8|b2_8
                    · exact Or.inl (fast9 92876033755425 0 1 6 10 11 7 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_10 (r10_11 G) (r11_7 G r7_11) r7_9 (r9_8 G) (r8_2 G r2_8) (r2_0 G r0_2))
                    · rcases e46 G with r5_10|b5_10
                      · exact Or.inl (fast9 130363050688545 0 1 6 4 5 10 11 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) r5_10 (r10_11 G) (r11_7 G r7_11) r7_9 (r9_0 G r0_9))
                      · rcases e35 G with r3_11|b3_11
                        · exact Or.inl (fast9 123507740543265 0 1 6 8 9 7 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_8 (r8_9 G) (r9_7 G r7_9) r7_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                        · rcases e22 G with r2_6|b2_6
                          · exact Or.inl (fast9 57618462673185 0 1 11 10 7 9 8 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_7 G r7_10) r7_9 (r9_8 G) (r8_6 G r6_8) (r6_2 G r2_6) (r2_0 G r0_2))
                          · rcases e15 G with r1_7|b1_7
                            · exact Or.inl (fast9 93012734902305 0 1 7 10 11 4 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_10 (r10_11 G) (r11_4 G r4_11) r4_6 r6_8 (r8_9 G) (r9_0 G r0_9))
                            · exact Or.inr (fast10 10411883652385 0 1 7 6 2 3 9 8 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_5 G b5_10) (b5_0 G b0_5))
                  · rcases e52 G with r7_8|b7_8
                    · rcases e27 G with r2_11|b2_11
                      · rcases e11 G with r1_3|b1_3
                        · exact Or.inl (fast9 88581670843425 0 1 3 2 11 4 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_11 (r11_4 G r4_11) r4_6 (r6_7 G) r7_9 (r9_0 G r0_9))
                        · rcases e43 G with r5_7|b5_7
                          · exact Or.inl (fast9 53431126720545 0 1 11 4 5 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_4 G r4_11) (r4_5 G) r5_7 (r7_6 G) r6_8 (r8_9 G) (r9_0 G r0_9))
                          · rcases e39 G with r4_9|b4_9
                            · rcases e8 G with r0_10|b0_10
                              · exact Or.inl (fast9 63043795157025 0 1 11 4 9 8 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_4 G r4_11) r4_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) r7_10 (r10_0 G r0_10))
                              · exact Or.inr (fast10 11034903926305 0 1 6 7 3 2 4 5 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_4 (b4_5 G) b5_8 b8_10 (b10_0 G b0_10))
                            · exact Or.inr (fast10 589545559585 0 1 6 7 3 2 4 9 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_4 b4_9 (b9_8 G) (b8_5 G b5_8) (b5_0 G b0_5))
                      · exact Or.inr (fast10 131981184620065 0 1 6 7 3 2 11 10 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_11 (b11_10 G) (b10_8 G b8_10) (b8_5 G b5_8) (b5_0 G b0_5))
                    · exact Or.inr (fast10 434926876705 0 1 6 7 8 9 3 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_4 (b4_5 G) (b5_0 G b0_5))
                · rcases e18 G with r1_10|b1_10
                  · rcases e22 G with r2_6|b2_6
                    · exact Or.inl (fast9 74111137089825 0 1 10 11 7 9 8 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_7 G r7_11) r7_9 (r9_8 G) (r8_6 G r6_8) (r6_2 G r2_6) (r2_0 G r0_2))
                    · exact Or.inr (fast10 76375694475520 2 5 4 11 10 8 9 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b2_5 (b5_4 G) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_3 G b3_9) b3_7 (b7_6 G) (b6_2 G b2_6))
                  · exact Or.inr (fast10 74255700424225 0 1 10 11 4 2 3 9 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_4 G b4_11) (b4_2 G b2_4) (b2_3 G) b3_9 (b9_8 G) (b8_5 G b5_8) (b5_0 G b0_5))
            · rcases e4 G with r0_6|b0_6
              · rcases e6 G with r0_8|b0_8
                · rcases e46 G with r5_10|b5_10
                  · exact Or.inl (fast9 57795350495265 0 1 11 10 5 4 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) r4_6 (r6_7 G) r7_9 (r9_0 G r0_9))
                  · rcases e11 G with r1_3|b1_3
                    · exact Or.inl (fast9 88551320465985 0 2 3 1 11 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) (r3_1 G r1_3) r1_11 (r11_6 G r6_11) (r6_7 G) r7_9 (r9_8 G) (r8_0 G r0_8))
                    · rcases e3 G with r0_5|b0_5
                      · exact Or.inl (fast9 53147126464545 0 1 11 7 9 8 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_7 G r7_11) r7_9 (r9_8 G) (r8_6 G r6_8) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                      · rcases e14 G with r1_6|b1_6
                        · rcases e15 G with r1_7|b1_7
                          · rcases e35 G with r3_11|b3_11
                            · exact Or.inl (fast9 123507740543265 0 1 6 8 9 7 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_8 (r8_9 G) (r9_7 G r7_9) r7_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                            · rcases e25 G with r2_9|b2_9
                              · exact Or.inl (fast9 76447028873505 0 1 7 11 10 6 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_10 G) (r10_6 G r6_10) r6_8 (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
                              · exact Or.inr (fast10 76373119547425 0 1 3 11 10 8 9 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9) b2_4 (b4_5 G) (b5_0 G b0_5))
                          · exact Or.inr (fast10 4832654620705 0 1 7 10 8 9 3 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_10 (b10_8 G b8_10) (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_4 (b4_5 G) (b5_0 G b0_5))
                        · exact Or.inr (fast10 5524463122465 0 1 6 7 10 8 3 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_10 (b10_8 G b8_10) (b8_3 G b3_8) (b3_2 G) b2_4 (b4_5 G) (b5_0 G b0_5))
                · rcases e30 G with r3_6|b3_6
                  · exact Or.inl (fast9 53147116538145 0 1 11 7 9 8 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_7 G r7_11) r7_9 (r9_8 G) (r8_6 G r6_8) (r6_3 G r3_6) (r3_2 G) (r2_0 G r0_2))
                  · exact Or.inr (fast10 9940822680865 0 1 5 4 2 3 6 7 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_6 (b6_7 G) b7_10 (b10_8 G b8_10) (b8_0 G b0_8))
              · exact Or.inr (fast10 9241061512225 0 1 5 2 3 9 8 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_2 G b2_5) (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
        · rcases e9 G with r0_11|b0_11
          · rcases e18 G with r1_10|b1_10
            · rcases e24 G with r2_8|b2_8
              · exact Or.inl (fast9 74184369637665 0 1 10 11 6 7 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) r7_9 (r9_8 G) (r8_2 G r2_8) (r2_0 G r0_2))
              · rcases e41 G with r4_11|b4_11
                · rcases e33 G with r3_9|b3_9
                  · exact Or.inl (fast9 74148416424225 0 1 10 11 4 6 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_4 G r4_11) r4_6 r6_9 (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
                  · rcases e5 G with r0_7|b0_7
                    · rcases e38 G with r4_8|b4_8
                      · exact Or.inl (fast9 162072000725025 0 1 10 6 7 9 8 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_6 G r6_10) (r6_7 G) r7_9 (r9_8 G) (r8_4 G r4_8) r4_11 (r11_0 G r0_11))
                      · rcases e45 G with r5_9|b5_9
                        · exact Or.inl (fast9 162041943293985 0 1 10 6 7 9 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_6 G r6_10) (r6_7 G) r7_9 (r9_5 G r5_9) (r5_4 G) r4_11 (r11_0 G r0_11))
                        · rcases e46 G with r5_10|b5_10
                          · exact Or.inl (fast9 109472395886625 0 1 10 5 4 11 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_5 G r5_10) (r5_4 G) r4_11 (r11_6 G r6_11) (r6_7 G) r7_9 (r9_0 G r0_9))
                          · rcases e35 G with r3_11|b3_11
                            · rcases e16 G with r1_8|b1_8
                              · exact Or.inl (fast9 123433149434145 0 1 8 9 6 4 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_6 G r6_9) (r6_4 G r4_6) r4_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                              · rcases e47 G with r5_11|b5_11
                                · exact Or.inl (fast9 126443910957345 0 1 10 6 4 5 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_6 G r6_10) (r6_4 G r4_6) (r4_5 G) r5_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                                · rcases e4 G with r0_6|b0_6
                                  · rcases e25 G with r2_9|b2_9
                                    · exact Or.inl (fast9 162041935464225 0 1 10 6 7 9 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_6 G r6_10) (r6_7 G) r7_9 (r9_2 G r2_9) (r2_3 G) r3_11 (r11_0 G r0_11))
                                    · exact Or.inr (fast10 76594168357120 2 4 5 11 10 3 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b2_4 (b4_5 G) b5_11 (b11_10 G) (b10_3 G b3_10) b3_7 (b7_6 G) b6_8 (b8_9 G) (b9_2 G b2_9))
                                  · exact Or.inr (fast10 509393274145 0 1 5 4 2 8 9 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) b2_8 (b8_9 G) (b9_3 G b3_9) b3_7 (b7_6 G) (b6_0 G b0_6))
                            · rcases e8 G with r0_10|b0_10
                              · rcases e6 G with r0_8|b0_8
                                · exact Or.inl (fast9 74257669619745 0 1 10 11 4 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_4 G r4_11) r4_6 (r6_7 G) r7_9 (r9_8 G) (r8_0 G r0_8))
                                · rcases e25 G with r2_9|b2_9
                                  · exact Or.inl (fast9 74219014916385 0 1 10 11 4 6 7 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_4 G r4_11) r4_6 (r6_7 G) r7_9 (r9_2 G r2_9) (r2_0 G r0_2))
                                  · exact Or.inr (fast10 93086842773760 2 4 5 10 11 3 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b2_4 (b4_5 G) b5_10 (b10_11 G) (b11_3 G b3_11) b3_7 (b7_6 G) b6_8 (b8_9 G) (b9_2 G b2_9))
                              · exact Or.inr (fast10 11035787683105 0 1 5 4 2 3 7 6 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_7 (b7_6 G) b6_8 b8_10 (b10_0 G b0_10))
                    · exact Or.inr (fast10 518234858785 0 1 5 4 2 3 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_0 G b0_7))
                · rcases e6 G with r0_8|b0_8
                  · rcases e11 G with r1_3|b1_3
                    · exact Or.inl (fast9 6087948382785 0 2 3 1 10 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) (r3_1 G r1_3) r1_10 (r10_6 G r6_10) (r6_7 G) r7_9 (r9_8 G) (r8_0 G r0_8))
                    · rcases e3 G with r0_5|b0_5
                      · exact Or.inl (fast9 74081065500705 0 1 10 11 7 9 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_7 G r7_11) r7_9 (r9_6 G r6_9) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                      · exact Or.inr (fast10 148461008269345 0 1 3 7 6 8 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_7 (b7_6 G) b6_8 b8_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
                  · exact Or.inr (fast10 94603251576865 0 1 5 4 11 10 3 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_10 G) (b10_3 G b3_10) b3_7 (b7_6 G) b6_8 (b8_0 G b0_8))
            · rcases e3 G with r0_5|b0_5
              · rcases e58 G with r9_10|b9_10
                · exact Or.inl (fast9 57519940042785 0 1 11 10 9 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_9 G r9_10) (r9_7 G r7_9) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                · exact Or.inr (fast10 11649681675280 1 5 4 2 3 7 6 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_7 (b7_6 G) b6_8 (b8_9 G) b9_10 (b10_1 G b1_10))
              · exact Or.inr (fast10 3317420357665 0 1 10 8 6 7 3 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_6 G b6_8) (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_4 (b4_5 G) (b5_0 G b0_5))
          · exact Or.inr (fast10 185853556053025 0 1 5 2 3 7 6 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_2 G b2_5) (b2_3 G) b3_7 (b7_6 G) b6_8 b8_10 (b10_11 G) (b11_0 G b0_11))
  · rcases e35 G with r3_11|b3_11
    · rcases e8 G with r0_10|b0_10
      · rcases e21 G with r2_5|b2_5
        · exact Or.inl (fast9 53395174409505 0 1 11 3 2 5 4 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) (r3_2 G) r2_5 (r5_4 G) r4_6 r6_9 (r9_0 G r0_9))
        · rcases e24 G with r2_8|b2_8
          · exact Or.inl (fast9 63179103159585 0 1 11 3 2 8 9 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) (r3_2 G) r2_8 (r8_9 G) (r9_6 G r6_9) r6_10 (r10_0 G r0_10))
          · rcases e38 G with r4_8|b4_8
            · exact Or.inl (fast9 71023022518785 0 2 3 11 7 6 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) r4_8 (r8_9 G) (r9_0 G r0_9))
            · rcases e4 G with r0_6|b0_6
              · rcases e45 G with r5_9|b5_9
                · exact Or.inl (fast9 70988671169025 0 2 3 11 7 6 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_9 (r9_0 G r0_9))
                · rcases e9 G with r0_11|b0_11
                  · rcases e18 G with r1_10|b1_10
                    · rcases e52 G with r7_8|b7_8
                      · exact Or.inl (fast9 76521117069825 0 2 3 11 10 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) r7_8 (r8_9 G) (r9_0 G r0_9))
                      · rcases e16 G with r1_8|b1_8
                        · exact Or.inl (fast9 123434759653665 0 1 8 9 6 7 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) r7_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                        · rcases e46 G with r5_10|b5_10
                          · exact Or.inl (fast9 126443942414625 0 1 10 5 4 6 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_5 G r5_10) (r5_4 G) r4_6 r6_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                          · rcases e3 G with r0_5|b0_5
                            · rcases e22 G with r2_6|b2_6
                              · exact Or.inl (fast9 73667406485025 0 1 10 11 3 2 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_6 (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                              · rcases e57 G with r8_11|b8_11
                                · exact Or.inl (fast9 126813271525665 0 1 10 6 9 8 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_6 G r6_10) r6_9 (r9_8 G) r8_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                                · exact Or.inr (fast10 111633083080960 2 3 4 5 10 11 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 (b4_5 G) b5_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_2 G b2_6))
                            · rcases e14 G with r1_6|b1_6
                              · rcases e48 G with r6_8|b6_8
                                · exact Or.inl (fast9 76519254798945 0 2 3 11 10 1 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_10 G) (r10_1 G r1_10) r1_6 r6_8 (r8_9 G) (r9_0 G r0_9))
                                · rcases e25 G with r2_9|b2_9
                                  · exact Or.inl (fast9 109471535757345 0 1 10 6 7 11 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_6 G r6_10) (r6_7 G) r7_11 (r11_3 G r3_11) (r3_2 G) r2_9 (r9_0 G r0_9))
                                  · exact Or.inr (fast10 426622158625 0 1 8 6 7 9 2 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_6 G b6_8) (b6_7 G) b7_9 (b9_2 G b2_9) (b2_3 G) b3_4 (b4_5 G) (b5_0 G b0_5))
                              · exact Or.inr (fast10 653970069025 0 1 6 7 3 2 4 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_4 b4_8 (b8_9 G) (b9_5 G b5_9) (b5_0 G b0_5))
                    · rcases e3 G with r0_5|b0_5
                      · rcases e57 G with r8_11|b8_11
                        · exact Or.inl (fast9 70802663289345 0 2 3 11 8 9 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_8 G r8_11) (r8_9 G) (r9_6 G r6_9) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                        · exact Or.inr (fast10 169841799681040 1 5 4 2 3 7 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_7 b7_9 (b9_8 G) b8_11 (b11_10 G) (b10_1 G b1_10))
                      · exact Or.inr (fast10 3660933855265 0 1 10 8 9 7 3 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_9 G) (b9_7 G b7_9) (b7_3 G b3_7) (b3_2 G) b2_4 (b4_5 G) (b5_0 G b0_5))
                  · exact Or.inr (fast10 186334474949665 0 1 5 2 3 7 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_2 G b2_5) (b2_3 G) b3_7 b7_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
              · exact Or.inr (fast10 582407836705 0 1 5 2 3 4 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_2 G b2_5) (b2_3 G) b3_4 b4_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_0 G b0_6))
      · exact Or.inr (fast10 11585409279265 0 1 5 4 2 3 7 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_7 b7_9 (b9_8 G) b8_10 (b10_0 G b0_10))
    · rcases e15 G with r1_7|b1_7
      · rcases e8 G with r0_10|b0_10
        · rcases e21 G with r2_5|b2_5
          · exact Or.inl (fast9 75867217135905 0 1 7 11 10 6 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_10 G) (r10_6 G r6_10) (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5) (r2_0 G r0_2))
          · rcases e22 G with r2_6|b2_6
            · rcases e33 G with r3_9|b3_9
              · exact Or.inl (fast9 76485683611425 0 1 7 11 10 6 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_10 G) (r10_6 G r6_10) (r6_2 G r2_6) (r2_3 G) r3_9 (r9_0 G r0_9))
              · rcases e24 G with r2_8|b2_8
                · exact Or.inl (fast9 76520043317025 0 1 7 11 10 6 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_10 G) (r10_6 G r6_10) (r6_2 G r2_6) r2_8 (r8_9 G) (r9_0 G r0_9))
                · rcases e4 G with r0_6|b0_6
                  · rcases e42 G with r5_6|b5_6
                    · rcases e38 G with r4_8|b4_8
                      · exact Or.inl (fast9 71022475149345 0 1 7 11 6 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_6 G r6_11) (r6_5 G r5_6) (r5_4 G) r4_8 (r8_9 G) (r9_0 G r0_9))
                      · rcases e34 G with r3_10|b3_10
                        · exact Or.inl (fast9 76485717157665 0 1 7 11 10 3 2 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) r2_6 r6_9 (r9_0 G r0_9))
                        · rcases e9 G with r0_11|b0_11
                          · rcases e2 G with r0_4|b0_4
                            · rcases e52 G with r7_8|b7_8
                              · exact Or.inl (fast9 53211549990945 0 1 11 7 8 9 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_7 G r7_11) r7_8 (r8_9 G) (r9_6 G r6_9) (r6_5 G r5_6) (r5_4 G) (r4_0 G r0_4))
                              · rcases e18 G with r1_10|b1_10
                                · rcases e57 G with r8_11|b8_11
                                  · exact Or.inl (fast9 70803467599905 0 1 7 11 8 9 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_8 G r8_11) (r8_9 G) (r9_6 G r6_9) (r6_5 G r5_6) (r5_4 G) (r4_0 G r0_4))
                                  · rcases e16 G with r1_8|b1_8
                                    · exact Or.inl (fast9 95211959091825 0 2 6 7 11 10 1 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_6 (r6_7 G) r7_11 (r11_10 G) (r10_1 G r1_10) r1_8 (r8_9 G) (r9_0 G r0_9))
                                    · rcases e11 G with r1_3|b1_3
                                      · exact Or.inl (fast9 111050800837185 0 2 3 1 10 11 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) (r3_1 G r1_3) r1_10 (r10_11 G) (r11_6 G r6_11) (r6_5 G r5_6) (r5_4 G) (r4_0 G r0_4))
                                      · rcases e40 G with r4_10|b4_10
                                        · exact Or.inl (fast9 75867249576225 0 1 7 11 10 4 5 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) r5_6 (r6_2 G r2_6) (r2_0 G r0_2))
                                        · rcases e14 G with r1_6|b1_6
                                          · rcases e5 G with r0_7|b0_7
                                            · rcases e30 G with r3_6|b3_6
                                              · rcases e6 G with r0_8|b0_8
                                                · rcases e45 G with r5_9|b5_9
                                                  · exact Or.inl (fast9 70958051622945 0 1 7 11 6 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_6 G r6_11) (r6_4 G r4_6) (r4_5 G) r5_9 (r9_8 G) (r8_0 G r0_8))
                                                  · rcases e39 G with r4_9|b4_9
                                                    · exact Or.inl (fast9 70958050639905 0 1 7 11 6 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_6 G r6_11) (r6_5 G r5_6) (r5_4 G) r4_9 (r9_8 G) (r8_0 G r0_8))
                                                    · rcases e48 G with r6_8|b6_8
                                                      · rcases e46 G with r5_10|b5_10
                                                        · exact Or.inl (fast9 75867248593185 0 1 7 11 10 5 4 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) r4_6 (r6_2 G r2_6) (r2_0 G r0_2))
                                                        · rcases e1 G with r0_3|b0_3
                                                          · rcases e25 G with r2_9|b2_9
                                                            · exact Or.inl (fast9 70958043916065 0 1 7 11 6 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_6 G r6_11) (r6_3 G r3_6) (r3_2 G) r2_9 (r9_8 G) (r8_0 G r0_8))
                                                            · rcases e3 G with r0_5|b0_5
                                                              · rcases e58 G with r9_10|b9_10
                                                                · exact Or.inl (fast9 76279541962785 0 1 7 11 10 9 6 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_10 G) (r10_9 G r9_10) (r9_6 G r6_9) (r6_2 G r2_6) (r2_3 G) (r3_0 G r0_3))
                                                                · rcases e26 G with r2_10|b2_10
                                                                  · exact Or.inl (fast9 75867242460705 0 1 7 11 10 2 3 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_10 G) (r10_2 G r2_10) (r2_3 G) r3_6 (r6_4 G r4_6) (r4_0 G r0_4))
                                                                  · rcases e10 G with r1_2|b1_2
                                                                    · exact Or.inl (fast9 92360714748465 0 2 1 10 11 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_1 G r1_2) r1_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                                                                    · exact Or.inr (fast10 132311847350800 1 2 3 7 9 8 11 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_7 b7_9 (b9_8 G) b8_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) (b5_1 G b1_5))
                                                              · exact Or.inr (fast10 151075485463585 0 1 3 2 4 9 8 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_4 b4_9 (b9_8 G) b8_11 (b11_10 G) (b10_5 G b5_10) (b5_0 G b0_5))
                                                          · exact Or.inr (fast10 111632914358305 0 1 5 4 10 11 8 9 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_7 G b7_9) (b7_3 G b3_7) (b3_0 G b0_3))
                                                      · exact Or.inr (fast10 132174492279040 2 3 9 7 6 8 11 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_9 (b9_7 G b7_9) (b7_6 G) b6_8 b8_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) (b5_2 G b2_5))
                                                · exact Or.inr (fast10 111714250289185 0 1 5 4 10 11 3 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_11 G) (b11_3 G b3_11) b3_7 b7_9 (b9_8 G) (b8_0 G b0_8))
                                              · exact Or.inr (fast10 132311897677840 1 3 6 7 9 8 11 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 b3_6 (b6_7 G) b7_9 (b9_8 G) b8_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) (b5_1 G b1_5))
                                            · exact Or.inr (fast10 130397891802145 0 1 3 2 4 10 11 8 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_4 b4_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_7 G b7_9) (b7_0 G b0_7))
                                          · exact Or.inr (fast10 111633078952720 1 3 2 4 10 11 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_4 b4_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_1 G b1_6))
                                · rcases e5 G with r0_7|b0_7
                                  · rcases e14 G with r1_6|b1_6
                                    · rcases e30 G with r3_6|b3_6
                                      · rcases e57 G with r8_11|b8_11
                                        · exact Or.inl (fast9 70803458656545 0 1 7 11 8 9 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_8 G r8_11) (r8_9 G) (r9_6 G r6_9) (r6_3 G r3_6) (r3_2 G) (r2_0 G r0_2))
                                        · exact Or.inr (fast10 169841799681040 1 5 4 2 3 7 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_7 b7_9 (b9_8 G) b8_11 (b11_10 G) (b10_1 G b1_10))
                                      · exact Or.inr (fast10 11585508824080 1 5 4 2 3 6 7 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_6 (b6_7 G) b7_9 (b9_8 G) b8_10 (b10_1 G b1_10))
                                    · exact Or.inr (fast10 95140406379280 1 5 2 3 11 10 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_2 G b2_5) (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_1 G b1_6))
                                  · exact Or.inr (fast10 113905220211745 0 1 5 2 3 11 10 8 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_2 G b2_5) (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_7 G b7_9) (b7_0 G b0_7))
                            · rcases e14 G with r1_6|b1_6
                              · rcases e30 G with r3_6|b3_6
                                · rcases e18 G with r1_10|b1_10
                                  · rcases e45 G with r5_9|b5_9
                                    · exact Or.inl (fast9 76485692424225 0 1 7 11 10 6 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_10 G) (r10_6 G r6_10) (r6_4 G r4_6) (r4_5 G) r5_9 (r9_0 G r0_9))
                                    · exact Or.inr (fast10 130038728657185 0 1 5 9 8 10 11 3 2 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_4 (b4_0 G b0_4))
                                  · exact Or.inr (fast10 3660932872225 0 1 10 8 9 7 3 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_9 G) (b9_7 G b7_9) (b7_3 G b3_7) (b3_2 G) b2_5 (b5_4 G) (b4_0 G b0_4))
                                · exact Or.inr (fast10 590394053665 0 1 5 2 3 6 7 9 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_2 G b2_5) (b2_3 G) b3_6 (b6_7 G) b7_9 (b9_8 G) (b8_4 G b4_8) (b4_0 G b0_4))
                              · exact Or.inr (fast10 443515820065 0 1 6 7 3 9 8 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) b3_9 (b9_8 G) (b8_2 G b2_8) b2_5 (b5_4 G) (b4_0 G b0_4))
                          · exact Or.inr (fast10 186334474949665 0 1 5 2 3 7 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_2 G b2_5) (b2_3 G) b3_7 b7_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                    · exact Or.inr (fast10 57610419708160 2 3 11 10 8 9 7 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_5 G b5_6) (b5_4 G) (b4_2 G b2_4))
                  · exact Or.inr (fast10 95140407427105 0 1 5 3 11 10 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_3 G b3_5) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_0 G b0_6))
            · exact Or.inr (fast10 95140407558400 2 4 5 3 11 10 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b2_4 (b4_5 G) (b5_3 G b3_5) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_2 G b2_6))
        · exact Or.inr (fast10 11585409279265 0 1 5 4 2 3 7 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_7 b7_9 (b9_8 G) b8_10 (b10_0 G b0_10))
      · exact Or.inr (fast10 113905219359760 1 5 4 2 3 11 10 8 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_7 G b7_9) (b7_1 G b1_7))

theorem b910_146 (r0_2 : G.red 0 2) (r4_6 : G.red 4 6) (b1_5 : G.blue 1 5) (b3_7 : G.blue 3 7) (b8_10 : G.blue 8 10) (_r0_9 : G.red 0 9) (b2_4 : G.blue 2 4) (r1_11 : G.red 1 11) (r6_9 : G.red 6 9) (r6_11 : G.red 6 11) (b3_5 : G.blue 3 5) (r6_10 : G.red 6 10) (_b5_8 : G.blue 5 8) (b3_8 : G.blue 3 8) (b7_11 : G.blue 7 11) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e6 G with r0_8|b0_8
  · rcases e39 G with r4_9|b4_9
    · rcases e17 G with r1_9|b1_9
      · rcases e34 G with r3_10|b3_10
        · exact Or.inl (fast9 113455940274465 0 1 9 4 6 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_4 G r4_9) r4_6 r6_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
        · rcases e5 G with r0_7|b0_7
          · rcases e46 G with r5_10|b5_10
            · exact Or.inl (fast9 129951086149665 0 1 9 4 5 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_4 G r4_9) (r4_5 G) r5_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_0 G r0_7))
            · rcases e47 G with r5_11|b5_11
              · exact Or.inl (fast9 113458411733025 0 1 9 4 5 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_4 G r4_9) (r4_5 G) r5_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_0 G r0_7))
              · rcases e33 G with r3_9|b3_9
                · exact Or.inl (fast9 57655725295905 0 1 11 10 6 4 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_6 G r6_10) (r6_4 G r4_6) r4_9 (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
                · rcases e22 G with r2_6|b2_6
                  · rcases e35 G with r3_11|b3_11
                    · exact Or.inl (fast9 129948614691105 0 1 9 4 6 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_4 G r4_9) r4_6 r6_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                    · rcases e4 G with r0_6|b0_6
                      · rcases e28 G with r3_4|b3_4
                        · exact Or.inl (fast9 53365036246305 0 1 11 6 2 3 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_6 G r6_11) (r6_2 G r2_6) (r2_3 G) r3_4 r4_9 (r9_8 G) (r8_0 G r0_8))
                        · rcases e21 G with r2_5|b2_5
                          · exact Or.inl (fast9 53365042513185 0 1 11 6 2 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_6 G r6_11) (r6_2 G r2_6) r2_5 (r5_4 G) r4_9 (r9_8 G) (r8_0 G r0_8))
                          · rcases e42 G with r5_6|b5_6
                            · exact Or.inl (fast9 57763105800225 0 1 11 10 6 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_6 G r6_10) (r6_5 G r5_6) (r5_4 G) r4_9 (r9_8 G) (r8_0 G r0_8))
                            · exact Or.inr (fast10 111276036071680 2 3 9 8 10 11 7 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_5 G b5_6) (b5_4 G) (b4_2 G b2_4))
                      · exact Or.inr (fast10 148806023790625 0 1 5 3 9 8 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_3 G b3_5) b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                  · exact Or.inr (fast10 148806023921920 2 4 5 3 9 8 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b2_4 (b4_5 G) (b5_3 G b3_5) b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_2 G b2_6))
          · exact Or.inr (fast10 167158519981345 0 1 5 4 2 3 8 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_8 b8_10 (b10_11 G) (b11_7 G b7_11) (b7_0 G b0_7))
      · exact Or.inr (fast10 132668857734160 1 5 4 2 3 7 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_7 b7_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_1 G b1_9))
    · rcases e10 G with r1_2|b1_2
      · rcases e1 G with r0_3|b0_3
        · exact Or.inl (fast9 95146527957825 0 3 2 1 11 10 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) (r2_1 G r1_2) r1_11 (r11_10 G) (r10_6 G r6_10) r6_9 (r9_8 G) (r8_0 G r0_8))
        · exact Or.inr (fast10 148805856305185 0 1 5 4 9 8 10 11 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_8 G) b8_10 (b10_11 G) (b11_7 G b7_11) (b7_3 G b3_7) (b3_0 G b0_3))
      · exact Or.inr (fast10 95138905403920 1 2 3 7 11 10 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_7 b7_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_1 G b1_5))
  · exact Or.inr (fast10 150677925160225 0 1 5 4 2 3 7 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_7 b7_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))

theorem b910_147 (r0_2 : G.red 0 2) (r4_6 : G.red 4 6) (b1_5 : G.blue 1 5) (b3_7 : G.blue 3 7) (b8_10 : G.blue 8 10) (r0_9 : G.red 0 9) (b2_4 : G.blue 2 4) (r1_11 : G.red 1 11) (r6_9 : G.red 6 9) (r6_11 : G.red 6 11) (b3_5 : G.blue 3 5) (b6_10 : G.blue 6 10) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e6 G with r0_8|b0_8
  · rcases e17 G with r1_9|b1_9
    · rcases e46 G with r5_10|b5_10
      · exact Or.inl (fast9 57763138240545 0 1 11 10 5 4 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) r4_6 r6_9 (r9_8 G) (r8_0 G r0_8))
      · rcases e5 G with r0_7|b0_7
        · rcases e34 G with r3_10|b3_10
          · exact Or.inl (fast9 92842563220065 0 2 3 10 11 1 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_10 (r10_11 G) (r11_1 G r1_11) r1_9 (r9_6 G r6_9) (r6_7 G) (r7_0 G r0_7))
          · rcases e47 G with r5_11|b5_11
            · exact Or.inl (fast9 106142119493745 0 7 6 4 5 11 1 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_11 (r11_1 G r1_11) r1_9 (r9_8 G) (r8_0 G r0_8))
            · rcases e33 G with r3_9|b3_9
              · rcases e21 G with r2_5|b2_5
                · exact Or.inl (fast9 208715334945 0 1 9 3 2 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) (r3_2 G) r2_5 (r5_4 G) r4_6 (r6_7 G) (r7_0 G r0_7))
                · rcases e16 G with r1_8|b1_8
                  · exact Or.inl (fast9 123444205204065 0 2 3 9 8 1 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_9 (r9_8 G) (r8_1 G r1_8) r1_11 (r11_6 G r6_11) (r6_7 G) (r7_0 G r0_7))
                  · rcases e58 G with r9_10|b9_10
                    · rcases e2 G with r0_4|b0_4
                      · rcases e44 G with r5_8|b5_8
                        · exact Or.inl (fast9 92603899379745 0 1 9 10 11 6 4 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 r9_10 (r10_11 G) (r11_6 G r6_11) (r6_4 G r4_6) (r4_5 G) r5_8 (r8_0 G r0_8))
                        · rcases e43 G with r5_7|b5_7
                          · exact Or.inl (fast9 92567660593185 0 1 9 10 11 6 4 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 r9_10 (r10_11 G) (r11_6 G r6_11) (r6_4 G r4_6) (r4_5 G) r5_7 (r7_0 G r0_7))
                          · rcases e14 G with r1_6|b1_6
                            · exact Or.inl (fast9 111328102462065 0 2 3 9 10 11 1 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_9 r9_10 (r10_11 G) (r11_1 G r1_11) r1_6 (r6_7 G) (r7_0 G r0_7))
                            · exact Or.inr (fast10 150676889290000 1 6 7 3 2 4 5 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_4 (b4_5 G) b5_11 (b11_10 G) (b10_8 G b8_10) (b8_1 G b1_8))
                      · exact Or.inr (fast10 75868285864225 0 1 5 11 10 6 7 3 2 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_4 (b4_0 G b0_4))
                    · exact Or.inr (fast10 9459248354320 1 5 4 2 3 7 6 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_7 (b7_6 G) b6_10 (b10_9 G b9_10) (b9_8 G) (b8_1 G b1_8))
              · rcases e52 G with r7_8|b7_8
                · rcases e40 G with r4_10|b4_10
                  · exact Or.inl (fast9 57829419712545 0 1 11 10 4 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_4 G r4_10) r4_6 (r6_7 G) r7_8 (r8_9 G) (r9_0 G r0_9))
                  · rcases e55 G with r7_11|b7_11
                    · rcases e2 G with r0_4|b0_4
                      · rcases e44 G with r5_8|b5_8
                        · exact Or.inl (fast9 140963365650465 0 1 9 8 5 4 6 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) r4_6 r6_11 (r11_7 G r7_11) (r7_0 G r0_7))
                        · rcases e27 G with r2_11|b2_11
                          · rcases e21 G with r2_5|b2_5
                            · exact Or.inl (fast9 105760692963105 0 1 9 6 7 11 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) (r6_7 G) r7_11 (r11_2 G r2_11) r2_5 (r5_4 G) (r4_0 G r0_4))
                            · rcases e28 G with r3_4|b3_4
                              · exact Or.inl (fast9 105760684607265 0 1 9 6 7 11 2 3 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) (r6_7 G) r7_11 (r11_2 G r2_11) (r2_3 G) r3_4 (r4_0 G r0_4))
                              · rcases e32 G with r3_8|b3_8
                                · exact Or.inl (fast9 105799338723105 0 1 9 6 7 11 2 3 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) (r6_7 G) r7_11 (r11_2 G r2_11) (r2_3 G) r3_8 (r8_0 G r0_8))
                                · rcases e25 G with r2_9|b2_9
                                  · exact Or.inl (fast9 53147939177505 0 1 11 2 9 8 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_2 G r2_11) r2_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
                                  · exact Or.inr (fast10 76594134810880 2 4 5 11 10 6 7 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b2_4 (b4_5 G) b5_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_3 G b3_7) b3_8 (b8_9 G) (b9_2 G b2_9))
                          · exact Or.inr (fast10 186180258914560 2 4 5 8 9 3 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b2_4 (b4_5 G) b5_8 (b8_9 G) (b9_3 G b3_9) b3_7 (b7_6 G) b6_10 (b10_11 G) (b11_2 G b2_11))
                      · exact Or.inr (fast10 75868285864225 0 1 5 11 10 6 7 3 2 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_4 (b4_0 G b0_4))
                    · exact Or.inr (fast10 146460374606080 2 3 9 8 10 6 7 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_6 G b6_10) (b6_7 G) b7_11 (b11_5 G b5_11) (b5_4 G) (b4_2 G b2_4))
                · exact Or.inr (fast10 148658860990720 2 3 9 8 7 6 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) b6_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_2 G b2_4))
        · rcases e25 G with r2_9|b2_9
          · rcases e35 G with r3_11|b3_11
            · rcases e54 G with r7_10|b7_10
              · exact Or.inl (fast9 129949939829025 0 1 9 6 7 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) (r6_7 G) r7_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
              · rcases e41 G with r4_11|b4_11
                · rcases e44 G with r5_8|b5_8
                  · exact Or.inl (fast9 105797938271265 0 1 9 2 3 11 4 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) (r2_3 G) r3_11 (r11_4 G r4_11) (r4_5 G) r5_8 (r8_0 G r0_8))
                  · rcases e33 G with r3_9|b3_9
                    · rcases e52 G with r7_8|b7_8
                      · exact Or.inl (fast9 105800194348065 0 1 9 2 3 11 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) (r2_3 G) r3_11 (r11_6 G r6_11) (r6_7 G) r7_8 (r8_0 G r0_8))
                      · rcases e15 G with r1_7|b1_7
                        · exact Or.inl (fast9 106172464330785 0 1 7 6 4 11 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) r4_11 (r11_3 G r3_11) (r3_2 G) r2_9 (r9_0 G r0_9))
                        · rcases e11 G with r1_3|b1_3
                          · rcases e21 G with r2_5|b2_5
                            · exact Or.inl (fast9 588533609505 0 1 3 2 5 4 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_5 (r5_4 G) r4_6 r6_9 (r9_8 G) (r8_0 G r0_8))
                            · rcases e45 G with r5_9|b5_9
                              · exact Or.inl (fast9 70957246328865 0 1 3 11 6 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_11 (r11_6 G r6_11) (r6_4 G r4_6) (r4_5 G) r5_9 (r9_8 G) (r8_0 G r0_8))
                              · rcases e8 G with r0_10|b0_10
                                · exact Or.inl (fast9 150976791524385 0 1 3 2 9 6 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_9 (r9_6 G r6_9) (r6_4 G r4_6) r4_11 (r11_10 G) (r10_0 G r0_10))
                                · exact Or.inr (fast10 11584339854625 0 1 7 3 2 4 5 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_3 G b3_7) (b3_2 G) b2_4 (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_0 G b0_10))
                          · exact Or.inr (fast10 8828999775265 0 1 3 2 4 5 8 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_4 (b4_5 G) b5_8 b8_10 (b10_6 G b6_10) (b6_7 G) (b7_0 G b0_7))
                    · exact Or.inr (fast10 10413688513825 0 1 5 4 2 3 9 8 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_7 G b7_10) (b7_0 G b0_7))
                · exact Or.inr (fast10 131944234239265 0 1 5 3 2 4 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_3 G b3_5) (b3_2 G) b2_4 b4_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_0 G b0_7))
            · exact Or.inr (fast10 131944234116385 0 1 5 4 2 3 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_0 G b0_7))
          · exact Or.inr (fast10 9241313166625 0 1 5 3 2 9 8 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_3 G b3_5) (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_6 G b6_10) (b6_7 G) (b7_0 G b0_7))
    · exact Or.inr (fast10 9523672863760 1 5 4 2 3 7 6 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_7 (b7_6 G) b6_10 (b10_8 G b8_10) (b8_9 G) (b9_1 G b1_9))
  · exact Or.inr (fast10 9940571022625 0 1 5 4 2 3 7 6 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_7 (b7_6 G) b6_10 (b10_8 G b8_10) (b8_0 G b0_8))

theorem b910_148 (r0_2 : G.red 0 2) (r4_6 : G.red 4 6) (b1_5 : G.blue 1 5) (b3_7 : G.blue 3 7) (b8_10 : G.blue 8 10) (r0_9 : G.red 0 9) (b2_4 : G.blue 2 4) (_r1_11 : G.red 1 11) (b6_9 : G.blue 6 9) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e47 G with r5_11|b5_11
  · rcases e18 G with r1_10|b1_10
    · rcases e6 G with r0_8|b0_8
      · rcases e52 G with r7_8|b7_8
        · exact Or.inl (fast9 73708204326945 0 1 10 11 5 4 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) r4_6 (r6_7 G) r7_8 (r8_0 G r0_8))
        · rcases e4 G with r0_6|b0_6
          · rcases e53 G with r7_9|b7_9
            · exact Or.inl (fast9 74288024911905 0 1 10 11 5 4 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) r4_6 (r6_7 G) r7_9 (r9_0 G r0_9))
            · rcases e35 G with r3_11|b3_11
              · rcases e23 G with r2_7|b2_7
                · exact Or.inl (fast9 73669549623585 0 1 10 11 5 4 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) r4_6 (r6_7 G) (r7_2 G r2_7) (r2_0 G r0_2))
                · rcases e48 G with r6_8|b6_8
                  · exact Or.inl (fast9 74320237166625 0 1 10 11 5 4 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) r4_6 r6_8 (r8_9 G) (r9_0 G r0_9))
                  · rcases e9 G with r0_11|b0_11
                    · rcases e8 G with r0_10|b0_10
                      · rcases e15 G with r1_7|b1_7
                        · exact Or.inl (fast9 123146181380385 0 1 7 6 4 5 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                        · rcases e34 G with r3_10|b3_10
                          · rcases e39 G with r4_9|b4_9
                            · exact Or.inl (fast9 91847882391585 0 1 10 3 11 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_3 G r3_10) r3_11 (r11_5 G r5_11) (r5_4 G) r4_9 (r9_8 G) (r8_0 G r0_8))
                            · rcases e27 G with r2_11|b2_11
                              · exact Or.inl (fast9 108851810026785 0 1 10 3 2 11 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_3 G r3_10) (r3_2 G) r2_11 (r11_5 G r5_11) (r5_4 G) r4_6 (r6_0 G r0_6))
                              · exact Or.inr (fast10 95140658218000 1 5 4 2 11 10 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) (b4_2 G b2_4) b2_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_1 G b1_7))
                          · exact Or.inr (fast10 7179728016400 1 5 4 2 3 10 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_10 (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_1 G b1_7))
                      · exact Or.inr (fast10 11035787683105 0 1 5 4 2 3 7 6 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_7 (b7_6 G) b6_8 b8_10 (b10_0 G b0_10))
                    · exact Or.inr (fast10 185853707314465 0 1 5 4 2 3 7 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_7 b7_8 b8_10 (b10_11 G) (b11_0 G b0_11))
              · rcases e15 G with r1_7|b1_7
                · rcases e45 G with r5_9|b5_9
                  · exact Or.inl (fast9 111639931125825 0 6 7 1 10 11 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_7 G) (r7_1 G r1_7) r1_10 (r10_11 G) (r11_5 G r5_11) r5_9 (r9_8 G) (r8_0 G r0_8))
                  · exact Or.inr (fast10 57747573448960 2 3 11 10 8 7 6 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_7 G b7_8) (b7_6 G) b6_9 (b9_5 G b5_9) (b5_4 G) (b4_2 G b2_4))
                · exact Or.inr (fast10 113905219359760 1 5 4 2 3 11 10 8 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_7 G b7_9) (b7_1 G b1_7))
          · exact Or.inr (fast10 654885283105 0 1 5 4 2 3 7 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_7 b7_8 (b8_9 G) (b9_6 G b6_9) (b6_0 G b0_6))
      · exact Or.inr (fast10 663441663265 0 1 5 4 2 3 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_7 (b7_6 G) b6_9 (b9_8 G) (b8_0 G b0_8))
    · exact Or.inr (fast10 11585257165840 1 5 4 2 3 7 6 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_7 (b7_6 G) b6_9 (b9_8 G) b8_10 (b10_1 G b1_10))
  · exact Or.inr (fast10 148804319453440 2 3 7 6 9 8 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 (b7_6 G) b6_9 (b9_8 G) b8_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_2 G b2_4))

theorem b910_149 (r0_2 : G.red 0 2) (r4_6 : G.red 4 6) (b1_5 : G.blue 1 5) (b3_7 : G.blue 3 7) (b8_10 : G.blue 8 10) (r0_9 : G.red 0 9) (b2_4 : G.blue 2 4) (b1_11 : G.blue 1 11) (r7_9 : G.red 7 9) (r6_8 : G.red 6 8) (r6_11 : G.red 6 11) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e29 G with r3_5|b3_5
  · rcases e46 G with r5_10|b5_10
    · exact Or.inl (fast9 111671418827265 0 2 3 5 10 11 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_5 r5_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) r7_9 (r9_0 G r0_9))
    · rcases e17 G with r1_9|b1_9
      · exact Or.inl (fast9 207323826465 0 1 9 7 6 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_7 G r7_9) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
      · rcases e5 G with r0_7|b0_7
        · exact Or.inl (fast9 582341702145 0 2 3 5 4 6 8 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_5 (r5_4 G) r4_6 r6_8 (r8_9 G) (r9_7 G r7_9) (r7_0 G r0_7))
        · exact Or.inr (fast10 5723587581985 0 1 9 8 10 5 4 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_5 G b5_10) (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_7 (b7_0 G b0_7))
  · rcases e25 G with r2_9|b2_9
    · rcases e18 G with r1_10|b1_10
      · rcases e47 G with r5_11|b5_11
        · exact Or.inl (fast9 74288024911905 0 1 10 11 5 4 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) r4_6 (r6_7 G) r7_9 (r9_0 G r0_9))
        · rcases e33 G with r3_9|b3_9
          · exact Or.inl (fast9 74150009932065 0 1 10 11 6 7 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) r7_9 (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
          · rcases e3 G with r0_5|b0_5
            · rcases e5 G with r0_7|b0_7
              · rcases e34 G with r3_10|b3_10
                · exact Or.inl (fast9 3743466669345 0 1 10 3 2 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_3 G r3_10) (r3_2 G) r2_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_0 G r0_7))
                · rcases e6 G with r0_8|b0_8
                  · rcases e28 G with r3_4|b3_4
                    · exact Or.inl (fast9 74285838661665 0 1 10 11 6 4 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_6 G r6_11) (r6_4 G r4_6) (r4_3 G r3_4) (r3_2 G) r2_9 (r9_0 G r0_9))
                    · rcases e11 G with r1_3|b1_3
                      · exact Or.inl (fast9 345335411745 0 1 3 2 9 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_9 (r9_7 G r7_9) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                      · rcases e52 G with r7_8|b7_8
                        · exact Or.inl (fast9 74248794147105 0 1 10 11 6 7 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) r7_8 (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
                        · rcases e39 G with r4_9|b4_9
                          · exact Or.inl (fast9 74150019858465 0 1 10 11 6 7 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) r7_9 (r9_4 G r4_9) (r4_5 G) (r5_0 G r0_5))
                          · rcases e4 G with r0_6|b0_6
                            · rcases e30 G with r3_6|b3_6
                              · exact Or.inl (fast9 74219534706465 0 1 10 11 6 3 2 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_6 G r6_11) (r6_3 G r3_6) (r3_2 G) r2_9 (r9_7 G r7_9) (r7_0 G r0_7))
                              · exact Or.inr (fast10 185853806859280 1 5 4 2 3 6 7 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_6 (b6_7 G) b7_8 b8_10 (b10_11 G) (b11_1 G b1_11))
                            · exact Or.inr (fast10 113286646607905 0 1 3 4 5 11 10 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_4 (b4_5 G) b5_11 (b11_10 G) (b10_8 G b8_10) (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
                  · rcases e39 G with r4_9|b4_9
                    · exact Or.inl (fast9 74150019858465 0 1 10 11 6 7 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) r7_9 (r9_4 G r4_9) (r4_5 G) (r5_0 G r0_5))
                    · exact Or.inr (fast10 76527730976545 0 1 5 11 10 3 2 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_4 b4_9 (b9_8 G) (b8_0 G b0_8))
              · rcases e39 G with r4_9|b4_9
                · exact Or.inl (fast9 74150019858465 0 1 10 11 6 7 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) r7_9 (r9_4 G r4_9) (r4_5 G) (r5_0 G r0_5))
                · exact Or.inr (fast10 57611081193505 0 1 11 10 8 9 4 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_4 G b4_9) (b4_2 G b2_4) (b2_3 G) b3_7 (b7_0 G b0_7))
            · exact Or.inr (fast10 57608407447585 0 1 11 10 8 9 3 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_4 (b4_5 G) (b5_0 G b0_5))
      · rcases e3 G with r0_5|b0_5
        · rcases e34 G with r3_10|b3_10
          · exact Or.inl (fast9 95176544712705 0 5 4 6 11 10 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) r4_6 r6_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) r2_9 (r9_0 G r0_9))
          · rcases e39 G with r4_9|b4_9
            · rcases e35 G with r3_11|b3_11
              · exact Or.inl (fast9 70851484987905 0 2 3 11 6 7 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_6 G r6_11) (r6_7 G) r7_9 (r9_4 G r4_9) (r4_5 G) (r5_0 G r0_5))
              · rcases e26 G with r2_10|b2_10
                · exact Or.inl (fast9 74150019858945 0 2 10 11 6 7 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) r7_9 (r9_4 G r4_9) (r4_5 G) (r5_0 G r0_5))
                · rcases e52 G with r7_8|b7_8
                  · rcases e4 G with r0_6|b0_6
                    · rcases e32 G with r3_8|b3_8
                      · exact Or.inl (fast9 499920679425 0 2 3 8 6 7 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 (r8_6 G r6_8) (r6_7 G) r7_9 (r9_4 G r4_9) (r4_5 G) (r5_0 G r0_5))
                      · rcases e28 G with r3_4|b3_4
                        · exact Or.inl (fast9 444682421505 0 5 4 3 2 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_0 G r0_6))
                        · rcases e49 G with r6_9|b6_9
                          · rcases e11 G with r1_3|b1_3
                            · exact Or.inl (fast9 345335411745 0 1 3 2 9 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_9 (r9_7 G r7_9) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                            · rcases e40 G with r4_10|b4_10
                              · exact Or.inl (fast9 113457023681025 0 2 9 7 6 11 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_9 (r9_7 G r7_9) (r7_6 G) r6_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) (r5_0 G r0_5))
                              · rcases e9 G with r0_11|b0_11
                                · rcases e46 G with r5_10|b5_10
                                  · exact Or.inl (fast9 167333091213825 0 2 9 7 6 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_9 (r9_7 G r7_9) (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_10 (r10_11 G) (r11_0 G r0_11))
                                  · rcases e54 G with r7_10|b7_10
                                    · exact Or.inl (fast9 167561507569665 0 5 4 6 8 9 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) r4_6 r6_8 (r8_9 G) (r9_7 G r7_9) r7_10 (r10_11 G) (r11_0 G r0_11))
                                    · rcases e30 G with r3_6|b3_6
                                      · exact Or.inl (fast9 508225401345 0 2 3 6 7 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_6 (r6_7 G) r7_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) (r5_0 G r0_5))
                                      · rcases e5 G with r0_7|b0_7
                                        · rcases e58 G with r9_10|b9_10
                                          · exact Or.inl (fast9 167633985142785 0 5 4 6 7 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) r4_6 (r6_7 G) r7_8 (r8_9 G) r9_10 (r10_11 G) (r11_0 G r0_11))
                                          · rcases e15 G with r1_7|b1_7
                                            · rcases e47 G with r5_11|b5_11
                                              · exact Or.inl (fast9 158764347359265 0 1 7 6 8 9 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) r5_11 (r11_0 G r0_11))
                                              · rcases e8 G with r0_10|b0_10
                                                · exact Or.inl (fast9 150994793398305 0 1 7 8 9 4 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_8 (r8_9 G) (r9_4 G r4_9) r4_6 r6_11 (r11_10 G) (r10_0 G r0_10))
                                                · exact Or.inr (fast10 63774229100065 0 1 11 5 4 2 3 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_5 G b5_11) (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_6 (b6_7 G) b7_10 (b10_0 G b0_10))
                                            · rcases e6 G with r0_8|b0_8
                                              · rcases e44 G with r5_8|b5_8
                                                · rcases e16 G with r1_8|b1_8
                                                  · exact Or.inl (fast9 564624951585 0 1 8 5 4 6 7 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_5 G r5_8) (r5_4 G) r4_6 (r6_7 G) r7_9 (r9_2 G r2_9) (r2_0 G r0_2))
                                                  · exact Or.inr (fast10 9459500012560 1 5 4 2 3 6 7 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_6 (b6_7 G) b7_10 (b10_9 G b9_10) (b9_8 G) (b8_1 G b1_8))
                                                · exact Or.inr (fast10 186397829182480 1 7 3 2 4 5 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_3 G b3_7) (b3_2 G) b2_4 (b4_5 G) b5_8 (b8_9 G) b9_10 (b10_11 G) (b11_1 G b1_11))
                                              · exact Or.inr (fast10 9940822680865 0 1 5 4 2 3 6 7 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_6 (b6_7 G) b7_10 (b10_8 G b8_10) (b8_0 G b0_8))
                                        · exact Or.inr (fast10 129745210869025 0 1 5 4 2 10 11 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) b2_10 (b10_11 G) (b11_3 G b3_11) b3_6 (b6_7 G) (b7_0 G b0_7))
                                · rcases e58 G with r9_10|b9_10
                                  · rcases e14 G with r1_6|b1_6
                                    · rcases e5 G with r0_7|b0_7
                                      · exact Or.inl (fast9 95075881385985 0 5 4 6 11 10 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) r4_6 r6_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_7 G r7_8) (r7_0 G r0_7))
                                      · rcases e30 G with r3_6|b3_6
                                        · exact Or.inl (fast9 508225401345 0 2 3 6 7 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_6 (r6_7 G) r7_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) (r5_0 G r0_5))
                                        · exact Or.inr (fast10 129745210869025 0 1 5 4 2 10 11 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) b2_10 (b10_11 G) (b11_3 G b3_11) b3_6 (b6_7 G) (b7_0 G b0_7))
                                    · exact Or.inr (fast10 185818595940385 0 1 6 7 3 5 4 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) b3_5 (b5_4 G) (b4_2 G b2_4) b2_10 (b10_11 G) (b11_0 G b0_11))
                                  · exact Or.inr (fast10 186397289112865 0 1 5 4 2 3 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_8 (b8_9 G) b9_10 (b10_11 G) (b11_0 G b0_11))
                          · exact Or.inr (fast10 11585257165840 1 5 4 2 3 7 6 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_7 (b7_6 G) b6_9 (b9_8 G) b8_10 (b10_1 G b1_10))
                    · exact Or.inr (fast10 129744959210785 0 1 5 4 2 10 11 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) b2_10 (b10_11 G) (b11_3 G b3_11) b3_7 (b7_6 G) (b6_0 G b0_6))
                  · rcases e30 G with r3_6|b3_6
                    · rcases e58 G with r9_10|b9_10
                      · exact Or.inl (fast9 95039113409025 0 2 3 6 11 10 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_6 r6_11 (r11_10 G) (r10_9 G r9_10) (r9_4 G r4_9) (r4_5 G) (r5_0 G r0_5))
                      · exact Or.inr (fast10 186398898607120 1 5 4 2 3 7 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_7 b7_8 (b8_9 G) b9_10 (b10_11 G) (b11_1 G b1_11))
                    · exact Or.inr (fast10 185853806859280 1 5 4 2 3 6 7 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_6 (b6_7 G) b7_8 b8_10 (b10_11 G) (b11_1 G b1_11))
            · rcases e9 G with r0_11|b0_11
              · rcases e52 G with r7_8|b7_8
                · rcases e14 G with r1_6|b1_6
                  · rcases e28 G with r3_4|b3_4
                    · exact Or.inl (fast9 344731448865 0 1 6 7 9 2 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_9 (r9_2 G r2_9) (r2_3 G) r3_4 (r4_5 G) (r5_0 G r0_5))
                    · rcases e26 G with r2_10|b2_10
                      · exact Or.inl (fast9 167560683194145 0 1 6 7 8 9 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_8 (r8_9 G) (r9_2 G r2_9) r2_10 (r10_11 G) (r11_0 G r0_11))
                      · rcases e35 G with r3_11|b3_11
                        · exact Or.inl (fast9 158764590204705 0 1 6 7 8 9 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_11 (r11_0 G r0_11))
                        · rcases e4 G with r0_6|b0_6
                          · rcases e46 G with r5_10|b5_10
                            · exact Or.inl (fast9 167333091213825 0 2 9 7 6 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_9 (r9_7 G r7_9) (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_10 (r10_11 G) (r11_0 G r0_11))
                            · rcases e1 G with r0_3|b0_3
                              · exact Or.inl (fast9 298090767105 0 3 2 9 8 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                              · rcases e57 G with r8_11|b8_11
                                · rcases e40 G with r4_10|b4_10
                                  · exact Or.inl (fast9 111630545586465 0 1 6 4 10 11 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) r4_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
                                  · rcases e47 G with r5_11|b5_11
                                    · exact Or.inl (fast9 106132992690465 0 1 6 4 5 11 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) r5_11 (r11_8 G r8_11) (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
                                    · exact Or.inr (fast10 76373112170785 0 1 5 11 10 8 9 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_4 G b4_9) (b4_2 G b2_4) (b2_3 G) (b3_0 G b0_3))
                                · exact Or.inr (fast10 132310765971745 0 1 5 4 9 8 11 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_8 G) b8_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) (b3_0 G b0_3))
                          · exact Or.inr (fast10 129744959210785 0 1 5 4 2 10 11 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) b2_10 (b10_11 G) (b11_3 G b3_11) b3_7 (b7_6 G) (b6_0 G b0_6))
                  · exact Or.inr (fast10 186333700441360 1 6 7 3 2 4 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_4 b4_9 (b9_8 G) b8_10 (b10_11 G) (b11_1 G b1_11))
                · rcases e27 G with r2_11|b2_11
                  · rcases e14 G with r1_6|b1_6
                    · rcases e46 G with r5_10|b5_10
                      · exact Or.inl (fast9 130360903206945 0 1 6 4 5 10 11 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) r5_10 (r10_11 G) (r11_2 G r2_11) r2_9 (r9_0 G r0_9))
                      · rcases e30 G with r3_6|b3_6
                        · rcases e6 G with r0_8|b0_8
                          · rcases e40 G with r4_10|b4_10
                            · exact Or.inl (fast9 113249757971745 0 1 6 3 2 11 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_3 G r3_6) (r3_2 G) r2_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) (r5_0 G r0_5))
                            · rcases e54 G with r7_10|b7_10
                              · exact Or.inl (fast9 167540013679905 0 1 6 3 2 9 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_3 G r3_6) (r3_2 G) r2_9 (r9_7 G r7_9) r7_10 (r10_11 G) (r11_0 G r0_11))
                              · rcases e1 G with r0_3|b0_3
                                · rcases e58 G with r9_10|b9_10
                                  · exact Or.inl (fast9 113838158529825 0 1 6 3 2 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_3 G r3_6) (r3_2 G) r2_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_0 G r0_8))
                                  · exact Or.inr (fast10 186398898607120 1 5 4 2 3 7 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_7 b7_8 (b8_9 G) b9_10 (b10_11 G) (b11_1 G b1_11))
                                · exact Or.inr (fast10 57692422316065 0 1 11 10 5 4 9 8 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_9 (b9_8 G) (b8_7 G b7_8) (b7_3 G b3_7) (b3_0 G b0_3))
                          · exact Or.inr (fast10 57836035401505 0 1 11 10 5 3 2 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_5 G b5_10) (b5_3 G b3_5) (b3_2 G) b2_4 b4_9 (b9_8 G) (b8_0 G b0_8))
                        · exact Or.inr (fast10 185853806859280 1 5 4 2 3 6 7 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_6 (b6_7 G) b7_8 b8_10 (b10_11 G) (b11_1 G b1_11))
                    · exact Or.inr (fast10 186333700441360 1 6 7 3 2 4 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_4 b4_9 (b9_8 G) b8_10 (b10_11 G) (b11_1 G b1_11))
                  · exact Or.inr (fast10 169622756358160 1 5 4 9 8 7 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_9 (b9_8 G) (b8_7 G b7_8) (b7_3 G b3_7) (b3_2 G) b2_11 (b11_10 G) (b10_1 G b1_10))
              · exact Or.inr (fast10 186332864726305 0 1 5 3 2 4 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_3 G b3_5) (b3_2 G) b2_4 b4_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
        · rcases e49 G with r6_9|b6_9
          · rcases e52 G with r7_8|b7_8
            · rcases e34 G with r3_10|b3_10
              · exact Or.inl (fast9 93013791486465 0 2 3 10 11 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) r7_8 (r8_9 G) (r9_0 G r0_9))
              · rcases e14 G with r1_6|b1_6
                · rcases e39 G with r4_9|b4_9
                  · rcases e35 G with r3_11|b3_11
                    · rcases e46 G with r5_10|b5_10
                      · exact Or.inl (fast9 129742427949345 0 1 6 4 5 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) r5_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                      · rcases e47 G with r5_11|b5_11
                        · exact Or.inl (fast9 106171647424545 0 1 6 4 5 11 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) r5_11 (r11_3 G r3_11) (r3_2 G) r2_9 (r9_0 G r0_9))
                        · rcases e40 G with r4_10|b4_10
                          · exact Or.inl (fast9 111669200320545 0 1 6 4 10 11 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) r4_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_9 (r9_0 G r0_9))
                          · rcases e54 G with r7_10|b7_10
                            · exact Or.inl (fast9 111670273800225 0 1 6 7 10 11 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_9 (r9_0 G r0_9))
                            · rcases e17 G with r1_9|b1_9
                              · exact Or.inl (fast9 123370083485985 0 1 9 8 7 6 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) r6_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                              · exact Or.inr (fast10 5722518157345 0 1 9 8 10 7 3 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_7 G b7_10) (b7_3 G b3_7) (b3_2 G) b2_4 (b4_5 G) (b5_0 G b0_5))
                    · rcases e33 G with r3_9|b3_9
                      · rcases e26 G with r2_10|b2_10
                        · rcases e47 G with r5_11|b5_11
                          · exact Or.inl (fast9 113868228790305 0 1 6 4 5 11 10 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) r5_11 (r11_10 G) (r10_2 G r2_10) r2_9 (r9_0 G r0_9))
                          · rcases e46 G with r5_10|b5_10
                            · exact Or.inl (fast9 7215600928545 0 1 6 4 5 10 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) r5_10 (r10_2 G r2_10) (r2_3 G) r3_9 (r9_0 G r0_9))
                            · rcases e44 G with r5_8|b5_8
                              · exact Or.inl (fast9 506862012705 0 1 6 4 5 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) r5_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
                              · rcases e59 G with r9_11|b9_11
                                · exact Or.inl (fast9 132376311105825 0 1 6 7 8 9 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_8 (r8_9 G) r9_11 (r11_10 G) (r10_2 G r2_10) (r2_0 G r0_2))
                                · exact Or.inr (fast10 109212439509025 0 1 10 8 9 11 3 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_9 G) b9_11 (b11_3 G b3_11) (b3_2 G) b2_4 (b4_5 G) (b5_0 G b0_5))
                        · rcases e44 G with r5_8|b5_8
                          · exact Or.inl (fast9 506862012705 0 1 6 4 5 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) r5_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
                          · rcases e5 G with r0_7|b0_7
                            · rcases e21 G with r2_5|b2_5
                              · exact Or.inl (fast9 552227599905 0 1 6 4 5 2 3 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_9 (r9_7 G r7_9) (r7_0 G r0_7))
                              · rcases e46 G with r5_10|b5_10
                                · exact Or.inl (fast9 76416115214625 0 1 6 11 10 5 4 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) r4_9 (r9_2 G r2_9) (r2_0 G r0_2))
                                · rcases e4 G with r0_6|b0_6
                                  · rcases e50 G with r6_10|b6_10
                                    · rcases e47 G with r5_11|b5_11
                                      · exact Or.inl (fast9 92908789631265 0 1 6 10 11 5 4 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) r4_9 (r9_2 G r2_9) (r2_0 G r0_2))
                                      · rcases e59 G with r9_11|b9_11
                                        · rcases e40 G with r4_10|b4_10
                                          · exact Or.inl (fast9 111531761371425 0 1 6 4 10 11 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) r4_10 (r10_11 G) (r11_9 G r9_11) (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
                                          · rcases e43 G with r5_7|b5_7
                                            · exact Or.inl (fast9 581487036705 0 1 6 4 5 7 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) r5_7 r7_8 (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
                                            · rcases e30 G with r3_6|b3_6
                                              · exact Or.inl (fast9 111568553521665 0 2 3 6 10 11 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_6 r6_10 (r10_11 G) (r11_9 G r9_11) (r9_8 G) (r8_7 G r7_8) (r7_0 G r0_7))
                                              · exact Or.inr (fast10 57177165624865 0 1 11 10 4 2 3 6 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_4 G b4_10) (b4_2 G b2_4) (b2_3 G) b3_6 (b6_7 G) (b7_5 G b5_7) (b5_0 G b0_5))
                                        · exact Or.inr (fast10 109212439509025 0 1 10 8 9 11 3 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_9 G) b9_11 (b11_3 G b3_11) (b3_2 G) b2_4 (b4_5 G) (b5_0 G b0_5))
                                    · exact Or.inr (fast10 57176310249505 0 1 11 10 6 7 3 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_4 (b4_5 G) (b5_0 G b0_5))
                                  · exact Or.inr (fast10 129744959210785 0 1 5 4 2 10 11 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) b2_10 (b10_11 G) (b11_3 G b3_11) b3_7 (b7_6 G) (b6_0 G b0_6))
                            · exact Or.inr (fast10 57198770624545 0 1 11 10 8 5 4 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_5 G b5_8) (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_7 (b7_0 G b0_7))
                      · exact Or.inr (fast10 57608407447585 0 1 11 10 8 9 3 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_4 (b4_5 G) (b5_0 G b0_5))
                  · exact Or.inr (fast10 57608407324705 0 1 11 10 8 9 4 2 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_4 G b4_9) (b4_2 G b2_4) (b2_3 G) b3_5 (b5_0 G b0_5))
                · rcases e9 G with r0_11|b0_11
                  · rcases e45 G with r5_9|b5_9
                    · rcases e33 G with r3_9|b3_9
                      · rcases e40 G with r4_10|b4_10
                        · exact Or.inl (fast9 167402088641025 0 2 3 9 7 6 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_9 (r9_7 G r7_9) (r7_6 G) (r6_4 G r4_6) r4_10 (r10_11 G) (r11_0 G r0_11))
                        · rcases e55 G with r7_11|b7_11
                          · exact Or.inl (fast9 158606822879745 0 2 3 9 5 4 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_9 (r9_5 G r5_9) (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_0 G r0_11))
                          · exact Or.inr (fast10 94559135168545 0 1 6 7 11 10 3 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_4 (b4_5 G) (b5_0 G b0_5))
                      · exact Or.inr (fast10 57608407447585 0 1 11 10 8 9 3 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_4 (b4_5 G) (b5_0 G b0_5))
                    · exact Or.inr (fast10 11584373409040 1 6 7 3 2 4 5 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_4 (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_1 G b1_10))
                  · exact Or.inr (fast10 185819195462785 0 5 4 2 3 7 6 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_7 (b7_6 G) (b6_1 G b1_6) b1_10 (b10_11 G) (b11_0 G b0_11))
            · exact Or.inr (fast10 57197701199905 0 1 11 10 8 7 3 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_7 G b7_8) (b7_3 G b3_7) (b3_2 G) b2_4 (b4_5 G) (b5_0 G b0_5))
          · exact Or.inr (fast10 57610671788065 0 1 11 10 8 9 6 7 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_3 G b3_7) b3_5 (b5_0 G b0_5))
    · rcases e3 G with r0_5|b0_5
      · rcases e37 G with r4_7|b4_7
        · rcases e34 G with r3_10|b3_10
          · exact Or.inl (fast9 92360966418945 0 2 3 10 11 6 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_4 G r4_7) (r4_5 G) (r5_0 G r0_5))
          · rcases e14 G with r1_6|b1_6
            · rcases e6 G with r0_8|b0_8
              · rcases e18 G with r1_10|b1_10
                · exact Or.inl (fast9 74257652908065 0 1 10 11 6 4 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_6 G r6_11) (r6_4 G r4_6) r4_7 r7_9 (r9_8 G) (r8_0 G r0_8))
                · rcases e57 G with r8_11|b8_11
                  · exact Or.inl (fast9 70804475215905 0 1 6 11 8 9 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_11 (r11_8 G r8_11) (r8_9 G) (r9_7 G r7_9) (r7_4 G r4_7) (r4_5 G) (r5_0 G r0_5))
                  · rcases e1 G with r0_3|b0_3
                    · rcases e26 G with r2_10|b2_10
                      · exact Or.inl (fast9 92360966415105 0 3 2 10 11 6 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_4 G r4_7) (r4_5 G) (r5_0 G r0_5))
                      · rcases e39 G with r4_9|b4_9
                        · rcases e21 G with r2_5|b2_5
                          · exact Or.inl (fast9 344729229345 0 1 6 7 9 4 5 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_9 (r9_4 G r4_9) (r4_5 G) (r5_2 G r2_5) (r2_3 G) (r3_0 G r0_3))
                          · rcases e42 G with r5_6|b5_6
                            · rcases e27 G with r2_11|b2_11
                              · exact Or.inl (fast9 70957245342465 0 3 2 11 6 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_11 (r11_6 G r6_11) (r6_5 G r5_6) (r5_4 G) r4_9 (r9_8 G) (r8_0 G r0_8))
                              · rcases e35 G with r3_11|b3_11
                                · exact Or.inl (fast9 70957245346305 0 2 3 11 6 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_6 G r6_11) (r6_5 G r5_6) (r5_4 G) r4_9 (r9_8 G) (r8_0 G r0_8))
                                · rcases e23 G with r2_7|b2_7
                                  · exact Or.inl (fast9 414250801185 0 1 6 5 4 9 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_5 G r5_6) (r5_4 G) r4_9 (r9_7 G r7_9) (r7_2 G r2_7) (r2_3 G) (r3_0 G r0_3))
                                  · rcases e49 G with r6_9|b6_9
                                    · rcases e4 G with r0_6|b0_6
                                      · rcases e32 G with r3_8|b3_8
                                        · exact Or.inl (fast9 443774437665 0 1 6 4 7 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) r4_7 r7_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                                        · rcases e8 G with r0_10|b0_10
                                          · exact Or.inl (fast9 151003653668865 0 5 4 7 9 8 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) r4_7 r7_9 (r9_8 G) (r8_6 G r6_8) r6_11 (r11_10 G) (r10_0 G r0_10))
                                          · exact Or.inr (fast10 169767175750945 0 1 5 4 2 9 8 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) b2_9 (b9_8 G) (b8_3 G b3_8) b3_11 (b11_10 G) (b10_0 G b0_10))
                                      · exact Or.inr (fast10 129744959210785 0 1 5 4 2 10 11 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) b2_10 (b10_11 G) (b11_3 G b3_11) b3_7 (b7_6 G) (b6_0 G b0_6))
                                    · exact Or.inr (fast10 186334306124560 1 5 2 3 7 6 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_2 G b2_5) (b2_3 G) b3_7 (b7_6 G) b6_9 (b9_8 G) b8_10 (b10_11 G) (b11_1 G b1_11))
                            · exact Or.inr (fast10 186333987362320 1 5 6 7 3 2 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 b5_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_11 G) (b11_1 G b1_11))
                        · rcases e4 G with r0_6|b0_6
                          · rcases e8 G with r0_10|b0_10
                            · exact Or.inl (fast9 151003653668865 0 5 4 7 9 8 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) r4_7 r7_9 (r9_8 G) (r8_6 G r6_8) r6_11 (r11_10 G) (r10_0 G r0_10))
                            · exact Or.inr (fast10 169840190309665 0 1 5 3 2 4 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_3 G b3_5) (b3_2 G) b2_4 b4_9 (b9_8 G) b8_11 (b11_10 G) (b10_0 G b0_10))
                          · exact Or.inr (fast10 8068535713825 0 1 5 4 9 8 10 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_8 G) b8_10 (b10_3 G b3_10) b3_7 (b7_6 G) (b6_0 G b0_6))
                    · exact Or.inr (fast10 151075478086945 0 1 5 4 2 9 8 11 10 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) b2_9 (b9_8 G) b8_11 (b11_10 G) (b10_3 G b3_10) (b3_0 G b0_3))
              · exact Or.inr (fast10 57836036380705 0 1 11 10 3 5 4 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_3 G b3_10) b3_5 (b5_4 G) (b4_2 G b2_4) b2_9 (b9_8 G) (b8_0 G b0_8))
            · rcases e44 G with r5_8|b5_8
              · rcases e9 G with r0_11|b0_11
                · rcases e39 G with r4_9|b4_9
                  · rcases e18 G with r1_10|b1_10
                    · exact Or.inl (fast9 74320205709345 0 1 10 11 6 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_6 G r6_11) (r6_4 G r4_6) (r4_5 G) r5_8 (r8_9 G) (r9_0 G r0_9))
                    · rcases e43 G with r5_7|b5_7
                      · rcases e40 G with r4_10|b4_10
                        · exact Or.inl (fast9 167560434089985 0 5 7 6 8 9 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 r5_7 (r7_6 G) r6_8 (r8_9 G) (r9_4 G r4_9) r4_10 (r10_11 G) (r11_0 G r0_11))
                        · exact Or.inr (fast10 4834424227600 1 5 4 10 8 9 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_10 (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_7 (b7_6 G) (b6_1 G b1_6))
                      · exact Or.inr (fast10 186333704246800 1 6 7 5 3 2 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_7 G) (b7_5 G b5_7) (b5_3 G b3_5) (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_11 G) (b11_1 G b1_11))
                  · exact Or.inr (fast10 186333700441360 1 6 7 3 2 4 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_4 b4_9 (b9_8 G) b8_10 (b10_11 G) (b11_1 G b1_11))
                · exact Or.inr (fast10 186333985265185 0 1 6 7 3 2 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
              · exact Or.inr (fast10 185852671444240 1 6 7 3 2 4 5 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_4 (b4_5 G) b5_8 b8_10 (b10_11 G) (b11_1 G b1_11))
        · exact Or.inr (fast10 186333937227280 1 5 4 7 3 2 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_7 (b7_3 G b3_7) (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_11 G) (b11_1 G b1_11))
      · rcases e28 G with r3_4|b3_4
        · rcases e43 G with r5_7|b5_7
          · exact Or.inl (fast9 654568600065 0 2 3 4 5 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_4 (r4_5 G) r5_7 (r7_6 G) r6_8 (r8_9 G) (r9_0 G r0_9))
          · exact Or.inr (fast10 57610822780705 0 1 11 10 8 9 2 3 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_7 (b7_5 G b5_7) (b5_0 G b0_5))
        · exact Or.inr (fast10 57608407451425 0 1 11 10 8 9 2 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_4 (b4_5 G) (b5_0 G b0_5))

theorem b910_150 (r0_2 : G.red 0 2) (r4_6 : G.red 4 6) (b1_5 : G.blue 1 5) (b3_7 : G.blue 3 7) (b8_10 : G.blue 8 10) (b0_9 : G.blue 0 9) (r3_11 : G.red 3 11) (r6_10 : G.red 6 10) (r2_4 : G.red 2 4) (r4_7 : G.red 4 7) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e15 G with r1_7|b1_7
  · exact Or.inl (fast9 129743261567265 0 1 7 4 6 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_4 G r4_7) r4_6 r6_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
  · rcases e21 G with r2_5|b2_5
    · rcases e11 G with r1_3|b1_3
      · exact Or.inl (fast9 75866411841825 0 1 3 11 10 6 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_11 (r11_10 G) (r10_6 G r6_10) (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5) (r2_0 G r0_2))
      · rcases e51 G with r6_11|b6_11
        · rcases e18 G with r1_10|b1_10
          · exact Or.inl (fast9 73668982409505 0 1 10 11 6 7 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_4 G r4_7) (r4_5 G) (r5_2 G r2_5) (r2_0 G r0_2))
          · rcases e42 G with r5_6|b5_6
            · rcases e58 G with r9_10|b9_10
              · rcases e16 G with r1_8|b1_8
                · exact Or.inl (fast9 5785430460705 0 1 8 9 10 6 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) r9_10 (r10_6 G r6_10) (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5) (r2_0 G r0_2))
                · rcases e17 G with r1_9|b1_9
                  · exact Or.inl (fast9 4605908289825 0 1 9 10 6 7 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 r9_10 (r10_6 G r6_10) (r6_7 G) (r7_4 G r4_7) (r4_5 G) (r5_2 G r2_5) (r2_0 G r0_2))
                  · rcases e6 G with r0_8|b0_8
                    · exact Or.inl (fast9 113838196457985 0 2 4 5 6 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_4 (r4_5 G) r5_6 r6_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_0 G r0_8))
                    · rcases e32 G with r3_8|b3_8
                      · exact Or.inl (fast9 5787310629120 2 3 8 9 10 6 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_9 G) r9_10 (r10_6 G r6_10) (r6_7 G) (r7_4 G r4_7) (r4_5 G) (r5_2 G r2_5))
                      · rcases e44 G with r5_8|b5_8
                        · exact Or.inl (fast9 58716573999360 2 3 11 6 10 9 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_6 G r6_11) r6_10 (r10_9 G r9_10) (r9_8 G) (r8_5 G r5_8) (r5_4 G) (r4_2 G r2_4))
                        · rcases e49 G with r6_9|b6_9
                          · exact Or.inl (fast9 57520191709440 2 3 11 10 9 6 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_10 G) (r10_9 G r9_10) (r9_6 G r6_9) (r6_7 G) (r7_4 G r4_7) (r4_5 G) (r5_2 G r2_5))
                          · rcases e27 G with r2_11|b2_11
                            · rcases e2 G with r0_4|b0_4
                              · rcases e52 G with r7_8|b7_8
                                · exact Or.inl (fast9 76310832034305 0 2 3 11 10 9 8 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_7 G r7_8) (r7_4 G r4_7) (r4_0 G r0_4))
                                · rcases e55 G with r7_11|b7_11
                                  · rcases e24 G with r2_8|b2_8
                                    · exact Or.inl (fast9 111338563633665 0 2 8 9 10 11 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_8 (r8_9 G) r9_10 (r10_11 G) (r11_6 G r6_11) (r6_5 G r5_6) (r5_4 G) (r4_0 G r0_4))
                                    · rcases e38 G with r4_8|b4_8
                                      · exact Or.inl (fast9 58716574982400 2 3 11 6 10 9 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_6 G r6_11) r6_10 (r10_9 G r9_10) (r9_8 G) (r8_4 G r4_8) (r4_5 G) (r5_2 G r2_5))
                                      · exact Or.inr (fast10 710971520545 0 1 5 4 8 2 3 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_2 G b2_8) (b2_3 G) b3_7 (b7_6 G) b6_9 (b9_0 G b0_9))
                                  · rcases e24 G with r2_8|b2_8
                                    · exact Or.inl (fast9 111338563633665 0 2 8 9 10 11 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_8 (r8_9 G) r9_10 (r10_11 G) (r11_6 G r6_11) (r6_5 G r5_6) (r5_4 G) (r4_0 G r0_4))
                                    · exact Or.inr (fast10 130453340173345 0 1 3 2 8 10 11 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_8 b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) b6_9 (b9_0 G b0_9))
                              · rcases e24 G with r2_8|b2_8
                                · exact Or.inl (fast9 113839268102400 2 5 4 7 6 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_5 (r5_4 G) r4_7 (r7_6 G) r6_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_2 G r2_8))
                                · exact Or.inr (fast10 241937573665 0 1 9 6 7 3 2 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_6 G b6_9) (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_8 (b8_5 G b5_8) (b5_4 G) (b4_0 G b0_4))
                            · exact Or.inr (fast10 93061354911265 0 1 8 10 11 2 3 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 b8_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_7 (b7_6 G) b6_9 (b9_0 G b0_9))
              · rcases e38 G with r4_8|b4_8
                · rcases e17 G with r1_9|b1_9
                  · exact Or.inl (fast9 123368741636385 0 1 9 8 4 6 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_4 G r4_8) r4_6 r6_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                  · rcases e16 G with r1_8|b1_8
                    · exact Or.inl (fast9 123158293416225 0 1 8 4 5 6 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_4 G r4_8) (r4_5 G) r5_6 r6_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                    · rcases e25 G with r2_9|b2_9
                      · exact Or.inl (fast9 57827530318080 2 3 11 10 6 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_10 G) (r10_6 G r6_10) (r6_5 G r5_6) (r5_4 G) r4_8 (r8_9 G) (r9_2 G r2_9))
                      · rcases e4 G with r0_6|b0_6
                        · rcases e59 G with r9_11|b9_11
                          · exact Or.inl (fast9 70738271220225 0 2 3 11 9 8 4 5 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_9 G r9_11) (r9_8 G) (r8_4 G r4_8) (r4_5 G) r5_6 (r6_0 G r0_6))
                          · rcases e40 G with r4_10|b4_10
                            · rcases e19 G with r1_11|b1_11
                              · exact Or.inl (fast9 52778863379745 0 1 11 3 2 5 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) (r3_2 G) r2_5 (r5_4 G) r4_7 (r7_6 G) (r6_0 G r0_6))
                              · rcases e48 G with r6_8|b6_8
                                · rcases e33 G with r3_9|b3_9
                                  · exact Or.inl (fast9 148730573894145 0 2 3 9 8 4 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_9 (r9_8 G) (r8_4 G r4_8) r4_10 (r10_11 G) (r11_6 G r6_11) (r6_0 G r0_6))
                                  · rcases e43 G with r5_7|b5_7
                                    · exact Or.inl (fast9 75868608541185 0 2 3 11 10 4 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) r5_7 (r7_6 G) (r6_0 G r0_6))
                                    · rcases e12 G with r1_4|b1_4
                                      · exact Or.inl (fast9 131941550744865 0 1 4 5 2 3 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_11 (r11_10 G) (r10_6 G r6_10) (r6_0 G r0_6))
                                      · exact Or.inr (fast10 186333938210320 1 4 5 7 3 2 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_5 G) b5_7 (b7_3 G b3_7) (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_11 G) (b11_1 G b1_11))
                                · exact Or.inr (fast10 57885253994785 0 1 11 10 8 6 7 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_6 G b6_8) (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_9 (b9_0 G b0_9))
                            · rcases e3 G with r0_5|b0_5
                              · exact Or.inl (fast9 75868292002305 0 2 3 11 10 6 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_4 G r4_7) (r4_5 G) (r5_0 G r0_5))
                              · exact Or.inr (fast10 9239291053345 0 1 7 3 2 9 8 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_3 G b3_7) (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_4 G b4_10) (b4_5 G) (b5_0 G b0_5))
                        · rcases e57 G with r8_11|b8_11
                          · rcases e9 G with r0_11|b0_11
                            · rcases e53 G with r7_9|b7_9
                              · exact Or.inl (fast9 158846769365505 0 2 4 5 6 7 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_4 (r4_5 G) r5_6 (r6_7 G) r7_9 (r9_8 G) r8_11 (r11_0 G r0_11))
                              · rcases e33 G with r3_9|b3_9
                                · exact Or.inl (fast9 158626169106945 0 2 3 9 8 4 5 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) r5_6 r6_11 (r11_0 G r0_11))
                                · rcases e29 G with r3_5|b3_5
                                  · exact Or.inl (fast9 167127500009985 0 2 3 5 4 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_5 (r5_4 G) r4_7 (r7_6 G) r6_10 (r10_11 G) (r11_0 G r0_11))
                                  · rcases e41 G with r4_11|b4_11
                                    · rcases e12 G with r1_4|b1_4
                                      · exact Or.inl (fast9 129742460389665 0 1 4 5 6 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_6 r6_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                                      · rcases e54 G with r7_10|b7_10
                                        · rcases e24 G with r2_8|b2_8
                                          · exact Or.inl (fast9 167140637540865 0 2 8 4 5 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_8 (r8_4 G r4_8) (r4_5 G) r5_6 (r6_7 G) r7_10 (r10_11 G) (r11_0 G r0_11))
                                          · exact Or.inr (fast10 582408689185 0 1 4 5 3 2 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_0 G b0_6))
                                        · exact Or.inr (fast10 9279717463585 0 1 4 5 3 2 9 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_9 b9_10 (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
                                    · exact Or.inr (fast10 113802041700385 0 1 3 5 4 11 10 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_5 (b5_4 G) b4_11 (b11_10 G) (b10_9 G b9_10) (b9_7 G b7_9) (b7_6 G) (b6_0 G b0_6))
                            · exact Or.inr (fast10 186333700052545 0 6 7 1 3 2 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_6 (b6_7 G) (b7_1 G b1_7) b1_3 (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                          · exact Or.inr (fast10 76294087804705 0 1 8 11 10 9 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 b8_11 (b11_10 G) (b10_9 G b9_10) (b9_2 G b2_9) (b2_3 G) b3_7 (b7_6 G) (b6_0 G b0_6))
                · rcases e55 G with r7_11|b7_11
                  · rcases e14 G with r1_6|b1_6
                    · exact Or.inl (fast9 123146967812385 0 1 6 5 4 7 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_5 G r5_6) (r5_4 G) r4_7 r7_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                    · rcases e27 G with r2_11|b2_11
                      · rcases e24 G with r2_8|b2_8
                        · rcases e53 G with r7_9|b7_9
                          · exact Or.inl (fast9 53366920454400 2 3 11 6 5 4 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_6 G r6_11) (r6_5 G r5_6) (r5_4 G) r4_7 r7_9 (r9_8 G) (r8_2 G r2_8))
                          · rcases e33 G with r3_9|b3_9
                            · exact Or.inl (fast9 106142939377920 2 4 5 6 7 11 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_4 (r4_5 G) r5_6 (r6_7 G) r7_11 (r11_3 G r3_11) r3_9 (r9_8 G) (r8_2 G r2_8))
                            · rcases e9 G with r0_11|b0_11
                              · rcases e17 G with r1_9|b1_9
                                · exact Or.inl (fast9 158553154651425 0 1 9 8 2 4 5 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_2 G r2_8) r2_4 (r4_5 G) r5_6 r6_11 (r11_0 G r0_11))
                                · rcases e16 G with r1_8|b1_8
                                  · exact Or.inl (fast9 158344830845985 0 1 8 2 4 5 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) r2_4 (r4_5 G) r5_6 (r6_7 G) r7_11 (r11_0 G r0_11))
                                  · rcases e45 G with r5_9|b5_9
                                    · exact Or.inl (fast9 158619707769345 0 2 8 9 5 4 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_0 G r0_11))
                                    · rcases e12 G with r1_4|b1_4
                                      · exact Or.inl (fast9 123147001235745 0 1 4 5 6 7 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_6 (r6_7 G) r7_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                                      · rcases e29 G with r3_5|b3_5
                                        · exact Or.inl (fast9 167127500009985 0 2 3 5 4 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_5 (r5_4 G) r4_7 (r7_6 G) r6_10 (r10_11 G) (r11_0 G r0_11))
                                        · rcases e8 G with r0_10|b0_10
                                          · exact Or.inl (fast9 160529828382465 0 10 6 7 4 5 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_10 (r10_6 G r6_10) (r6_7 G) (r7_4 G r4_7) (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_11 (r11_0 G r0_11))
                                          · exact Or.inr (fast10 11649082150945 0 1 6 7 3 5 4 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) b3_5 (b5_4 G) b4_8 (b8_9 G) b9_10 (b10_0 G b0_10))
                              · rcases e46 G with r5_10|b5_10
                                · rcases e39 G with r4_9|b4_9
                                  · exact Or.inl (fast9 58862600659200 2 3 11 6 10 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_6 G r6_11) r6_10 (r10_5 G r5_10) (r5_4 G) r4_9 (r9_8 G) (r8_2 G r2_8))
                                  · rcases e4 G with r0_6|b0_6
                                    · exact Or.inl (fast9 75868607558145 0 2 3 11 10 5 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) r4_7 (r7_6 G) (r6_0 G r0_6))
                                    · exact Or.inr (fast10 186398130176065 0 6 7 1 5 4 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_6 (b6_7 G) (b7_1 G b1_7) b1_5 (b5_4 G) b4_8 (b8_9 G) b9_10 (b10_11 G) (b11_0 G b0_11))
                                · exact Or.inr (fast10 186187914883105 0 1 3 7 9 8 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_7 b7_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_10 (b10_11 G) (b11_0 G b0_11))
                        · rcases e9 G with r0_11|b0_11
                          · rcases e59 G with r9_11|b9_11
                            · rcases e16 G with r1_8|b1_8
                              · exact Or.inl (fast9 88248802543905 0 1 8 9 11 6 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) r9_11 (r11_6 G r6_11) (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5) (r2_0 G r0_2))
                              · rcases e17 G with r1_9|b1_9
                                · exact Or.inl (fast9 70576605956385 0 1 9 11 6 7 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 r9_11 (r11_6 G r6_11) (r6_7 G) (r7_4 G r4_7) (r4_5 G) (r5_2 G r2_5) (r2_0 G r0_2))
                                · rcases e6 G with r0_8|b0_8
                                  · exact Or.inl (fast9 123735411720705 0 2 4 5 6 7 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_4 (r4_5 G) r5_6 (r6_7 G) r7_11 (r11_9 G r9_11) (r9_8 G) (r8_0 G r0_8))
                                  · rcases e32 G with r3_8|b3_8
                                    · exact Or.inl (fast9 88250682712320 2 3 8 9 11 6 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_9 G) r9_11 (r11_6 G r6_11) (r6_7 G) (r7_4 G r4_7) (r4_5 G) (r5_2 G r2_5))
                                    · rcases e12 G with r1_4|b1_4
                                      · exact Or.inl (fast9 123147001235745 0 1 4 5 6 7 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_6 (r6_7 G) r7_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                                      · rcases e47 G with r5_11|b5_11
                                        · rcases e3 G with r0_5|b0_5
                                          · exact Or.inl (fast9 75868292002305 0 2 3 11 10 6 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_4 G r4_7) (r4_5 G) (r5_0 G r0_5))
                                          · exact Or.inr (fast10 727546296385 0 5 4 1 6 7 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) (b4_1 G b1_4) b1_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_8 (b8_9 G) (b9_0 G b0_9))
                                        · exact Or.inr (fast10 151341770355745 0 1 3 2 8 4 5 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_8 (b8_4 G b4_8) (b4_5 G) b5_11 (b11_10 G) (b10_9 G b9_10) (b9_0 G b0_9))
                            · exact Or.inr (fast10 167844151055905 0 1 6 7 3 2 8 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_8 b8_10 (b10_11 G) (b11_9 G b9_11) (b9_0 G b0_9))
                          · exact Or.inr (fast10 186398409774625 0 1 6 7 3 2 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_8 (b8_9 G) b9_10 (b10_11 G) (b11_0 G b0_11))
                      · exact Or.inr (fast10 132668368901665 0 1 6 7 3 2 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                  · rcases e3 G with r0_5|b0_5
                    · exact Or.inl (fast9 75868292002305 0 2 3 11 10 6 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_4 G r4_7) (r4_5 G) (r5_0 G r0_5))
                    · exact Or.inr (fast10 95074480893985 0 1 3 7 11 10 9 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_7 b7_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_0 G b0_5))
            · rcases e25 G with r2_9|b2_9
              · rcases e38 G with r4_8|b4_8
                · exact Or.inl (fast9 57829134639360 2 3 11 10 6 7 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_4 G r4_7) r4_8 (r8_9 G) (r9_2 G r2_9))
                · rcases e59 G with r9_11|b9_11
                  · rcases e9 G with r0_11|b0_11
                    · rcases e16 G with r1_8|b1_8
                      · exact Or.inl (fast9 167413648065825 0 1 8 9 2 4 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_2 G r2_9) r2_4 r4_6 r6_10 (r10_11 G) (r11_0 G r0_11))
                      · rcases e17 G with r1_9|b1_9
                        · exact Or.inl (fast9 167333654234145 0 1 9 2 4 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) r2_4 r4_7 (r7_6 G) r6_10 (r10_11 G) (r11_0 G r0_11))
                        · rcases e6 G with r0_8|b0_8
                          · exact Or.inl (fast9 130331940422145 0 2 4 7 6 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_4 r4_7 (r7_6 G) r6_10 (r10_11 G) (r11_9 G r9_11) (r9_8 G) (r8_0 G r0_8))
                          · rcases e34 G with r3_10|b3_10
                            · rcases e44 G with r5_8|b5_8
                              · exact Or.inl (fast9 167349228798465 0 2 9 8 5 4 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) r4_6 r6_10 (r10_11 G) (r11_0 G r0_11))
                              · rcases e27 G with r2_11|b2_11
                                · rcases e52 G with r7_8|b7_8
                                  · exact Or.inl (fast9 163309236007425 0 2 3 10 6 7 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_10 (r10_6 G r6_10) (r6_7 G) r7_8 (r8_9 G) r9_11 (r11_0 G r0_11))
                                  · rcases e47 G with r5_11|b5_11
                                    · exact Or.inl (fast9 162729424269825 0 2 3 10 6 7 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_10 (r10_6 G r6_10) (r6_7 G) (r7_4 G r4_7) (r4_5 G) r5_11 (r11_0 G r0_11))
                                    · exact Or.inr (fast10 132668408737825 0 1 3 7 6 5 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_7 (b7_6 G) (b6_5 G b5_6) b5_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                                · exact Or.inr (fast10 150677455136545 0 1 5 6 7 3 2 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))
                            · exact Or.inr (fast10 4025835077665 0 1 10 3 7 6 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_3 G b3_10) b3_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_8 (b8_9 G) (b9_0 G b0_9))
                    · exact Or.inr (fast10 185852989222945 0 1 3 7 6 5 4 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_8 b8_10 (b10_11 G) (b11_0 G b0_11))
                  · exact Or.inr (fast10 167843905011745 0 1 7 6 5 4 8 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_8 b8_10 (b10_11 G) (b11_9 G b9_11) (b9_0 G b0_9))
              · rcases e57 G with r8_11|b8_11
                · rcases e38 G with r4_8|b4_8
                  · rcases e17 G with r1_9|b1_9
                    · exact Or.inl (fast9 123368741636385 0 1 9 8 4 6 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_4 G r4_8) r4_6 r6_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                    · rcases e16 G with r1_8|b1_8
                      · exact Or.inl (fast9 129755341162785 0 1 8 4 6 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_4 G r4_8) r4_6 r6_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                      · rcases e19 G with r1_11|b1_11
                        · exact Or.inl (fast9 57176307992865 0 1 11 10 6 7 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_4 G r4_7) (r4_5 G) (r5_2 G r2_5) (r2_0 G r0_2))
                        · exact Or.inr (fast10 186333987362320 1 5 6 7 3 2 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 b5_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_11 G) (b11_1 G b1_11))
                  · rcases e59 G with r9_11|b9_11
                    · rcases e4 G with r0_6|b0_6
                      · rcases e16 G with r1_8|b1_8
                        · exact Or.inl (fast9 88248844576545 0 1 8 9 11 3 2 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) r9_11 (r11_3 G r3_11) (r3_2 G) r2_4 r4_6 (r6_0 G r0_6))
                        · exact Or.inr (fast10 702064920865 0 1 8 4 5 6 7 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_4 G b4_8) (b4_5 G) b5_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_9 (b9_0 G b0_9))
                      · exact Or.inr (fast10 436378830625 0 1 5 4 8 9 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_7 (b7_6 G) (b6_0 G b0_6))
                    · exact Or.inr (fast10 167843905011745 0 1 7 6 5 4 8 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_8 b8_10 (b10_11 G) (b11_9 G b9_11) (b9_0 G b0_9))
                · exact Or.inr (fast10 169841312945680 1 5 6 7 3 2 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 b5_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_9 (b9_8 G) b8_11 (b11_10 G) (b10_1 G b1_10))
        · rcases e39 G with r4_9|b4_9
          · rcases e24 G with r2_8|b2_8
            · exact Or.inl (fast9 57764710129920 2 3 11 10 6 7 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_4 G r4_7) r4_9 (r9_8 G) (r8_2 G r2_8))
            · rcases e47 G with r5_11|b5_11
              · rcases e18 G with r1_10|b1_10
                · exact Or.inl (fast9 126443910957345 0 1 10 6 4 5 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_6 G r6_10) (r6_4 G r4_6) (r4_5 G) r5_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                · exact Or.inr (fast10 74394823063585 0 1 10 11 6 7 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_8 (b8_9 G) (b9_0 G b0_9))
              · exact Or.inr (fast10 71096291325985 0 1 5 11 6 7 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_11 (b11_6 G b6_11) (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_8 (b8_9 G) (b9_0 G b0_9))
          · exact Or.inr (fast10 95138704072720 1 3 7 6 11 10 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 b3_7 (b7_6 G) b6_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_1 G b1_5))
    · rcases e47 G with r5_11|b5_11
      · rcases e55 G with r7_11|b7_11
        · rcases e40 G with r4_10|b4_10
          · rcases e14 G with r1_6|b1_6
            · exact Or.inl (fast9 123146433038625 0 1 6 7 4 5 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_4 G r4_7) (r4_5 G) r5_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
            · rcases e38 G with r4_8|b4_8
              · rcases e17 G with r1_9|b1_9
                · exact Or.inl (fast9 123368647264545 0 1 9 8 4 5 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) r5_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                · rcases e16 G with r1_8|b1_8
                  · exact Or.inl (fast9 123159882008865 0 1 8 4 6 7 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_4 G r4_8) r4_6 (r6_7 G) r7_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                  · rcases e25 G with r2_9|b2_9
                    · exact Or.inl (fast9 60027621024000 2 3 11 7 6 10 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_7 G r7_11) (r7_6 G) r6_10 (r10_4 G r4_10) r4_8 (r8_9 G) (r9_2 G r2_9))
                    · rcases e9 G with r0_11|b0_11
                      · rcases e33 G with r3_9|b3_9
                        · exact Or.inl (fast9 158628292473345 0 2 3 9 8 4 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_9 (r9_8 G) (r8_4 G r4_8) r4_6 (r6_7 G) r7_11 (r11_0 G r0_11))
                        · rcases e41 G with r4_11|b4_11
                          · rcases e18 G with r1_10|b1_10
                            · exact Or.inl (fast9 126445531990305 0 1 10 4 6 7 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_4 G r4_10) r4_6 (r6_7 G) r7_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                            · rcases e46 G with r5_10|b5_10
                              · rcases e2 G with r0_4|b0_4
                                · exact Or.inl (fast9 78066777403905 0 2 3 11 7 6 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_7 G r7_11) (r7_6 G) r6_10 (r10_5 G r5_10) (r5_4 G) (r4_0 G r0_4))
                                · exact Or.inr (fast10 727580824705 0 4 5 2 3 7 6 1 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_7 (b7_6 G) (b6_1 G b1_6) b1_8 (b8_9 G) (b9_0 G b0_9))
                              · exact Or.inr (fast10 9523073930785 0 1 6 7 3 2 5 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_5 b5_10 (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                          · exact Or.inr (fast10 93059064174625 0 1 8 10 11 4 5 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 b8_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_9 (b9_0 G b0_9))
                      · exact Or.inr (fast10 186333985265185 0 1 6 7 3 2 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
              · exact Or.inr (fast10 726981432865 0 1 6 7 3 2 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_5 (b5_4 G) b4_8 (b8_9 G) (b9_0 G b0_9))
          · exact Or.inr (fast10 9522754569505 0 1 7 3 2 5 4 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_3 G b3_7) (b3_2 G) b2_5 (b5_4 G) b4_10 (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
        · exact Or.inr (fast10 132668858586145 0 1 5 2 3 7 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_2 G b2_5) (b2_3 G) b3_7 b7_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
      · exact Or.inr (fast10 132668056421665 0 1 7 3 2 5 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_3 G b3_7) (b3_2 G) b2_5 b5_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))

theorem b910_151 (r0_2 : G.red 0 2) (r4_6 : G.red 4 6) (b1_5 : G.blue 1 5) (b3_7 : G.blue 3 7) (b8_10 : G.blue 8 10) (b0_9 : G.blue 0 9) (r3_11 : G.red 3 11) (r6_10 : G.red 6 10) (r2_4 : G.red 2 4) (b4_7 : G.blue 4 7) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e51 G with r6_11|b6_11
  · rcases e26 G with r2_10|b2_10
    · rcases e17 G with r1_9|b1_9
      · rcases e44 G with r5_8|b5_8
        · exact Or.inl (fast9 9019554400545 0 1 9 8 5 4 6 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) r4_6 r6_10 (r10_2 G r2_10) (r2_0 G r0_2))
        · rcases e45 G with r5_9|b5_9
          · exact Or.inl (fast9 123351565961505 0 1 9 5 4 6 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_5 G r5_9) (r5_4 G) r4_6 r6_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
          · rcases e48 G with r6_8|b6_8
            · exact Or.inl (fast9 129965794298145 0 1 9 8 6 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_6 G r6_8) r6_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
            · rcases e19 G with r1_11|b1_11
              · rcases e52 G with r7_8|b7_8
                · exact Or.inl (fast9 123370083485985 0 1 9 8 7 6 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) r6_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                · rcases e38 G with r4_8|b4_8
                  · exact Or.inl (fast9 123368741636385 0 1 9 8 4 6 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_4 G r4_8) r4_6 r6_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                  · rcases e25 G with r2_9|b2_9
                    · rcases e3 G with r0_5|b0_5
                      · exact Or.inl (fast9 105759402120225 0 1 9 2 3 11 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) (r2_3 G) r3_11 (r11_6 G r6_11) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                      · rcases e9 G with r0_11|b0_11
                        · rcases e53 G with r7_9|b7_9
                          · exact Or.inl (fast9 158536990885665 0 1 9 7 6 4 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_7 G r7_9) (r7_6 G) (r6_4 G r4_6) (r4_2 G r2_4) (r2_3 G) r3_11 (r11_0 G r0_11))
                          · rcases e29 G with r3_5|b3_5
                            · exact Or.inl (fast9 158535973819425 0 1 9 2 3 5 4 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) (r2_3 G) r3_5 (r5_4 G) r4_6 r6_11 (r11_0 G r0_11))
                            · rcases e55 G with r7_11|b7_11
                              · rcases e18 G with r1_10|b1_10
                                · rcases e43 G with r5_7|b5_7
                                  · exact Or.inl (fast9 158537852716065 0 1 9 2 4 5 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) r2_4 (r4_5 G) r5_7 (r7_6 G) r6_11 (r11_0 G r0_11))
                                  · rcases e8 G with r0_10|b0_10
                                    · exact Or.inl (fast9 115656892634145 0 1 9 2 3 11 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) (r2_3 G) r3_11 (r11_7 G r7_11) (r7_6 G) r6_10 (r10_0 G r0_10))
                                    · rcases e27 G with r2_11|b2_11
                                      · rcases e57 G with r8_11|b8_11
                                        · exact Or.inl (fast9 88185997101345 0 1 9 8 11 7 6 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_11 (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) (r4_2 G r2_4) (r2_0 G r0_2))
                                        · rcases e21 G with r2_5|b2_5
                                          · exact Or.inl (fast9 158538103391265 0 1 9 2 5 4 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) r2_5 (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_0 G r0_11))
                                          · exact Or.inr (fast10 169360881636385 0 1 5 2 3 7 6 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_2 G b2_5) (b2_3 G) b3_7 (b7_6 G) b6_8 b8_11 (b11_10 G) (b10_0 G b0_10))
                                      · exact Or.inr (fast10 169347879565345 0 1 5 4 8 7 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_7 G b7_8) (b7_3 G b3_7) (b3_2 G) b2_11 (b11_10 G) (b10_0 G b0_10))
                                · rcases e27 G with r2_11|b2_11
                                  · rcases e57 G with r8_11|b8_11
                                    · exact Or.inl (fast9 88185997101345 0 1 9 8 11 7 6 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_11 (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) (r4_2 G r2_4) (r2_0 G r0_2))
                                    · exact Or.inr (fast10 74377938337825 0 1 10 11 8 6 7 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_8 G b8_11) (b8_6 G b6_8) (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_9 (b9_0 G b0_9))
                                  · exact Or.inr (fast10 74356897637665 0 1 10 11 2 3 5 4 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_5 (b5_4 G) b4_7 b7_9 (b9_0 G b0_9))
                              · rcases e10 G with r1_2|b1_2
                                · rcases e1 G with r0_3|b0_3
                                  · rcases e43 G with r5_7|b5_7
                                    · exact Or.inl (fast9 167127500981025 0 1 2 4 5 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_4 (r4_5 G) r5_7 (r7_6 G) r6_10 (r10_11 G) (r11_0 G r0_11))
                                    · rcases e21 G with r2_5|b2_5
                                      · exact Or.inl (fast9 148434174972705 0 1 2 5 4 6 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_5 (r5_4 G) r4_6 r6_10 (r10_11 G) (r11_3 G r3_11) (r3_0 G r0_3))
                                      · exact Or.inr (fast10 132668858586145 0 1 5 2 3 7 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_2 G b2_5) (b2_3 G) b3_7 b7_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                                  · rcases e27 G with r2_11|b2_11
                                    · rcases e21 G with r2_5|b2_5
                                      · exact Or.inl (fast9 167332048929825 0 1 9 2 5 4 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) r2_5 (r5_4 G) r4_6 r6_10 (r10_11 G) (r11_0 G r0_11))
                                      · exact Or.inr (fast10 132668858586145 0 1 5 2 3 7 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_2 G b2_5) (b2_3 G) b3_7 b7_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                                    · exact Or.inr (fast10 106280982168865 0 1 5 3 2 11 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_3 G b3_5) (b3_2 G) b2_11 (b11_7 G b7_11) (b7_6 G) b6_8 (b8_9 G) (b9_0 G b0_9))
                                · exact Or.inr (fast10 727868392225 0 1 2 3 5 4 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 (b5_4 G) b4_7 (b7_6 G) b6_8 (b8_9 G) (b9_0 G b0_9))
                        · rcases e21 G with r2_5|b2_5
                          · rcases e11 G with r1_3|b1_3
                            · exact Or.inl (fast9 75866411841825 0 1 3 11 10 6 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_11 (r11_10 G) (r10_6 G r6_10) (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5) (r2_0 G r0_2))
                            · exact Or.inr (fast10 186333941542945 0 1 3 7 4 5 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_7 (b7_4 G b4_7) (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                          · exact Or.inr (fast10 185853556053025 0 1 5 2 3 7 6 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_2 G b2_5) (b2_3 G) b3_7 (b7_6 G) b6_8 b8_10 (b10_11 G) (b11_0 G b0_11))
                    · exact Or.inr (fast10 710652758305 0 1 5 4 8 6 7 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_6 G b6_8) (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_9 (b9_0 G b0_9))
              · exact Or.inr (fast10 57885263921185 0 1 11 10 8 6 7 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_6 G b6_8) (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_9 (b9_0 G b0_9))
      · rcases e47 G with r5_11|b5_11
        · rcases e15 G with r1_7|b1_7
          · exact Or.inl (fast9 123146181380385 0 1 7 6 4 5 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
          · rcases e16 G with r1_8|b1_8
            · rcases e53 G with r7_9|b7_9
              · exact Or.inl (fast9 123434507995425 0 1 8 9 7 6 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) r6_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
              · rcases e52 G with r7_8|b7_8
                · exact Or.inl (fast9 129756414642465 0 1 8 7 6 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_7 G r7_8) (r7_6 G) r6_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                · rcases e49 G with r6_9|b6_9
                  · exact Or.inl (fast9 130030218807585 0 1 8 9 6 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_6 G r6_9) r6_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                  · rcases e9 G with r0_11|b0_11
                    · rcases e45 G with r5_9|b5_9
                      · exact Or.inl (fast9 158617442879265 0 1 8 9 5 4 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_11 (r11_0 G r0_11))
                      · rcases e39 G with r4_9|b4_9
                        · exact Or.inl (fast9 123433071773985 0 1 8 9 4 5 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) r5_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                        · rcases e27 G with r2_11|b2_11
                          · rcases e34 G with r3_10|b3_10
                            · rcases e44 G with r5_8|b5_8
                              · exact Or.inl (fast9 167138656876065 0 1 8 5 4 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_5 G r5_8) (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_10 (r10_11 G) (r11_0 G r0_11))
                              · rcases e19 G with r1_11|b1_11
                                · exact Or.inl (fast9 60473244748065 0 1 11 5 4 6 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_5 G r5_11) (r5_4 G) r4_6 r6_10 (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
                                · exact Or.inr (fast10 57885579477025 0 1 11 10 8 5 4 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_5 G b5_8) (b5_4 G) b4_7 (b7_6 G) b6_9 (b9_0 G b0_9))
                            · rcases e4 G with r0_6|b0_6
                              · rcases e21 G with r2_5|b2_5
                                · rcases e58 G with r9_10|b9_10
                                  · exact Or.inl (fast9 146522960328225 0 1 8 9 10 2 3 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) r9_10 (r10_2 G r2_10) (r2_3 G) r3_11 (r11_6 G r6_11) (r6_0 G r0_6))
                                  · rcases e57 G with r8_11|b8_11
                                    · exact Or.inl (fast9 70381787960865 0 1 8 11 3 2 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_11 (r11_3 G r3_11) (r3_2 G) r2_5 (r5_4 G) r4_6 (r6_0 G r0_6))
                                    · exact Or.inr (fast10 149161264832545 0 1 5 4 7 3 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_7 (b7_3 G b3_7) b3_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
                                · exact Or.inr (fast10 9522753336865 0 1 7 4 5 2 3 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_4 G b4_7) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_10 (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                              · exact Or.inr (fast10 8068535713825 0 1 5 4 9 8 10 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_8 G) b8_10 (b10_3 G b3_10) b3_7 (b7_6 G) (b6_0 G b0_6))
                          · exact Or.inr (fast10 132668320863760 1 5 4 7 3 2 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_7 (b7_3 G b3_7) (b3_2 G) b2_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_1 G b1_9))
                    · exact Or.inr (fast10 186334307418145 0 1 5 4 7 6 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_7 (b7_6 G) b6_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
            · rcases e27 G with r2_11|b2_11
              · rcases e6 G with r0_8|b0_8
                · rcases e53 G with r7_9|b7_9
                  · exact Or.inl (fast9 76456692560385 0 2 3 11 10 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) r7_9 (r9_8 G) (r8_0 G r0_8))
                  · rcases e45 G with r5_9|b5_9
                    · exact Or.inl (fast9 70957246329345 0 2 3 11 6 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_6 G r6_11) (r6_4 G r4_6) (r4_5 G) r5_9 (r9_8 G) (r8_0 G r0_8))
                    · rcases e49 G with r6_9|b6_9
                      · exact Or.inl (fast9 70957277786625 0 2 3 11 5 4 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_5 G r5_11) (r5_4 G) r4_6 r6_9 (r9_8 G) (r8_0 G r0_8))
                      · rcases e34 G with r3_10|b3_10
                        · rcases e52 G with r7_8|b7_8
                          · exact Or.inl (fast9 70409669456385 0 2 3 11 5 4 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_5 G r5_11) (r5_4 G) r4_6 (r6_7 G) r7_8 (r8_0 G r0_8))
                          · rcases e19 G with r1_11|b1_11
                            · exact Or.inl (fast9 60473244748065 0 1 11 5 4 6 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_5 G r5_11) (r5_4 G) r4_6 r6_10 (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
                            · rcases e4 G with r0_6|b0_6
                              · rcases e25 G with r2_9|b2_9
                                · exact Or.inl (fast9 88549378713345 0 6 4 5 11 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_4 G r4_6) (r4_5 G) r5_11 (r11_3 G r3_11) (r3_2 G) r2_9 (r9_8 G) (r8_0 G r0_8))
                                · exact Or.inr (fast10 186333937227280 1 5 4 7 3 2 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_7 (b7_3 G b3_7) (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_11 G) (b11_1 G b1_11))
                              · exact Or.inr (fast10 57610987896865 0 1 11 10 8 9 5 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_7 (b7_6 G) (b6_0 G b0_6))
                        · rcases e10 G with r1_2|b1_2
                          · rcases e23 G with r2_7|b2_7
                            · rcases e9 G with r0_11|b0_11
                              · rcases e39 G with r4_9|b4_9
                                · exact Or.inl (fast9 88549347509025 0 1 2 3 11 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_11 (r11_5 G r5_11) (r5_4 G) r4_9 (r9_8 G) (r8_0 G r0_8))
                                · rcases e44 G with r5_8|b5_8
                                  · exact Or.inl (fast9 87999694455585 0 1 2 3 11 6 4 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_11 (r11_6 G r6_11) (r6_4 G r4_6) (r4_5 G) r5_8 (r8_0 G r0_8))
                                  · rcases e19 G with r1_11|b1_11
                                    · rcases e1 G with r0_3|b0_3
                                      · exact Or.inl (fast9 140738653754145 0 1 2 7 6 4 5 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_11 (r11_3 G r3_11) (r3_0 G r0_3))
                                      · exact Or.inr (fast10 10412447014945 0 1 5 4 7 6 9 8 10 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_7 (b7_6 G) b6_9 (b9_8 G) b8_10 (b10_3 G b3_10) (b3_0 G b0_3))
                                    · exact Or.inr (fast10 57902073597985 0 1 11 10 3 7 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_3 G b3_10) b3_7 (b7_4 G b4_7) (b4_5 G) b5_8 (b8_9 G) (b9_0 G b0_9))
                              · exact Or.inr (fast10 186334307418145 0 1 5 4 7 6 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_7 (b7_6 G) b6_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                            · exact Or.inr (fast10 9523288110625 0 1 5 4 7 2 3 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_7 (b7_2 G b2_7) (b2_3 G) b3_10 (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                          · exact Or.inr (fast10 4834114220560 1 2 3 10 8 9 6 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_10 (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_4 G b4_7) (b4_5 G) (b5_1 G b1_5))
                · rcases e34 G with r3_10|b3_10
                  · rcases e5 G with r0_7|b0_7
                    · exact Or.inl (fast9 92361533633025 0 2 3 10 11 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) r4_6 (r6_7 G) (r7_0 G r0_7))
                    · rcases e25 G with r2_9|b2_9
                      · rcases e52 G with r7_8|b7_8
                        · exact Or.inl (fast9 53431377404160 2 3 11 5 4 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_5 G r5_11) (r5_4 G) r4_6 (r6_7 G) r7_8 (r8_9 G) (r9_2 G r2_9))
                        · rcases e53 G with r7_9|b7_9
                          · exact Or.inl (fast9 74288024920320 2 3 10 11 5 4 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) r4_6 (r6_7 G) r7_9 (r9_2 G r2_9))
                          · rcases e48 G with r6_8|b6_8
                            · exact Or.inl (fast9 74320237175040 2 3 10 11 5 4 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) r4_6 r6_8 (r8_9 G) (r9_2 G r2_9))
                            · rcases e19 G with r1_11|b1_11
                              · exact Or.inl (fast9 60473244748065 0 1 11 5 4 6 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_5 G r5_11) (r5_4 G) r4_6 r6_10 (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
                              · rcases e4 G with r0_6|b0_6
                                · rcases e29 G with r3_5|b3_5
                                  · rcases e12 G with r1_4|b1_4
                                    · exact Or.inl (fast9 131941552837665 0 1 4 2 3 5 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) (r2_3 G) r3_5 r5_11 (r11_10 G) (r10_6 G r6_10) (r6_0 G r0_6))
                                    · rcases e10 G with r1_2|b1_2
                                      · exact Or.inl (fast9 111050833281825 0 1 2 3 10 11 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) r4_6 (r6_0 G r0_6))
                                      · rcases e45 G with r5_9|b5_9
                                        · rcases e57 G with r8_11|b8_11
                                          · exact Or.inl (fast9 132310917722625 0 2 3 5 9 8 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_5 r5_9 (r9_8 G) r8_11 (r11_10 G) (r10_6 G r6_10) (r6_0 G r0_6))
                                          · rcases e58 G with r9_10|b9_10
                                            · exact Or.inl (fast9 76278778049025 0 2 3 11 10 9 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_10 G) (r10_9 G r9_10) (r9_5 G r5_9) (r5_4 G) r4_6 (r6_0 G r0_6))
                                            · exact Or.inr (fast10 151351795401505 0 1 2 3 7 6 8 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 (b7_6 G) b6_8 b8_11 (b11_10 G) (b10_9 G b9_10) (b9_0 G b0_9))
                                        · exact Or.inr (fast10 57885263921185 0 1 11 10 8 6 7 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_6 G b6_8) (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_9 (b9_0 G b0_9))
                                  · rcases e10 G with r1_2|b1_2
                                    · exact Or.inl (fast9 111050833281825 0 1 2 3 10 11 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) r4_6 (r6_0 G r0_6))
                                    · exact Or.inr (fast10 727868392225 0 1 2 3 5 4 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 (b5_4 G) b4_7 (b7_6 G) b6_8 (b8_9 G) (b9_0 G b0_9))
                                · exact Or.inr (fast10 132668089172065 0 6 7 4 5 1 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) (b5_1 G b1_5) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                      · rcases e19 G with r1_11|b1_11
                        · exact Or.inl (fast9 60473244748065 0 1 11 5 4 6 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_5 G r5_11) (r5_4 G) r4_6 r6_10 (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
                        · exact Or.inr (fast10 186333937227280 1 5 4 7 3 2 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_7 (b7_3 G b3_7) (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_11 G) (b11_1 G b1_11))
                  · rcases e57 G with r8_11|b8_11
                    · rcases e45 G with r5_9|b5_9
                      · exact Or.inl (fast9 63033081012480 2 3 11 8 9 5 4 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_8 G r8_11) (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_6 r6_10 (r10_2 G r2_10))
                      · rcases e19 G with r1_11|b1_11
                        · rcases e30 G with r3_6|b3_6
                          · rcases e53 G with r7_9|b7_9
                            · exact Or.inl (fast9 53139063474465 0 1 11 8 9 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_8 G r8_11) (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_3 G r3_6) (r3_2 G) (r2_0 G r0_2))
                            · rcases e23 G with r2_7|b2_7
                              · rcases e3 G with r0_5|b0_5
                                · exact Or.inl (fast9 52778296165665 0 1 11 3 2 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) (r3_2 G) r2_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                                · rcases e59 G with r9_11|b9_11
                                  · rcases e44 G with r5_8|b5_8
                                    · exact Or.inl (fast9 52793861114145 0 1 11 8 5 4 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_8 G r8_11) (r8_5 G r5_8) (r5_4 G) r4_6 (r6_3 G r3_6) (r3_2 G) (r2_0 G r0_2))
                                    · rcases e52 G with r7_8|b7_8
                                      · exact Or.inl (fast9 53074638965025 0 1 11 9 8 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_9 G r9_11) (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_3 G r3_6) (r3_2 G) (r2_0 G r0_2))
                                      · rcases e41 G with r4_11|b4_11
                                        · rcases e21 G with r2_5|b2_5
                                          · rcases e5 G with r0_7|b0_7
                                            · exact Or.inl (fast9 52779115037985 0 1 11 3 2 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) (r3_2 G) r2_5 (r5_4 G) r4_6 (r6_7 G) (r7_0 G r0_7))
                                            · rcases e28 G with r3_4|b3_4
                                              · exact Or.inl (fast9 52778827606305 0 1 11 5 4 3 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_5 G r5_11) (r5_4 G) (r4_3 G r3_4) r3_6 (r6_7 G) (r7_2 G r2_7) (r2_0 G r0_2))
                                              · rcases e22 G with r2_6|b2_6
                                                · rcases e55 G with r7_11|b7_11
                                                  · rcases e49 G with r6_9|b6_9
                                                    · exact Or.inl (fast9 53137444899105 0 1 11 8 9 6 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_8 G r8_11) (r8_9 G) (r9_6 G r6_9) (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5) (r2_0 G r0_2))
                                                    · exact Or.inr (fast10 7179729129505 0 1 5 4 3 10 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) b3_10 (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
                                                  · exact Or.inr (fast10 132668858847265 0 1 5 4 3 7 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) b3_7 b7_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                                                · exact Or.inr (fast10 728117827105 0 1 5 4 3 2 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_6 (b6_7 G) b7_8 (b8_9 G) (b9_0 G b0_9))
                                          · exact Or.inr (fast10 9522753336865 0 1 7 4 5 2 3 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_4 G b4_7) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_10 (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                                        · exact Or.inr (fast10 95286000381985 0 1 5 4 11 10 3 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_10 G) (b10_3 G b3_10) b3_7 b7_8 (b8_9 G) (b9_0 G b0_9))
                                  · exact Or.inr (fast10 149096840323105 0 1 5 4 7 3 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_7 (b7_3 G b3_7) b3_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_0 G b0_8))
                              · exact Or.inr (fast10 9523288110625 0 1 5 4 7 2 3 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_7 (b7_2 G b2_7) (b2_3 G) b3_10 (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                          · exact Or.inr (fast10 9523388772385 0 1 5 4 7 6 3 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_7 (b7_6 G) (b6_3 G b3_6) b3_10 (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                        · exact Or.inr (fast10 57837649088545 0 1 11 10 3 7 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_3 G b3_10) b3_7 (b7_4 G b4_7) (b4_5 G) b5_9 (b9_8 G) (b8_0 G b0_8))
                    · exact Or.inr (fast10 149161264832545 0 1 5 4 7 3 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_7 (b7_3 G b3_7) b3_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
              · exact Or.inr (fast10 132668320863760 1 5 4 7 3 2 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_7 (b7_3 G b3_7) (b3_2 G) b2_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_1 G b1_9))
        · rcases e14 G with r1_6|b1_6
          · rcases e1 G with r0_3|b0_3
            · rcases e43 G with r5_7|b5_7
              · exact Or.inl (fast9 148435517018625 0 2 4 5 7 6 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_4 (r4_5 G) r5_7 (r7_6 G) r6_10 (r10_11 G) (r11_3 G r3_11) (r3_0 G r0_3))
              · rcases e10 G with r1_2|b1_2
                · rcases e29 G with r3_5|b3_5
                  · exact Or.inl (fast9 92359086281505 0 1 2 10 11 6 4 5 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_10 (r10_11 G) (r11_6 G r6_11) (r6_4 G r4_6) (r4_5 G) (r5_3 G r3_5) (r3_0 G r0_3))
                  · rcases e24 G with r2_8|b2_8
                    · rcases e45 G with r5_9|b5_9
                      · exact Or.inl (fast9 442437507105 0 1 6 4 5 9 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) r5_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) (r3_0 G r0_3))
                      · rcases e53 G with r7_9|b7_9
                        · exact Or.inl (fast9 141099993699105 0 1 2 8 9 7 6 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) r6_11 (r11_3 G r3_11) (r3_0 G r0_3))
                        · rcases e3 G with r0_5|b0_5
                          · exact Or.inl (fast9 94558127407905 0 1 2 3 11 10 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_11 (r11_10 G) (r10_6 G r6_10) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                          · rcases e27 G with r2_11|b2_11
                            · rcases e46 G with r5_10|b5_10
                              · exact Or.inl (fast9 129742427953185 0 1 6 4 5 10 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) r5_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) (r3_0 G r0_3))
                              · rcases e48 G with r6_8|b6_8
                                · rcases e33 G with r3_9|b3_9
                                  · exact Or.inl (fast9 92938898019105 0 1 2 10 11 6 8 9 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_10 (r10_11 G) (r11_6 G r6_11) r6_8 (r8_9 G) (r9_3 G r3_9) (r3_0 G r0_3))
                                  · rcases e19 G with r1_11|b1_11
                                    · rcases e58 G with r9_10|b9_10
                                      · exact Or.inl (fast9 130103199701025 0 1 6 8 9 10 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_8 (r8_9 G) r9_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) (r3_0 G r0_3))
                                      · rcases e44 G with r5_8|b5_8
                                        · exact Or.inl (fast9 52806696671265 0 1 11 6 4 5 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_6 G r6_11) (r6_4 G r4_6) (r4_5 G) r5_8 (r8_2 G r2_8) (r2_3 G) (r3_0 G r0_3))
                                        · rcases e39 G with r4_9|b4_9
                                          · exact Or.inl (fast9 53219007240225 0 1 11 6 4 9 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_6 G r6_11) (r6_4 G r4_6) r4_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) (r3_0 G r0_3))
                                          · rcases e55 G with r7_11|b7_11
                                            · rcases e25 G with r2_9|b2_9
                                              · exact Or.inl (fast9 141035820847905 0 1 2 9 8 6 7 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) r7_11 (r11_3 G r3_11) (r3_0 G r0_3))
                                              · rcases e8 G with r0_10|b0_10
                                                · rcases e15 G with r1_7|b1_7
                                                  · exact Or.inl (fast9 150633965778465 0 1 7 6 4 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_2 G r2_4) (r2_3 G) r3_11 (r11_10 G) (r10_0 G r0_10))
                                                  · exact Or.inr (fast10 167568964863265 0 1 7 3 2 9 8 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_3 G b3_7) (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_11 G) (b11_5 G b5_11) (b5_0 G b0_5))
                                                · exact Or.inr (fast10 11584872408865 0 1 5 4 7 3 2 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_7 (b7_3 G b3_7) (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_0 G b0_10))
                                            · rcases e22 G with r2_6|b2_6
                                              · rcases e21 G with r2_5|b2_5
                                                · exact Or.inl (fast9 148434174972705 0 1 2 5 4 6 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_5 (r5_4 G) r4_6 r6_10 (r10_11 G) (r11_3 G r3_11) (r3_0 G r0_3))
                                                · exact Or.inr (fast10 132668858586145 0 1 5 2 3 7 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_2 G b2_5) (b2_3 G) b3_7 b7_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                                              · exact Or.inr (fast10 151322270647585 0 1 5 3 2 6 7 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_3 G b3_5) (b3_2 G) b2_6 (b6_7 G) b7_11 (b11_10 G) (b10_9 G b9_10) (b9_0 G b0_9))
                                    · exact Or.inr (fast10 57610554929185 0 1 11 10 8 9 3 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_3 G b3_9) b3_7 (b7_4 G b4_7) (b4_5 G) (b5_0 G b0_5))
                                · rcases e59 G with r9_11|b9_11
                                  · exact Or.inl (fast9 92801408735265 0 1 6 10 11 9 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_10 (r10_11 G) (r11_9 G r9_11) (r9_8 G) (r8_2 G r2_8) (r2_3 G) (r3_0 G r0_3))
                                  · exact Or.inr (fast10 167844473208865 0 1 5 4 7 6 8 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_7 (b7_6 G) b6_8 b8_10 (b10_11 G) (b11_9 G b9_11) (b9_0 G b0_9))
                            · exact Or.inr (fast10 132668321715745 0 1 5 7 3 2 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_7 (b7_3 G b3_7) (b3_2 G) b2_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                    · rcases e54 G with r7_10|b7_10
                      · exact Or.inl (fast9 148435764548385 0 1 2 4 6 7 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_4 r4_6 (r6_7 G) r7_10 (r10_11 G) (r11_3 G r3_11) (r3_0 G r0_3))
                      · exact Or.inr (fast10 76593765578785 0 1 5 11 10 7 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_11 (b11_10 G) (b10_7 G b7_10) (b7_3 G b3_7) (b3_2 G) b2_8 (b8_9 G) (b9_0 G b0_9))
                · exact Or.inr (fast10 132668593292065 0 1 2 3 7 5 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 (b7_5 G b5_7) b5_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
            · exact Or.inr (fast10 111276436529185 0 1 9 8 10 11 5 4 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_7 (b7_3 G b3_7) (b3_0 G b0_3))
          · exact Or.inr (fast10 132668375498785 0 1 6 7 4 5 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
    · exact Or.inr (fast10 9523288106785 0 1 5 4 7 3 2 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_7 (b7_3 G b3_7) (b3_2 G) b2_10 (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
  · exact Or.inr (fast10 132668691054625 0 1 5 4 7 6 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_7 (b7_6 G) b6_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))

theorem b910_152 (r0_2 : G.red 0 2) (r4_6 : G.red 4 6) (b1_5 : G.blue 1 5) (b3_7 : G.blue 3 7) (b8_10 : G.blue 8 10) (b0_9 : G.blue 0 9) (r3_11 : G.red 3 11) (r6_10 : G.red 6 10) (b2_4 : G.blue 2 4) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e54 G with r7_10|b7_10
  · rcases e48 G with r6_8|b6_8
    · rcases e17 G with r1_9|b1_9
      · exact Or.inl (fast9 129965794298145 0 1 9 8 6 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_6 G r6_8) r6_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
      · rcases e47 G with r5_11|b5_11
        · rcases e4 G with r0_6|b0_6
          · rcases e16 G with r1_8|b1_8
            · exact Or.inl (fast9 123158260975905 0 1 8 6 4 5 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_6 G r6_8) (r6_4 G r4_6) (r4_5 G) r5_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
            · rcases e12 G with r1_4|b1_4
              · exact Or.inl (fast9 129743781595425 0 1 4 6 7 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) r7_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
              · rcases e55 G with r7_11|b7_11
                · rcases e25 G with r2_9|b2_9
                  · rcases e44 G with r5_8|b5_8
                    · exact Or.inl (fast9 113475339682305 0 2 9 8 5 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_9 (r9_8 G) (r8_5 G r5_8) r5_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_0 G r0_6))
                    · rcases e15 G with r1_7|b1_7
                      · exact Or.inl (fast9 123146181380385 0 1 7 6 4 5 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                      · rcases e46 G with r5_10|b5_10
                        · exact Or.inl (fast9 58928683557120 2 3 11 5 10 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_5 G r5_11) r5_10 (r10_7 G r7_10) (r7_6 G) r6_8 (r8_9 G) (r9_2 G r2_9))
                        · exact Or.inr (fast10 9522755552545 0 1 7 3 2 4 5 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_3 G b3_7) (b3_2 G) b2_4 (b4_5 G) b5_10 (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                  · rcases e51 G with r6_11|b6_11
                    · rcases e15 G with r1_7|b1_7
                      · exact Or.inl (fast9 123146181380385 0 1 7 6 4 5 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                      · rcases e46 G with r5_10|b5_10
                        · rcases e41 G with r4_11|b4_11
                          · exact Or.inl (fast9 78067630682625 0 2 3 11 4 5 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_4 G r4_11) (r4_5 G) r5_10 (r10_7 G r7_10) (r7_6 G) (r6_0 G r0_6))
                          · exact Or.inr (fast10 132668050523425 0 1 7 3 2 4 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_3 G b3_7) (b3_2 G) b2_4 b4_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                        · exact Or.inr (fast10 9522755552545 0 1 7 3 2 4 5 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_3 G b3_7) (b3_2 G) b2_4 (b4_5 G) b5_10 (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                    · exact Or.inr (fast10 93061036149025 0 1 8 10 11 6 7 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 b8_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_9 (b9_0 G b0_9))
                · exact Or.inr (fast10 132668855637025 0 1 4 2 3 7 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_2 G b2_4) (b2_3 G) b3_7 b7_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
          · rcases e16 G with r1_8|b1_8
            · exact Or.inl (fast9 123158260975905 0 1 8 6 4 5 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_6 G r6_8) (r6_4 G r4_6) (r4_5 G) r5_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
            · exact Or.inr (fast10 726696084865 0 6 7 3 2 4 5 1 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_4 (b4_5 G) (b5_1 G b1_5) b1_8 (b8_9 G) (b9_0 G b0_9))
        · rcases e15 G with r1_7|b1_7
          · rcases e1 G with r0_3|b0_3
            · rcases e49 G with r6_9|b6_9
              · rcases e21 G with r2_5|b2_5
                · exact Or.inl (fast9 4398943475745 0 1 7 10 6 4 5 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_10 (r10_6 G r6_10) (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5) (r2_3 G) (r3_0 G r0_3))
                · rcases e55 G with r7_11|b7_11
                  · rcases e14 G with r1_6|b1_6
                    · rcases e24 G with r2_8|b2_8
                      · exact Or.inl (fast9 4841317373985 0 1 7 10 6 9 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_10 (r10_6 G r6_10) r6_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) (r3_0 G r0_3))
                      · rcases e25 G with r2_9|b2_9
                        · exact Or.inl (fast9 4905741883425 0 1 7 10 6 8 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_10 (r10_6 G r6_10) r6_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) (r3_0 G r0_3))
                        · rcases e5 G with r0_7|b0_7
                          · rcases e32 G with r3_8|b3_8
                            · exact Or.inl (fast9 132240214351905 0 1 6 9 8 3 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_9 (r9_8 G) (r8_3 G r3_8) r3_11 (r11_10 G) (r10_7 G r7_10) (r7_0 G r0_7))
                            · rcases e12 G with r1_4|b1_4
                              · exact Or.inl (fast9 129743781595425 0 1 4 6 7 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) r7_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                              · exact Or.inr (fast10 95275263953185 0 1 4 5 11 10 8 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_11 (b11_10 G) (b10_8 G b8_10) (b8_3 G b3_8) (b3_2 G) b2_9 (b9_0 G b0_9))
                          · exact Or.inr (fast10 76375795996705 0 1 5 11 10 8 9 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_7 (b7_0 G b0_7))
                    · exact Or.inr (fast10 132668089976080 1 6 7 3 2 5 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_5 b5_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_1 G b1_9))
                  · exact Or.inr (fast10 132668858586145 0 1 5 2 3 7 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_2 G b2_5) (b2_3 G) b3_7 b7_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
              · exact Or.inr (fast10 148804319453440 2 3 7 6 9 8 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 (b7_6 G) b6_9 (b9_8 G) b8_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_2 G b2_4))
            · exact Or.inr (fast10 111274020612385 0 1 9 8 10 11 5 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_2 G b2_4) (b2_3 G) (b3_0 G b0_3))
          · exact Or.inr (fast10 132667788309520 1 7 3 2 4 5 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_3 G b3_7) (b3_2 G) b2_4 (b4_5 G) b5_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_1 G b1_9))
    · exact Or.inr (fast10 727866172705 0 1 5 4 2 3 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_7 (b7_6 G) b6_8 (b8_9 G) (b9_0 G b0_9))
  · exact Or.inr (fast10 9523824977185 0 1 5 4 2 3 7 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_7 b7_10 (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))

theorem b910_153 (r0_2 : G.red 0 2) (r4_6 : G.red 4 6) (b1_5 : G.blue 1 5) (b3_7 : G.blue 3 7) (b8_10 : G.blue 8 10) (b0_9 : G.blue 0 9) (r3_11 : G.red 3 11) (b6_10 : G.blue 6 10) (r2_5 : G.red 2 5) (r3_4 : G.red 3 4) (r8_11 : G.red 8 11) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e17 G with r1_9|b1_9
  · exact Or.inl (fast9 88184277395745 0 1 9 8 11 3 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_11 (r11_3 G r3_11) r3_4 (r4_5 G) (r5_2 G r2_5) (r2_0 G r0_2))
  · rcases e20 G with r2_4|b2_4
    · rcases e53 G with r7_9|b7_9
      · exact Or.inl (fast9 53139073409280 2 3 11 8 9 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_8 G r8_11) (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5))
      · rcases e47 G with r5_11|b5_11
        · rcases e15 G with r1_7|b1_7
          · exact Or.inl (fast9 123146181380385 0 1 7 6 4 5 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
          · rcases e24 G with r2_8|b2_8
            · rcases e54 G with r7_10|b7_10
              · rcases e49 G with r6_9|b6_9
                · exact Or.inl (fast9 76456441032960 2 4 3 11 10 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_4 (r4_3 G r3_4) r3_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) r6_9 (r9_8 G) (r8_2 G r2_8))
                · rcases e14 G with r1_6|b1_6
                  · exact Or.inl (fast9 111051799034145 0 1 6 7 10 11 3 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_10 (r10_11 G) (r11_3 G r3_11) r3_4 (r4_2 G r2_4) (r2_0 G r0_2))
                  · rcases e29 G with r3_5|b3_5
                    · exact Or.inl (fast9 148474422370560 2 3 5 4 6 7 10 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_6 (r6_7 G) r7_10 (r10_11 G) (r11_8 G r8_11) (r8_2 G r2_8))
                    · rcases e12 G with r1_4|b1_4
                      · exact Or.inl (fast9 129743781595425 0 1 4 6 7 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) r7_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                      · exact Or.inr (fast10 9523674959905 0 1 4 5 3 7 6 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) b3_7 (b7_6 G) b6_10 (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
              · rcases e18 G with r1_10|b1_10
                · rcases e4 G with r0_6|b0_6
                  · exact Or.inl (fast9 73667437942305 0 1 10 11 3 2 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_5 (r5_4 G) r4_6 (r6_0 G r0_6))
                  · rcases e39 G with r4_9|b4_9
                    · exact Or.inl (fast9 74182675552545 0 1 10 11 3 4 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_3 G r3_11) r3_4 r4_9 (r9_8 G) (r8_2 G r2_8) (r2_0 G r0_2))
                    · rcases e1 G with r0_3|b0_3
                      · exact Or.inl (fast9 73688761800225 0 1 10 11 8 2 5 4 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_8 G r8_11) (r8_2 G r2_8) r2_5 (r5_4 G) (r4_3 G r3_4) (r3_0 G r0_3))
                      · exact Or.inr (fast10 8068502167585 0 1 5 4 9 8 10 6 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_8 G) b8_10 (b10_6 G b6_10) (b6_7 G) (b7_3 G b3_7) (b3_0 G b0_3))
                · rcases e25 G with r2_9|b2_9
                  · rcases e52 G with r7_8|b7_8
                    · exact Or.inl (fast9 53431377404160 2 3 11 5 4 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_5 G r5_11) (r5_4 G) r4_6 (r6_7 G) r7_8 (r8_9 G) (r9_2 G r2_9))
                    · rcases e9 G with r0_11|b0_11
                      · rcases e14 G with r1_6|b1_6
                        · exact Or.inl (fast9 158845121091105 0 1 6 4 3 2 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_3 G r3_4) (r3_2 G) r2_9 (r9_8 G) r8_11 (r11_0 G r0_11))
                        · rcases e5 G with r0_7|b0_7
                          · exact Or.inl (fast9 88186825409025 0 2 9 8 11 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_9 (r9_8 G) r8_11 (r11_5 G r5_11) (r5_4 G) r4_6 (r6_7 G) (r7_0 G r0_7))
                          · rcases e29 G with r3_5|b3_5
                            · rcases e16 G with r1_8|b1_8
                              · exact Or.inl (fast9 158617446081825 0 1 8 9 2 3 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_4 (r4_5 G) r5_11 (r11_0 G r0_11))
                              · rcases e41 G with r4_11|b4_11
                                · rcases e11 G with r1_3|b1_3
                                  · exact Or.inl (fast9 158845075994145 0 1 3 4 5 2 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_4 (r4_5 G) (r5_2 G r2_5) r2_9 (r9_8 G) r8_11 (r11_0 G r0_11))
                                  · rcases e27 G with r2_11|b2_11
                                    · rcases e43 G with r5_7|b5_7
                                      · exact Or.inl (fast9 123799553122560 2 3 4 6 7 5 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 r4_6 (r6_7 G) (r7_5 G r5_7) r5_11 (r11_8 G r8_11) (r8_9 G) (r9_2 G r2_9))
                                      · rcases e39 G with r4_9|b4_9
                                        · rcases e12 G with r1_4|b1_4
                                          · exact Or.inl (fast9 158845074888225 0 1 4 5 3 2 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_9 (r9_8 G) r8_11 (r11_0 G r0_11))
                                          · rcases e55 G with r7_11|b7_11
                                            · exact Or.inl (fast9 123799835255040 2 3 5 4 6 7 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_8 G r8_11) (r8_9 G) (r9_2 G r2_9))
                                            · rcases e42 G with r5_6|b5_6
                                              · rcases e26 G with r2_10|b2_10
                                                · exact Or.inl (fast9 151075545227520 2 3 5 6 4 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 r5_6 (r6_4 G r4_6) r4_9 (r9_8 G) r8_11 (r11_10 G) (r10_2 G r2_10))
                                                · exact Or.inr (fast10 9523289089825 0 1 4 5 7 3 2 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_7 (b7_3 G b3_7) (b3_2 G) b2_10 (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                                              · exact Or.inr (fast10 132668943695905 0 1 4 5 6 7 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                                        · rcases e26 G with r2_10|b2_10
                                          · rcases e23 G with r2_7|b2_7
                                            · exact Or.inl (fast9 123798730072320 2 7 6 4 5 3 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_3 G r3_5) r3_11 (r11_8 G r8_11) (r8_9 G) (r9_2 G r2_9))
                                            · exact Or.inr (fast10 7178059064080 1 3 2 7 6 10 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_7 (b7_6 G) b6_10 (b10_8 G b8_10) (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_1 G b1_5))
                                          · exact Or.inr (fast10 6186741609505 0 1 3 2 10 6 7 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_10 (b10_6 G b6_10) (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_9 (b9_0 G b0_9))
                                    · exact Or.inr (fast10 95286114399265 0 1 3 2 11 10 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) b7_8 (b8_9 G) (b9_0 G b0_9))
                                · exact Or.inr (fast10 95286117793825 0 1 5 4 11 10 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) b7_8 (b8_9 G) (b9_0 G b0_9))
                            · rcases e27 G with r2_11|b2_11
                              · rcases e41 G with r4_11|b4_11
                                · rcases e23 G with r2_7|b2_7
                                  · rcases e16 G with r1_8|b1_8
                                    · exact Or.inl (fast9 158344010990625 0 1 8 2 7 6 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) r2_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_11 (r11_0 G r0_11))
                                    · rcases e12 G with r1_4|b1_4
                                      · exact Or.inl (fast9 158846479959585 0 1 4 6 7 2 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) (r7_2 G r2_7) r2_9 (r9_8 G) r8_11 (r11_0 G r0_11))
                                      · exact Or.inr (fast10 9523674959905 0 1 4 5 3 7 6 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) b3_7 (b7_6 G) b6_10 (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                                  · exact Or.inr (fast10 9523673711905 0 1 5 3 2 7 6 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_3 G b3_5) (b3_2 G) b2_7 (b7_6 G) b6_10 (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                                · exact Or.inr (fast10 95286117793825 0 1 5 4 11 10 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) b7_8 (b8_9 G) (b9_0 G b0_9))
                              · exact Or.inr (fast10 113939445728545 0 1 5 3 2 11 10 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_3 G b3_5) (b3_2 G) b2_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) b7_9 (b9_0 G b0_9))
                      · rcases e39 G with r4_9|b4_9
                        · rcases e42 G with r5_6|b5_6
                          · rcases e14 G with r1_6|b1_6
                            · exact Or.inl (fast9 106132992690465 0 1 6 4 5 11 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) r5_11 (r11_8 G r8_11) (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
                            · rcases e40 G with r4_10|b4_10
                              · rcases e5 G with r0_7|b0_7
                                · exact Or.inl (fast9 111053232157185 0 2 3 4 10 11 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_4 r4_10 (r10_11 G) (r11_5 G r5_11) r5_6 (r6_7 G) (r7_0 G r0_7))
                                · rcases e29 G with r3_5|b3_5
                                  · exact Or.inl (fast9 130395277697280 2 3 5 6 4 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 r5_6 (r6_4 G r4_6) r4_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_2 G r2_9))
                                  · rcases e23 G with r2_7|b2_7
                                    · exact Or.inl (fast9 105852026691840 2 3 4 9 8 11 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 r4_9 (r9_8 G) r8_11 (r11_5 G r5_11) r5_6 (r6_7 G) (r7_2 G r2_7))
                                    · exact Or.inr (fast10 9523673711905 0 1 5 3 2 7 6 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_3 G b3_5) (b3_2 G) b2_7 (b7_6 G) b6_10 (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                              · exact Or.inr (fast10 185968954441825 0 9 8 7 6 1 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_1 G b1_6) b1_5 (b5_4 G) b4_10 (b10_11 G) (b11_0 G b0_11))
                          · rcases e12 G with r1_4|b1_4
                            · rcases e29 G with r3_5|b3_5
                              · exact Or.inl (fast9 106132941265185 0 1 4 5 3 11 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) r3_11 (r11_8 G r8_11) (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
                              · rcases e33 G with r3_9|b3_9
                                · exact Or.inl (fast9 88476330715425 0 1 4 5 11 3 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_11 (r11_3 G r3_11) r3_9 (r9_8 G) (r8_2 G r2_8) (r2_0 G r0_2))
                                · exact Or.inr (fast10 186188848709665 0 1 5 3 9 8 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_3 G b3_5) b3_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) b6_10 (b10_11 G) (b11_0 G b0_11))
                            · exact Or.inr (fast10 186334560059425 0 1 4 5 6 7 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 (b6_7 G) b7_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                        · exact Or.inr (fast10 186188848955425 0 1 5 4 9 8 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) b6_10 (b10_11 G) (b11_0 G b0_11))
                  · rcases e41 G with r4_11|b4_11
                    · rcases e40 G with r4_10|b4_10
                      · rcases e29 G with r3_5|b3_5
                        · rcases e49 G with r6_9|b6_9
                          · exact Or.inl (fast9 76454833824000 2 3 5 11 10 4 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 r5_11 (r11_10 G) (r10_4 G r4_10) r4_6 r6_9 (r9_8 G) (r8_2 G r2_8))
                          · rcases e9 G with r0_11|b0_11
                            · rcases e14 G with r1_6|b1_6
                              · exact Or.inl (fast9 158364090001185 0 1 6 4 5 3 2 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_8 r8_11 (r11_0 G r0_11))
                              · rcases e16 G with r1_8|b1_8
                                · exact Or.inl (fast9 167138659095585 0 1 8 2 3 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) (r2_3 G) r3_5 (r5_4 G) r4_10 (r10_11 G) (r11_0 G r0_11))
                                · rcases e5 G with r0_7|b0_7
                                  · exact Or.inl (fast9 94560554791425 0 2 3 5 11 10 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_5 r5_11 (r11_10 G) (r10_4 G r4_10) r4_6 (r6_7 G) (r7_0 G r0_7))
                                  · rcases e27 G with r2_11|b2_11
                                    · rcases e52 G with r7_8|b7_8
                                      · exact Or.inl (fast9 158366018384385 0 2 3 5 4 6 7 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_5 (r5_4 G) r4_6 (r6_7 G) r7_8 r8_11 (r11_0 G r0_11))
                                      · rcases e19 G with r1_11|b1_11
                                        · rcases e58 G with r9_10|b9_10
                                          · exact Or.inl (fast9 59889028499745 0 1 11 5 4 10 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_5 G r5_11) (r5_4 G) r4_10 (r10_9 G r9_10) (r9_8 G) (r8_2 G r2_8) (r2_0 G r0_2))
                                          · rcases e43 G with r5_7|b5_7
                                            · exact Or.inl (fast9 52778260269345 0 1 11 4 6 7 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_4 G r4_11) r4_6 (r6_7 G) (r7_5 G r5_7) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
                                            · rcases e1 G with r0_3|b0_3
                                              · rcases e33 G with r3_9|b3_9
                                                · exact Or.inl (fast9 53356384261665 0 1 11 4 5 2 8 9 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_4 G r4_11) (r4_5 G) (r5_2 G r2_5) r2_8 (r8_9 G) (r9_3 G r3_9) (r3_0 G r0_3))
                                                · rcases e39 G with r4_9|b4_9
                                                  · exact Or.inl (fast9 53210358715425 0 1 11 2 8 9 4 5 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_2 G r2_11) r2_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) (r5_3 G r3_5) (r3_0 G r0_3))
                                                  · rcases e55 G with r7_11|b7_11
                                                    · exact Or.inl (fast9 52777723533345 0 1 11 7 6 4 5 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5) (r2_3 G) (r3_0 G r0_3))
                                                    · rcases e4 G with r0_6|b0_6
                                                      · exact Or.inl (fast9 52793896887585 0 1 11 8 2 3 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_8 G r8_11) (r8_2 G r2_8) (r2_3 G) r3_5 (r5_4 G) r4_6 (r6_0 G r0_6))
                                                      · exact Or.inr (fast10 151004510421025 0 1 5 4 9 8 7 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_8 G) (b8_7 G b7_8) b7_11 (b11_10 G) (b10_6 G b6_10) (b6_0 G b0_6))
                                              · exact Or.inr (fast10 7178051168545 0 1 5 7 6 10 8 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_7 (b7_6 G) b6_10 (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9) (b2_3 G) (b3_0 G b0_3))
                                        · rcases e39 G with r4_9|b4_9
                                          · rcases e30 G with r3_6|b3_6
                                            · rcases e43 G with r5_7|b5_7
                                              · exact Or.inl (fast9 167127214928385 0 2 3 5 7 6 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_5 r5_7 (r7_6 G) (r6_4 G r4_6) r4_10 (r10_11 G) (r11_0 G r0_11))
                                              · rcases e11 G with r1_3|b1_3
                                                · exact Or.inl (fast9 158845076124705 0 1 3 2 5 4 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_5 (r5_4 G) r4_9 (r9_8 G) r8_11 (r11_0 G r0_11))
                                                · rcases e37 G with r4_7|b4_7
                                                  · exact Or.inl (fast9 158846480167425 0 2 3 6 7 4 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_6 (r6_7 G) (r7_4 G r4_7) r4_9 (r9_8 G) r8_11 (r11_0 G r0_11))
                                                  · exact Or.inr (fast10 6895698518800 1 3 2 9 8 10 6 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_6 G b6_10) (b6_7 G) (b7_4 G b4_7) (b4_5 G) (b5_1 G b1_5))
                                            · exact Or.inr (fast10 57765783430945 0 1 11 10 6 3 2 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_6 G b6_10) (b6_3 G b3_6) (b3_2 G) b2_9 (b9_8 G) (b8_7 G b7_8) (b7_0 G b0_7))
                                          · exact Or.inr (fast10 186094358586640 1 5 4 9 2 3 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_9 (b9_2 G b2_9) (b2_3 G) b3_7 (b7_6 G) b6_10 (b10_11 G) (b11_1 G b1_11))
                                    · exact Or.inr (fast10 132668368901665 0 1 6 7 3 2 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                            · rcases e48 G with r6_8|b6_8
                              · rcases e37 G with r4_7|b4_7
                                · exact Or.inl (fast9 75906973835520 2 3 5 11 10 4 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 r5_11 (r11_10 G) (r10_4 G r4_10) r4_7 (r7_6 G) r6_8 (r8_2 G r2_8))
                                · exact Or.inr (fast10 186334307418145 0 1 5 4 7 6 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_7 (b7_6 G) b6_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                              · exact Or.inr (fast10 186260786267425 0 1 7 3 2 9 8 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_3 G b3_7) (b3_2 G) b2_9 (b9_8 G) (b8_6 G b6_8) b6_10 (b10_11 G) (b11_0 G b0_11))
                        · rcases e12 G with r1_4|b1_4
                          · rcases e51 G with r6_11|b6_11
                            · rcases e5 G with r0_7|b0_7
                              · exact Or.inl (fast9 123147858953505 0 1 4 3 2 5 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) (r3_2 G) r2_5 r5_11 (r11_6 G r6_11) (r6_7 G) (r7_0 G r0_7))
                              · exact Or.inr (fast10 9241313166625 0 1 5 3 2 9 8 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_3 G b3_5) (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_6 G b6_10) (b6_7 G) (b7_0 G b0_7))
                            · exact Or.inr (fast10 132668690808865 0 1 5 3 7 6 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_3 G b3_5) b3_7 (b7_6 G) b6_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                          · exact Or.inr (fast10 9523674959905 0 1 4 5 3 7 6 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) b3_7 (b7_6 G) b6_10 (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                      · exact Or.inr (fast10 6186736060705 0 1 5 4 10 6 7 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_6 G b6_10) (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_9 (b9_0 G b0_9))
                    · exact Or.inr (fast10 95247077247265 0 1 5 4 11 10 7 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_10 G) (b10_7 G b7_10) (b7_3 G b3_7) (b3_2 G) b2_9 (b9_0 G b0_9))
            · rcases e19 G with r1_11|b1_11
              · rcases e40 G with r4_10|b4_10
                · rcases e5 G with r0_7|b0_7
                  · exact Or.inl (fast9 52779115037985 0 1 11 3 2 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) (r3_2 G) r2_5 (r5_4 G) r4_6 (r6_7 G) (r7_0 G r0_7))
                  · rcases e46 G with r5_10|b5_10
                    · rcases e49 G with r6_9|b6_9
                      · exact Or.inl (fast9 53137436543265 0 1 11 8 9 6 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_8 G r8_11) (r8_9 G) (r9_6 G r6_9) (r6_4 G r4_6) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
                      · rcases e38 G with r4_8|b4_8
                        · rcases e33 G with r3_9|b3_9
                          · exact Or.inl (fast9 53145934186785 0 1 11 3 9 8 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) r3_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) (r5_2 G r2_5) (r2_0 G r0_2))
                          · rcases e41 G with r4_11|b4_11
                            · rcases e45 G with r5_9|b5_9
                              · exact Or.inl (fast9 53145930008865 0 1 11 5 9 8 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_5 G r5_11) r5_9 (r9_8 G) (r8_4 G r4_8) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
                              · rcases e29 G with r3_5|b3_5
                                · rcases e14 G with r1_6|b1_6
                                  · exact Or.inl (fast9 129742427949345 0 1 6 4 5 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) r5_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                                  · rcases e55 G with r7_11|b7_11
                                    · exact Or.inl (fast9 52777723529505 0 1 11 7 6 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
                                    · exact Or.inr (fast10 95276383639585 0 1 6 7 11 10 8 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_2 G b2_8) (b2_3 G) b3_9 (b9_0 G b0_9))
                                · rcases e27 G with r2_11|b2_11
                                  · rcases e58 G with r9_10|b9_10
                                    · exact Or.inl (fast9 59734405646625 0 1 11 8 9 10 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_8 G r8_11) (r8_9 G) r9_10 (r10_4 G r4_10) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
                                    · exact Or.inr (fast10 9305737676065 0 1 5 3 2 8 9 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_3 G b3_5) (b3_2 G) b2_8 (b8_9 G) b9_10 (b10_6 G b6_10) (b6_7 G) (b7_0 G b0_7))
                                  · exact Or.inr (fast10 113939445728545 0 1 5 3 2 11 10 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_3 G b3_5) (b3_2 G) b2_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) b7_9 (b9_0 G b0_9))
                            · exact Or.inr (fast10 95247463125025 0 1 5 4 11 10 6 7 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_3 G b3_7) b3_9 (b9_0 G b0_9))
                        · exact Or.inr (fast10 710971520545 0 1 5 4 8 2 3 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_2 G b2_8) (b2_3 G) b3_7 (b7_6 G) b6_9 (b9_0 G b0_9))
                    · exact Or.inr (fast10 5125593659425 0 1 5 10 6 7 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_10 (b10_6 G b6_10) (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_8 (b8_9 G) (b9_0 G b0_9))
                · exact Or.inr (fast10 5125592807440 1 5 4 10 6 7 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_10 (b10_6 G b6_10) (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_8 (b8_9 G) (b9_1 G b1_9))
              · exact Or.inr (fast10 57902148646945 0 1 11 10 6 7 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_8 (b8_9 G) (b9_0 G b0_9))
        · rcases e25 G with r2_9|b2_9
          · rcases e32 G with r3_8|b3_8
            · rcases e54 G with r7_10|b7_10
              · exact Or.inl (fast9 130396616597760 2 3 4 6 7 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 r4_6 (r6_7 G) r7_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_2 G r2_9))
              · rcases e2 G with r0_4|b0_4
                · rcases e18 G with r1_10|b1_10
                  · exact Or.inl (fast9 74174085814305 0 1 10 11 3 8 9 2 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_3 G r3_11) r3_8 (r8_9 G) (r9_2 G r2_9) r2_4 (r4_0 G r0_4))
                  · rcases e10 G with r1_2|b1_2
                    · rcases e55 G with r7_11|b7_11
                      · exact Or.inl (fast9 105576604975905 0 1 2 3 8 11 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_8 r8_11 (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
                      · rcases e29 G with r3_5|b3_5
                        · exact Or.inl (fast9 105849478017825 0 1 2 9 8 11 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_9 (r9_8 G) r8_11 (r11_3 G r3_11) r3_5 (r5_4 G) (r4_0 G r0_4))
                        · rcases e4 G with r0_6|b0_6
                          · rcases e12 G with r1_4|b1_4
                            · rcases e52 G with r7_8|b7_8
                              · exact Or.inl (fast9 87988713898785 0 1 2 3 11 8 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_11 (r11_8 G r8_11) (r8_7 G r7_8) (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
                              · rcases e8 G with r0_10|b0_10
                                · exact Or.inl (fast9 150663162323745 0 1 2 5 4 3 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_5 (r5_4 G) (r4_3 G r3_4) r3_8 r8_11 (r11_10 G) (r10_0 G r0_10))
                                · rcases e23 G with r2_7|b2_7
                                  · exact Or.inl (fast9 436090390305 0 1 4 3 8 9 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) r3_8 (r8_9 G) (r9_2 G r2_9) r2_7 (r7_6 G) (r6_0 G r0_6))
                                  · exact Or.inr (fast10 9523673711905 0 1 5 3 2 7 6 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_3 G b3_5) (b3_2 G) b2_7 (b7_6 G) b6_10 (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                            · exact Or.inr (fast10 9523674959905 0 1 4 5 3 7 6 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) b3_7 (b7_6 G) b6_10 (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                          · exact Or.inr (fast10 111276603768865 0 1 9 8 10 11 5 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_5 G b5_11) (b5_3 G b3_5) b3_7 (b7_6 G) (b6_0 G b0_6))
                    · rcases e51 G with r6_11|b6_11
                      · rcases e39 G with r4_9|b4_9
                        · rcases e15 G with r1_7|b1_7
                          · exact Or.inl (fast9 580693354785 0 1 7 6 4 3 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_3 G r3_4) r3_8 (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
                          · rcases e43 G with r5_7|b5_7
                            · exact Or.inl (fast9 87980098793985 0 2 3 8 11 6 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 r8_11 (r11_6 G r6_11) (r6_7 G) (r7_5 G r5_7) (r5_4 G) (r4_0 G r0_4))
                            · exact Or.inr (fast10 132668593292065 0 1 2 3 7 5 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 (b7_5 G b5_7) b5_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                        · exact Or.inr (fast10 130430918017825 0 1 2 3 7 10 11 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 b7_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_9 (b9_0 G b0_9))
                      · exact Or.inr (fast10 132668687663905 0 1 2 3 7 6 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 (b7_6 G) b6_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                · rcases e11 G with r1_3|b1_3
                  · rcases e48 G with r6_8|b6_8
                    · rcases e15 G with r1_7|b1_7
                      · exact Or.inl (fast9 580693354785 0 1 7 6 4 3 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_3 G r3_4) r3_8 (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
                      · rcases e29 G with r3_5|b3_5
                        · exact Or.inl (fast9 579925784865 0 1 3 5 4 6 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_5 (r5_4 G) r4_6 r6_8 (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
                        · exact Or.inr (fast10 5722886275105 0 1 9 8 10 6 7 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_6 G b6_10) (b6_7 G) (b7_3 G b3_7) b3_5 (b5_4 G) (b4_0 G b0_4))
                    · exact Or.inr (fast10 148667165704225 0 1 9 7 6 8 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_7 G b7_9) (b7_6 G) b6_8 b8_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_0 G b0_4))
                  · exact Or.inr (fast10 148804520783905 0 1 3 7 9 8 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_7 b7_9 (b9_8 G) b8_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_0 G b0_4))
            · exact Or.inr (fast10 76594134679585 0 1 5 11 10 6 7 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_3 G b3_7) b3_8 (b8_9 G) (b9_0 G b0_9))
          · exact Or.inr (fast10 76555479976225 0 1 5 11 10 6 7 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_9 (b9_0 G b0_9))
    · exact Or.inr (fast10 9523672863760 1 5 4 2 3 7 6 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_7 (b7_6 G) b6_10 (b10_8 G b8_10) (b8_9 G) (b9_1 G b1_9))

theorem b910_154 (r0_2 : G.red 0 2) (r4_6 : G.red 4 6) (b1_5 : G.blue 1 5) (b3_7 : G.blue 3 7) (b8_10 : G.blue 8 10) (b0_9 : G.blue 0 9) (r3_11 : G.red 3 11) (b6_10 : G.blue 6 10) (r2_5 : G.red 2 5) (r3_4 : G.red 3 4) (b8_11 : G.blue 8 11) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e15 G with r1_7|b1_7
  · rcases e40 G with r4_10|b4_10
    · exact Or.inl (fast9 129743244855585 0 1 7 6 4 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) r4_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
    · rcases e32 G with r3_8|b3_8
      · rcases e25 G with r2_9|b2_9
        · exact Or.inl (fast9 580693354785 0 1 7 6 4 3 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_3 G r3_4) r3_8 (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
        · exact Or.inr (fast10 6186736060705 0 1 5 4 10 6 7 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_6 G b6_10) (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_9 (b9_0 G b0_9))
      · exact Or.inr (fast10 6225390764065 0 1 5 4 10 6 7 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_6 G b6_10) (b6_7 G) (b7_3 G b3_7) b3_8 (b8_9 G) (b9_0 G b0_9))
  · rcases e20 G with r2_4|b2_4
    · rcases e29 G with r3_5|b3_5
      · rcases e38 G with r4_8|b4_8
        · rcases e25 G with r2_9|b2_9
          · rcases e54 G with r7_10|b7_10
            · exact Or.inl (fast9 57828882981120 2 3 11 10 7 6 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_4 G r4_6) r4_8 (r8_9 G) (r9_2 G r2_9))
            · rcases e10 G with r1_2|b1_2
              · rcases e8 G with r0_10|b0_10
                · exact Or.inl (fast9 150929446171425 0 1 2 9 8 4 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_9 (r9_8 G) (r8_4 G r4_8) (r4_3 G r3_4) r3_11 (r11_10 G) (r10_0 G r0_10))
                · rcases e18 G with r1_10|b1_10
                  · exact Or.inl (fast9 74247100061985 0 1 10 11 3 4 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_3 G r3_11) r3_4 r4_8 (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
                  · rcases e42 G with r5_6|b5_6
                    · rcases e5 G with r0_7|b0_7
                      · exact Or.inl (fast9 298910614305 0 1 2 9 8 4 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) r5_6 (r6_7 G) (r7_0 G r0_7))
                      · rcases e37 G with r4_7|b4_7
                        · rcases e58 G with r9_10|b9_10
                          · exact Or.inl (fast9 57544115953920 2 3 11 10 9 8 4 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_4 G r4_8) r4_6 (r6_5 G r5_6) (r5_2 G r2_5))
                          · rcases e14 G with r1_6|b1_6
                            · rcases e41 G with r4_11|b4_11
                              · rcases e55 G with r7_11|b7_11
                                · exact Or.inl (fast9 123146967812385 0 1 6 5 4 7 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_5 G r5_6) (r5_4 G) r4_7 r7_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                                · rcases e39 G with r4_9|b4_9
                                  · rcases e6 G with r0_8|b0_8
                                    · exact Or.inl (fast9 588516901665 0 1 2 3 5 6 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 r5_6 (r6_4 G r4_6) r4_9 (r9_8 G) (r8_0 G r0_8))
                                    · rcases e52 G with r7_8|b7_8
                                      · exact Or.inl (fast9 581486053665 0 1 6 5 4 7 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_5 G r5_6) (r5_4 G) r4_7 r7_8 (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
                                      · rcases e46 G with r5_10|b5_10
                                        · exact Or.inl (fast9 129742427949345 0 1 6 4 5 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) r5_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                                        · rcases e24 G with r2_8|b2_8
                                          · rcases e53 G with r7_9|b7_9
                                            · exact Or.inl (fast9 517061544225 0 1 6 5 4 7 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_5 G r5_6) (r5_4 G) r4_7 r7_9 (r9_8 G) (r8_2 G r2_8) (r2_0 G r0_2))
                                            · rcases e33 G with r3_9|b3_9
                                              · exact Or.inl (fast9 515451939105 0 1 6 4 5 3 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) (r5_3 G r3_5) r3_9 (r9_8 G) (r8_2 G r2_8) (r2_0 G r0_2))
                                              · rcases e40 G with r4_10|b4_10
                                                · exact Or.inl (fast9 129742426966305 0 1 6 5 4 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_5 G r5_6) (r5_4 G) r4_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                                                · exact Or.inr (fast10 6160966254625 0 1 5 4 10 6 7 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_6 G b6_10) (b6_7 G) (b7_3 G b3_7) b3_9 (b9_8 G) (b8_0 G b0_8))
                                          · exact Or.inr (fast10 5125593659425 0 1 5 10 6 7 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_10 (b10_6 G b6_10) (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_8 (b8_9 G) (b9_0 G b0_9))
                                  · exact Or.inr (fast10 134512087662625 0 1 5 4 9 8 11 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_8 G) b8_11 (b11_7 G b7_11) (b7_6 G) b6_10 (b10_0 G b0_10))
                              · exact Or.inr (fast10 97266668142625 0 1 5 4 11 8 9 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_8 G b8_11) (b8_9 G) b9_10 (b10_6 G b6_10) (b6_7 G) (b7_0 G b0_7))
                            · rcases e40 G with r4_10|b4_10
                              · rcases e27 G with r2_11|b2_11
                                · rcases e52 G with r7_8|b7_8
                                  · exact Or.inl (fast9 167152950124800 2 3 5 6 7 8 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 r5_6 (r6_7 G) r7_8 (r8_4 G r4_8) r4_10 (r10_11 G) (r11_2 G r2_11))
                                  · rcases e4 G with r0_6|b0_6
                                    · exact Or.inl (fast9 94558159848225 0 1 2 3 11 10 4 5 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) r5_6 (r6_0 G r0_6))
                                    · rcases e39 G with r4_9|b4_9
                                      · rcases e16 G with r1_8|b1_8
                                        · exact Or.inl (fast9 14335379745 0 1 8 4 7 6 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_4 G r4_8) r4_7 (r7_6 G) (r6_5 G r5_6) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
                                        · rcases e41 G with r4_11|b4_11
                                          · rcases e17 G with r1_9|b1_9
                                            · exact Or.inl (fast9 207608908065 0 1 9 4 7 6 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_4 G r4_9) r4_7 (r7_6 G) (r6_5 G r5_6) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
                                            · rcases e24 G with r2_8|b2_8
                                              · rcases e53 G with r7_9|b7_9
                                                · exact Or.inl (fast9 167539497181440 2 3 5 6 7 9 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 r5_6 (r6_7 G) r7_9 (r9_4 G r4_9) r4_10 (r10_11 G) (r11_2 G r2_11))
                                                · rcases e55 G with r7_11|b7_11
                                                  · exact Or.inl (fast9 106207364194560 2 3 5 6 7 11 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 r5_6 (r6_7 G) r7_11 (r11_4 G r4_11) r4_8 (r8_9 G) (r9_2 G r2_9))
                                                  · rcases e22 G with r2_6|b2_6
                                                    · rcases e2 G with r0_4|b0_4
                                                      · rcases e26 G with r2_10|b2_10
                                                        · rcases e19 G with r1_11|b1_11
                                                          · exact Or.inl (fast9 52778829960225 0 1 11 2 3 5 6 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_2 G r2_11) (r2_3 G) r3_5 r5_6 (r6_7 G) (r7_4 G r4_7) (r4_0 G r0_4))
                                                          · rcases e6 G with r0_8|b0_8
                                                            · exact Or.inl (fast9 588516901665 0 1 2 3 5 6 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 r5_6 (r6_4 G r4_6) r4_9 (r9_8 G) (r8_0 G r0_8))
                                                            · rcases e23 G with r2_7|b2_7
                                                              · rcases e48 G with r6_8|b6_8
                                                                · exact Or.inl (fast9 579927098145 0 1 2 3 5 6 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 r5_6 r6_8 (r8_9 G) (r9_4 G r4_9) (r4_0 G r0_4))
                                                                · rcases e49 G with r6_9|b6_9
                                                                  · exact Or.inl (fast9 515502588705 0 1 2 3 5 6 9 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 r5_6 r6_9 (r9_8 G) (r8_4 G r4_8) (r4_0 G r0_4))
                                                                  · rcases e46 G with r5_10|b5_10
                                                                    · exact Or.inl (fast9 94558142153505 0 1 2 3 11 10 5 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_11 (r11_10 G) (r10_5 G r5_10) r5_6 (r6_4 G r4_6) (r4_0 G r0_4))
                                                                    · rcases e12 G with r1_4|b1_4
                                                                      · rcases e59 G with r9_11|b9_11
                                                                        · exact Or.inl (fast9 105913902527265 0 1 2 8 9 11 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_8 (r8_9 G) r9_11 (r11_3 G r3_11) r3_5 (r5_4 G) (r4_0 G r0_4))
                                                                        · rcases e1 G with r0_3|b0_3
                                                                          · exact Or.inl (fast9 148434142532385 0 1 2 6 5 4 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_6 (r6_5 G r5_6) (r5_4 G) r4_10 (r10_11 G) (r11_3 G r3_11) (r3_0 G r0_3))
                                                                          · exact Or.inr (fast10 92868336197665 0 1 5 10 11 8 9 6 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_3 G b3_7) (b3_0 G b0_3))
                                                                      · exact Or.inr (fast10 146962880069665 0 1 4 5 10 6 7 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_10 (b10_6 G b6_10) (b6_7 G) b7_11 (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
                                                              · rcases e33 G with r3_9|b3_9
                                                                · exact Or.inl (fast9 132302173201185 0 1 2 8 9 3 11 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_8 (r8_9 G) (r9_3 G r3_9) r3_11 (r11_10 G) (r10_4 G r4_10) (r4_0 G r0_4))
                                                                · exact Or.inr (fast10 169841310852385 0 1 6 7 2 3 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_9 (b9_8 G) b8_11 (b11_10 G) (b10_0 G b0_10))
                                                        · exact Or.inr (fast10 149161043318305 0 1 6 7 3 2 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
                                                      · exact Or.inr (fast10 169841884528705 0 4 5 1 6 7 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) (b5_1 G b1_5) b1_6 (b6_7 G) b7_9 (b9_8 G) b8_11 (b11_10 G) (b10_0 G b0_10))
                                                    · exact Or.inr (fast10 169841847718945 0 1 6 2 3 7 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_2 G b2_6) (b2_3 G) b3_7 b7_9 (b9_8 G) b8_11 (b11_10 G) (b10_0 G b0_10))
                                              · exact Or.inr (fast10 151351476639265 0 1 6 7 3 2 8 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_8 b8_11 (b11_10 G) (b10_9 G b9_10) (b9_0 G b0_9))
                                          · exact Or.inr (fast10 97266668142625 0 1 5 4 11 8 9 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_8 G b8_11) (b8_9 G) b9_10 (b10_6 G b6_10) (b6_7 G) (b7_0 G b0_7))
                                      · exact Or.inr (fast10 132313601277985 0 1 5 4 9 8 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_8 G) b8_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_0 G b0_7))
                                · exact Or.inr (fast10 134794377713185 0 1 6 7 3 2 11 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_11 (b11_8 G b8_11) (b8_9 G) b9_10 (b10_0 G b0_10))
                              · exact Or.inr (fast10 149160512061505 0 7 6 1 5 4 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 (b7_6 G) (b6_1 G b1_6) b1_5 (b5_4 G) b4_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
                        · exact Or.inr (fast10 149161365471265 0 1 5 4 7 6 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_7 (b7_6 G) b6_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
                    · rcases e26 G with r2_10|b2_10
                      · rcases e33 G with r3_9|b3_9
                        · rcases e2 G with r0_4|b0_4
                          · exact Or.inl (fast9 92874373423905 0 1 2 10 11 3 9 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_10 (r10_11 G) (r11_3 G r3_11) r3_9 (r9_8 G) (r8_4 G r4_8) (r4_0 G r0_4))
                          · exact Or.inr (fast10 149161365340225 0 4 5 1 7 6 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) (b5_1 G b1_5) b1_7 (b7_6 G) b6_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
                        · exact Or.inr (fast10 169841599209505 0 1 5 6 7 3 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_6 (b6_7 G) (b7_3 G b3_7) b3_9 (b9_8 G) b8_11 (b11_10 G) (b10_0 G b0_10))
                      · exact Or.inr (fast10 9523354953505 0 1 5 6 7 3 2 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_10 (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
              · exact Or.inr (fast10 149161362080545 0 1 2 3 7 6 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 (b7_6 G) b6_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
          · rcases e4 G with r0_6|b0_6
            · rcases e40 G with r4_10|b4_10
              · rcases e37 G with r4_7|b4_7
                · rcases e18 G with r1_10|b1_10
                  · exact Or.inl (fast9 73669578020385 0 1 10 11 3 2 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_4 r4_7 (r7_6 G) (r6_0 G r0_6))
                  · rcases e42 G with r5_6|b5_6
                    · rcases e19 G with r1_11|b1_11
                      · exact Or.inl (fast9 52778863379745 0 1 11 3 2 5 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) (r3_2 G) r2_5 (r5_4 G) r4_7 (r7_6 G) (r6_0 G r0_6))
                      · rcases e17 G with r1_9|b1_9
                        · exact Or.inl (fast9 223498040865 0 1 9 8 4 2 3 5 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_4 G r4_8) (r4_2 G r2_4) (r2_3 G) r3_5 r5_6 (r6_0 G r0_6))
                        · rcases e16 G with r1_8|b1_8
                          · exact Or.inl (fast9 14335379745 0 1 8 4 7 6 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_4 G r4_8) r4_7 (r7_6 G) (r6_5 G r5_6) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
                          · exact Or.inr (fast10 76568361732385 0 1 8 11 10 6 7 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 b8_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_9 (b9_0 G b0_9))
                    · exact Or.inr (fast10 169841312945680 1 5 6 7 3 2 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 b5_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_9 (b9_8 G) b8_11 (b11_10 G) (b10_1 G b1_10))
                · exact Or.inr (fast10 149161365471265 0 1 5 4 7 6 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_7 (b7_6 G) b6_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
              · exact Or.inr (fast10 6186736060705 0 1 5 4 10 6 7 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_6 G b6_10) (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_9 (b9_0 G b0_9))
            · exact Or.inr (fast10 151076447733025 0 1 7 3 2 9 8 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_3 G b3_7) (b3_2 G) b2_9 (b9_8 G) b8_11 (b11_10 G) (b10_6 G b6_10) (b6_0 G b0_6))
        · rcases e53 G with r7_9|b7_9
          · rcases e26 G with r2_10|b2_10
            · rcases e25 G with r2_9|b2_9
              · exact Or.inl (fast9 150771411022080 2 9 7 6 4 5 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_9 (r9_7 G r7_9) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_3 G r3_5) r3_11 (r11_10 G) (r10_2 G r2_10))
              · rcases e4 G with r0_6|b0_6
                · rcases e47 G with r5_11|b5_11
                  · rcases e18 G with r1_10|b1_10
                    · exact Or.inl (fast9 108851810030625 0 1 10 2 3 11 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_2 G r2_10) (r2_3 G) r3_11 (r11_5 G r5_11) (r5_4 G) r4_6 (r6_0 G r0_6))
                    · exact Or.inr (fast10 11358194333200 1 5 4 8 9 2 3 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_7 (b7_6 G) b6_10 (b10_1 G b1_10))
                  · exact Or.inr (fast10 76555479976225 0 1 5 11 10 6 7 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_9 (b9_0 G b0_9))
                · exact Or.inr (fast10 436378830625 0 1 5 4 8 9 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_7 (b7_6 G) (b6_0 G b0_6))
            · rcases e14 G with r1_6|b1_6
              · rcases e33 G with r3_9|b3_9
                · exact Or.inl (fast9 344730331425 0 1 6 7 9 3 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_9 (r9_3 G r3_9) r3_4 (r4_5 G) (r5_2 G r2_5) (r2_0 G r0_2))
                · exact Or.inr (fast10 113958370711585 0 1 5 4 8 11 10 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 b8_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_9 (b9_0 G b0_9))
              · exact Or.inr (fast10 149161043318305 0 1 6 7 3 2 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
          · exact Or.inr (fast10 113960920809505 0 1 5 4 8 11 10 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 b8_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) b7_9 (b9_0 G b0_9))
      · exact Or.inr (fast10 149161365225505 0 1 5 3 7 6 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_3 G b3_5) b3_7 (b7_6 G) b6_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
    · rcases e54 G with r7_10|b7_10
      · rcases e3 G with r0_5|b0_5
        · exact Or.inl (fast9 75868040344065 0 2 3 11 10 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
        · exact Or.inr (fast10 9523672863745 0 5 4 2 3 7 6 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_7 (b7_6 G) b6_10 (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
      · exact Or.inr (fast10 9523824977185 0 1 5 4 2 3 7 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_7 b7_10 (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))

theorem b910_155 (r0_2 : G.red 0 2) (r4_6 : G.red 4 6) (b1_5 : G.blue 1 5) (b3_7 : G.blue 3 7) (b8_10 : G.blue 8 10) (b0_9 : G.blue 0 9) (b3_11 : G.blue 3 11) (r2_4 : G.red 2 4) (r5_6 : G.red 5 6) (r4_7 : G.red 4 7) (r1_6 : G.red 1 6) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e41 G with r4_11|b4_11
  · rcases e34 G with r3_10|b3_10
    · exact Or.inl (fast9 113249752549665 0 1 6 5 4 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_5 G r5_6) (r5_4 G) r4_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
    · rcases e48 G with r6_8|b6_8
      · rcases e58 G with r9_10|b9_10
        · exact Or.inl (fast9 130103200188705 0 1 6 8 9 10 11 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_8 (r8_9 G) r9_10 (r10_11 G) (r11_4 G r4_11) (r4_2 G r2_4) (r2_0 G r0_2))
        · rcases e33 G with r3_9|b3_9
          · rcases e59 G with r9_11|b9_11
            · exact Or.inl (fast9 106034207492385 0 1 6 5 4 11 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_5 G r5_6) (r5_4 G) r4_11 (r11_9 G r9_11) (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
            · rcases e38 G with r4_8|b4_8
              · exact Or.inl (fast9 506861029665 0 1 6 5 4 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_5 G r5_6) (r5_4 G) r4_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
              · rcases e5 G with r0_7|b0_7
                · exact Or.inl (fast9 363244054305 0 1 6 8 9 3 2 4 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_4 r4_7 (r7_0 G r0_7))
                · exact Or.inr (fast10 148870549245985 0 1 5 4 8 9 10 11 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_9 G) b9_10 (b10_11 G) (b11_3 G b3_11) b3_7 (b7_0 G b0_7))
          · rcases e43 G with r5_7|b5_7
            · rcases e38 G with r4_8|b4_8
              · rcases e17 G with r1_9|b1_9
                · exact Or.inl (fast9 225040664865 0 1 9 8 6 7 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_5 G r5_7) (r5_4 G) (r4_2 G r2_4) (r2_0 G r0_2))
                · rcases e25 G with r2_9|b2_9
                  · exact Or.inl (fast9 580950296865 0 1 6 7 5 4 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_5 G r5_7) (r5_4 G) r4_8 (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
                  · rcases e40 G with r4_10|b4_10
                    · rcases e59 G with r9_11|b9_11
                      · exact Or.inl (fast9 113610525772065 0 1 6 8 9 11 10 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_8 (r8_9 G) r9_11 (r11_10 G) (r10_4 G r4_10) (r4_2 G r2_4) (r2_0 G r0_2))
                      · rcases e28 G with r3_4|b3_4
                        · rcases e47 G with r5_11|b5_11
                          · exact Or.inl (fast9 94558055008545 0 1 6 5 11 10 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_5 G r5_6) r5_11 (r11_10 G) (r10_4 G r4_10) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
                          · rcases e5 G with r0_7|b0_7
                            · rcases e45 G with r5_9|b5_9
                              · exact Or.inl (fast9 369422207265 0 1 6 5 9 8 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_5 G r5_6) r5_9 (r9_8 G) (r8_4 G r4_8) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
                              · rcases e50 G with r6_10|b6_10
                                · rcases e19 G with r1_11|b1_11
                                  · exact Or.inl (fast9 57174695315745 0 1 11 10 6 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_6 G r6_10) (r6_5 G r5_6) (r5_4 G) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
                                  · rcases e57 G with r8_11|b8_11
                                    · exact Or.inl (fast9 94575230683425 0 1 6 8 11 10 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_8 r8_11 (r11_10 G) (r10_4 G r4_10) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
                                    · rcases e4 G with r0_6|b0_6
                                      · rcases e53 G with r7_9|b7_9
                                        · exact Or.inl (fast9 370491754785 0 1 6 7 9 8 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_9 (r9_8 G) (r8_4 G r4_8) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
                                        · rcases e27 G with r2_11|b2_11
                                          · exact Or.inl (fast9 148435199461665 0 1 6 7 5 4 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_5 G r5_7) (r5_4 G) r4_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
                                          · rcases e15 G with r1_7|b1_7
                                            · exact Or.inl (fast9 111051547314465 0 1 7 6 10 11 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_10 (r10_11 G) (r11_4 G r4_11) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
                                            · rcases e30 G with r3_6|b3_6
                                              · exact Or.inl (fast9 111053166293505 0 2 3 6 10 11 4 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_6 r6_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) r5_7 (r7_0 G r0_7))
                                              · exact Or.inr (fast10 132668117243425 0 1 7 6 3 2 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                                      · exact Or.inr (fast10 130041311690785 0 1 5 9 8 10 11 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_3 G b3_11) b3_7 (b7_6 G) (b6_0 G b0_6))
                                · exact Or.inr (fast10 76555479976225 0 1 5 11 10 6 7 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_9 (b9_0 G b0_9))
                            · exact Or.inr (fast10 76375795996705 0 1 5 11 10 8 9 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_7 (b7_0 G b0_7))
                        · rcases e55 G with r7_11|b7_11
                          · rcases e50 G with r6_10|b6_10
                            · exact Or.inl (fast9 92360645544225 0 1 6 10 11 7 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_10 (r10_11 G) (r11_7 G r7_11) (r7_5 G r5_7) (r5_4 G) (r4_2 G r2_4) (r2_0 G r0_2))
                            · exact Or.inr (fast10 9523673976865 0 1 5 4 3 7 6 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) b3_7 (b7_6 G) b6_10 (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                          · exact Or.inr (fast10 132668858847265 0 1 5 4 3 7 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) b3_7 b7_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                    · rcases e55 G with r7_11|b7_11
                      · rcases e5 G with r0_7|b0_7
                        · rcases e32 G with r3_8|b3_8
                          · exact Or.inl (fast9 31194515745 0 1 6 7 5 4 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_5 G r5_7) (r5_4 G) r4_8 (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                          · rcases e50 G with r6_10|b6_10
                            · exact Or.inl (fast9 92360645544225 0 1 6 10 11 7 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_10 (r10_11 G) (r11_7 G r7_11) (r7_5 G r5_7) (r5_4 G) (r4_2 G r2_4) (r2_0 G r0_2))
                            · exact Or.inr (fast10 6186736060705 0 1 5 4 10 6 7 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_6 G b6_10) (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_9 (b9_0 G b0_9))
                        · exact Or.inr (fast10 6007052081185 0 1 5 4 10 8 9 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_7 (b7_0 G b0_7))
                      · exact Or.inr (fast10 111739751663905 0 1 5 4 10 11 7 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_11 G) (b11_7 G b7_11) (b7_3 G b3_7) (b3_2 G) b2_9 (b9_0 G b0_9))
              · rcases e5 G with r0_7|b0_7
                · rcases e25 G with r2_9|b2_9
                  · exact Or.inl (fast9 363252352545 0 1 6 8 9 2 4 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_8 (r8_9 G) (r9_2 G r2_9) r2_4 (r4_5 G) r5_7 (r7_0 G r0_7))
                  · exact Or.inr (fast10 130451045124385 0 1 5 4 8 10 11 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 b8_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_9 (b9_0 G b0_9))
                · exact Or.inr (fast10 148870549245985 0 1 5 4 8 9 10 11 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_9 G) b9_10 (b10_11 G) (b11_3 G b3_11) b3_7 (b7_0 G b0_7))
            · rcases e27 G with r2_11|b2_11
              · rcases e17 G with r1_9|b1_9
                · exact Or.inl (fast9 140960917293345 0 1 9 8 6 5 4 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_6 G r6_8) (r6_5 G r5_6) (r5_4 G) r4_11 (r11_2 G r2_11) (r2_0 G r0_2))
                · rcases e24 G with r2_8|b2_8
                  · rcases e12 G with r1_4|b1_4
                    · rcases e59 G with r9_11|b9_11
                      · exact Or.inl (fast9 141244382775585 0 1 4 5 6 8 9 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_6 r6_8 (r8_9 G) r9_11 (r11_2 G r2_11) (r2_0 G r0_2))
                      · rcases e8 G with r0_10|b0_10
                        · exact Or.inl (fast9 150658951087905 0 1 4 5 6 8 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_6 r6_8 (r8_2 G r2_8) r2_11 (r11_10 G) (r10_0 G r0_10))
                        · rcases e39 G with r4_9|b4_9
                          · rcases e54 G with r7_10|b7_10
                            · exact Or.inl (fast9 148435768641825 0 1 4 5 6 7 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_6 (r6_7 G) r7_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
                            · rcases e30 G with r3_6|b3_6
                              · rcases e18 G with r1_10|b1_10
                                · exact Or.inl (fast9 73667403155745 0 1 10 11 4 5 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) r5_6 (r6_3 G r3_6) (r3_2 G) (r2_0 G r0_2))
                                · rcases e46 G with r5_10|b5_10
                                  · exact Or.inl (fast9 148435233868065 0 1 4 7 6 5 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_7 (r7_6 G) (r6_5 G r5_6) r5_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
                                  · rcases e6 G with r0_8|b0_8
                                    · exact Or.inl (fast9 106141577594145 0 1 6 3 2 11 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_3 G r3_6) (r3_2 G) r2_11 (r11_4 G r4_11) r4_9 (r9_8 G) (r8_0 G r0_8))
                                    · rcases e22 G with r2_6|b2_6
                                      · rcases e50 G with r6_10|b6_10
                                        · exact Or.inl (fast9 148730523355425 0 1 4 9 8 6 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_9 (r9_8 G) (r8_6 G r6_8) r6_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
                                        · exact Or.inr (fast10 130404957847585 0 1 5 7 6 10 11 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_7 (b7_6 G) b6_10 (b10_11 G) (b11_3 G b3_11) b3_9 (b9_8 G) (b8_0 G b0_8))
                                      · exact Or.inr (fast10 11584687601185 0 1 5 7 6 2 3 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_0 G b0_10))
                              · exact Or.inr (fast10 132668405604385 0 1 5 7 6 3 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_7 (b7_6 G) (b6_3 G b3_6) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                          · rcases e22 G with r2_6|b2_6
                            · rcases e5 G with r0_7|b0_7
                              · rcases e30 G with r3_6|b3_6
                                · rcases e45 G with r5_9|b5_9
                                  · exact Or.inl (fast9 436349371425 0 1 4 2 8 9 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) r2_8 (r8_9 G) (r9_5 G r5_9) r5_6 (r6_7 G) (r7_0 G r0_7))
                                  · rcases e18 G with r1_10|b1_10
                                    · exact Or.inl (fast9 73669812970785 0 1 10 11 2 3 6 4 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) r3_6 (r6_4 G r4_6) r4_7 (r7_0 G r0_7))
                                    · rcases e54 G with r7_10|b7_10
                                      · exact Or.inl (fast9 131943899530785 0 1 4 5 6 2 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_6 (r6_2 G r2_6) r2_11 (r11_10 G) (r10_7 G r7_10) (r7_0 G r0_7))
                                      · rcases e49 G with r6_9|b6_9
                                        · exact Or.inl (fast9 70878100653345 0 1 4 11 2 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_11 (r11_2 G r2_11) r2_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_0 G r0_7))
                                        · exact Or.inr (fast10 169670371213345 0 1 5 4 9 6 7 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_6 G b6_9) (b6_7 G) (b7_3 G b3_7) b3_11 (b11_10 G) (b10_0 G b0_10))
                                · exact Or.inr (fast10 132668405604385 0 1 5 7 6 3 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_7 (b7_6 G) (b6_3 G b3_6) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                              · exact Or.inr (fast10 148806124736545 0 1 5 4 9 8 10 11 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_8 G) b8_10 (b10_11 G) (b11_3 G b3_11) b3_7 (b7_0 G b0_7))
                            · exact Or.inr (fast10 11584687601185 0 1 5 7 6 2 3 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_0 G b0_10))
                    · exact Or.inr (fast10 132668591398945 0 1 4 5 7 3 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_7 (b7_3 G b3_7) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                  · rcases e54 G with r7_10|b7_10
                    · exact Or.inl (fast9 148435735218465 0 1 6 5 4 7 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_5 G r5_6) (r5_4 G) r4_7 r7_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
                    · exact Or.inr (fast10 111777600796705 0 1 5 7 10 11 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_7 b7_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_8 (b8_9 G) (b9_0 G b0_9))
              · exact Or.inr (fast10 132668321715745 0 1 5 7 3 2 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_7 (b7_3 G b3_7) (b3_2 G) b2_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
      · rcases e46 G with r5_10|b5_10
        · rcases e21 G with r2_5|b2_5
          · exact Or.inl (fast9 113250830453025 0 1 6 7 4 11 10 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_4 G r4_7) r4_11 (r11_10 G) (r10_5 G r5_10) (r5_2 G r2_5) (r2_0 G r0_2))
          · rcases e55 G with r7_11|b7_11
            · exact Or.inl (fast9 94559131928865 0 1 6 7 11 10 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) (r4_2 G r2_4) (r2_0 G r0_2))
            · exact Or.inr (fast10 132668858586145 0 1 5 2 3 7 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_2 G b2_5) (b2_3 G) b3_7 b7_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
        · exact Or.inr (fast10 93086842642465 0 1 5 10 11 3 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_10 (b10_11 G) (b11_3 G b3_11) b3_7 (b7_6 G) b6_8 (b8_9 G) (b9_0 G b0_9))
  · rcases e26 G with r2_10|b2_10
    · rcases e48 G with r6_8|b6_8
      · rcases e55 G with r7_11|b7_11
        · exact Or.inl (fast9 131943060801825 0 1 6 5 4 7 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_5 G r5_6) (r5_4 G) r4_7 r7_11 (r11_10 G) (r10_2 G r2_10) (r2_0 G r0_2))
        · rcases e21 G with r2_5|b2_5
          · rcases e59 G with r9_11|b9_11
            · exact Or.inl (fast9 151141059068160 2 5 4 7 6 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_5 (r5_4 G) r4_7 (r7_6 G) r6_8 (r8_9 G) r9_11 (r11_10 G) (r10_2 G r2_10))
            · rcases e28 G with r3_4|b3_4
              · rcases e17 G with r1_9|b1_9
                · exact Or.inl (fast9 223428970785 0 1 9 8 6 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_6 G r6_8) (r6_5 G r5_6) (r5_4 G) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
                · rcases e24 G with r2_8|b2_8
                  · rcases e53 G with r7_9|b7_9
                    · exact Or.inl (fast9 517061544225 0 1 6 5 4 7 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_5 G r5_6) (r5_4 G) r4_7 r7_9 (r9_8 G) (r8_2 G r2_8) (r2_0 G r0_2))
                    · rcases e1 G with r0_3|b0_3
                      · rcases e33 G with r3_9|b3_9
                        · exact Or.inl (fast9 579876460065 0 1 6 4 5 2 8 9 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5) r2_8 (r8_9 G) (r9_3 G r3_9) (r3_0 G r0_3))
                        · rcases e50 G with r6_10|b6_10
                          · rcases e19 G with r1_11|b1_11
                            · exact Or.inl (fast9 57174696302625 0 1 11 10 6 4 5 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_6 G r6_10) (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5) (r2_3 G) (r3_0 G r0_3))
                            · rcases e9 G with r0_11|b0_11
                              · exact Or.inl (fast9 167125822301985 0 1 6 5 4 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_5 G r5_6) (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_10 (r10_11 G) (r11_0 G r0_11))
                              · rcases e45 G with r5_9|b5_9
                                · exact Or.inl (fast9 442437507105 0 1 6 4 5 9 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) r5_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) (r3_0 G r0_3))
                                · rcases e40 G with r4_10|b4_10
                                  · rcases e57 G with r8_11|b8_11
                                    · exact Or.inl (fast9 111080789809185 0 1 6 4 10 11 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) r4_10 (r10_11 G) (r11_8 G r8_11) (r8_2 G r2_8) (r2_3 G) (r3_0 G r0_3))
                                    · rcases e58 G with r9_10|b9_10
                                      · exact Or.inl (fast9 5939990403105 0 1 6 4 10 9 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) r4_10 (r10_9 G r9_10) (r9_8 G) (r8_2 G r2_8) (r2_3 G) (r3_0 G r0_3))
                                      · rcases e15 G with r1_7|b1_7
                                        · exact Or.inl (fast9 30976284705 0 1 7 4 5 6 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_4 G r4_7) (r4_5 G) r5_6 r6_8 (r8_2 G r2_8) (r2_3 G) (r3_0 G r0_3))
                                        · rcases e22 G with r2_6|b2_6
                                          · rcases e47 G with r5_11|b5_11
                                            · exact Or.inl (fast9 111050732639265 0 1 6 2 10 11 5 4 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) r2_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) (r4_3 G r3_4) (r3_0 G r0_3))
                                            · rcases e25 G with r2_9|b2_9
                                              · exact Or.inl (fast9 360835487265 0 1 6 8 9 2 5 4 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_8 (r8_9 G) (r9_2 G r2_9) r2_5 (r5_4 G) (r4_3 G r3_4) (r3_0 G r0_3))
                                              · exact Or.inr (fast10 76375795144720 1 5 4 11 10 8 9 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_7 (b7_1 G b1_7))
                                          · exact Or.inr (fast10 88650678560545 0 1 5 4 11 3 2 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_3 G b3_11) (b3_2 G) b2_6 (b6_7 G) b7_9 (b9_0 G b0_9))
                                  · rcases e25 G with r2_9|b2_9
                                    · exact Or.inl (fast9 360835487265 0 1 6 8 9 2 5 4 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_8 (r8_9 G) (r9_2 G r2_9) r2_5 (r5_4 G) (r4_3 G r3_4) (r3_0 G r0_3))
                                    · exact Or.inr (fast10 181926228170785 0 1 5 4 10 8 9 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_11 (b11_0 G b0_11))
                          · exact Or.inr (fast10 97484604178465 0 1 5 4 11 7 6 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_7 G b7_11) (b7_6 G) b6_10 (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                      · exact Or.inr (fast10 95140239941665 0 1 5 4 11 10 8 9 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_7 G b7_9) (b7_3 G b3_7) (b3_0 G b0_3))
                  · exact Or.inr (fast10 88688393746465 0 1 5 4 11 7 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_7 G b7_11) (b7_3 G b3_7) (b3_2 G) b2_8 (b8_9 G) (b9_0 G b0_9))
              · exact Or.inr (fast10 132668858847265 0 1 5 4 3 7 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) b3_7 b7_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
          · exact Or.inr (fast10 132668858586145 0 1 5 2 3 7 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_2 G b2_5) (b2_3 G) b3_7 b7_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
      · exact Or.inr (fast10 88688796393505 0 1 5 4 11 3 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_3 G b3_11) b3_7 (b7_6 G) b6_8 (b8_9 G) (b9_0 G b0_9))
    · exact Or.inr (fast10 97482876151585 0 1 5 4 11 3 2 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_3 G b3_11) (b3_2 G) b2_10 (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))

theorem b910_156 (r0_2 : G.red 0 2) (r4_6 : G.red 4 6) (b1_5 : G.blue 1 5) (b3_7 : G.blue 3 7) (b8_10 : G.blue 8 10) (b0_9 : G.blue 0 9) (b3_11 : G.blue 3 11) (r2_4 : G.red 2 4) (r5_6 : G.red 5 6) (r4_7 : G.red 4 7) (b1_6 : G.blue 1 6) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e55 G with r7_11|b7_11
  · rcases e39 G with r4_9|b4_9
    · rcases e27 G with r2_11|b2_11
      · rcases e16 G with r1_8|b1_8
        · exact Or.inl (fast9 141027231205665 0 1 8 9 4 6 7 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_4 G r4_9) r4_6 (r6_7 G) r7_11 (r11_2 G r2_11) (r2_0 G r0_2))
        · rcases e40 G with r4_10|b4_10
          · rcases e32 G with r3_8|b3_8
            · exact Or.inl (fast9 158619708760320 2 3 8 9 4 5 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) r5_6 (r6_7 G) r7_11 (r11_2 G r2_11))
            · rcases e23 G with r2_7|b2_7
              · rcases e17 G with r1_9|b1_9
                · exact Or.inl (fast9 140945632004385 0 1 9 4 5 6 7 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_4 G r4_9) (r4_5 G) r5_6 (r6_7 G) r7_11 (r11_2 G r2_11) (r2_0 G r0_2))
                · rcases e6 G with r0_8|b0_8
                  · exact Or.inl (fast9 53366133031425 0 2 11 7 6 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_11 (r11_7 G r7_11) (r7_6 G) (r6_5 G r5_6) (r5_4 G) r4_9 (r9_8 G) (r8_0 G r0_8))
                  · rcases e25 G with r2_9|b2_9
                    · rcases e18 G with r1_10|b1_10
                      · exact Or.inl (fast9 144038008457505 0 1 10 4 5 6 7 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_4 G r4_10) (r4_5 G) r5_6 (r6_7 G) r7_11 (r11_2 G r2_11) (r2_0 G r0_2))
                      · rcases e44 G with r5_8|b5_8
                        · exact Or.inl (fast9 74321564401920 2 4 10 11 7 6 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_4 r4_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_5 G r5_6) r5_8 (r8_9 G) (r9_2 G r2_9))
                        · rcases e46 G with r5_10|b5_10
                          · rcases e48 G with r6_8|b6_8
                            · exact Or.inl (fast9 93013543092480 2 4 5 10 11 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_4 (r4_5 G) r5_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) r6_8 (r8_9 G) (r9_2 G r2_9))
                            · rcases e28 G with r3_4|b3_4
                              · rcases e19 G with r1_11|b1_11
                                · exact Or.inl (fast9 52777722546465 0 1 11 7 6 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_7 G r7_11) (r7_6 G) (r6_5 G r5_6) (r5_4 G) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
                                · rcases e57 G with r8_11|b8_11
                                  · exact Or.inl (fast9 123799836238080 2 3 4 5 6 7 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 (r4_5 G) r5_6 (r6_7 G) r7_11 (r11_8 G r8_11) (r8_9 G) (r9_2 G r2_9))
                                  · rcases e2 G with r0_4|b0_4
                                    · rcases e15 G with r1_7|b1_7
                                      · exact Or.inl (fast9 148434948786465 0 1 7 6 4 5 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
                                      · rcases e21 G with r2_5|b2_5
                                        · rcases e52 G with r7_8|b7_8
                                          · exact Or.inl (fast9 113474387116545 0 2 9 8 7 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_9 (r9_8 G) (r8_7 G r7_8) r7_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) (r4_0 G r0_4))
                                          · rcases e11 G with r1_3|b1_3
                                            · exact Or.inl (fast9 129744525407265 0 1 3 2 5 10 11 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_5 r5_10 (r10_11 G) (r11_7 G r7_11) (r7_4 G r4_7) (r4_0 G r0_4))
                                            · rcases e29 G with r3_5|b3_5
                                              · exact Or.inl (fast9 131943094628865 0 2 3 5 6 7 11 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_5 r5_6 (r6_7 G) r7_11 (r11_10 G) (r10_4 G r4_10) (r4_0 G r0_4))
                                              · rcases e41 G with r4_11|b4_11
                                                · rcases e12 G with r1_4|b1_4
                                                  · exact Or.inl (fast9 113251115534625 0 1 4 6 7 11 10 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) r7_11 (r11_10 G) (r10_5 G r5_10) (r5_2 G r2_5) (r2_0 G r0_2))
                                                  · rcases e49 G with r6_9|b6_9
                                                    · exact Or.inl (fast9 113457274356225 0 2 9 6 7 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_9 (r9_6 G r6_9) (r6_7 G) r7_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) (r4_0 G r0_4))
                                                    · exact Or.inr (fast10 186334307303440 1 4 5 3 7 6 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_5 G) (b5_3 G b3_5) b3_7 (b7_6 G) b6_9 (b9_8 G) b8_10 (b10_11 G) (b11_1 G b1_11))
                                                · exact Or.inr (fast10 88688796393505 0 1 5 4 11 3 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_3 G b3_11) b3_7 (b7_6 G) b6_8 (b8_9 G) (b9_0 G b0_9))
                                        · rcases e8 G with r0_10|b0_10
                                          · exact Or.inl (fast9 150635078234625 0 2 3 4 5 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_4 (r4_5 G) r5_6 (r6_7 G) r7_11 (r11_10 G) (r10_0 G r0_10))
                                          · exact Or.inr (fast10 169360881636385 0 1 5 2 3 7 6 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_2 G b2_5) (b2_3 G) b3_7 (b7_6 G) b6_8 b8_11 (b11_10 G) (b10_0 G b0_10))
                                    · exact Or.inr (fast10 113285191585825 0 1 6 7 3 11 10 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_5 G b5_8) (b5_4 G) (b4_0 G b0_4))
                              · rcases e9 G with r0_11|b0_11
                                · rcases e50 G with r6_10|b6_10
                                  · rcases e15 G with r1_7|b1_7
                                    · exact Or.inl (fast9 167126696789025 0 1 7 2 4 5 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) r2_4 (r4_5 G) r5_6 r6_10 (r10_11 G) (r11_0 G r0_11))
                                    · rcases e43 G with r5_7|b5_7
                                      · exact Or.inl (fast9 167333659410945 0 2 9 4 5 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_9 (r9_4 G r4_9) (r4_5 G) r5_7 (r7_6 G) r6_10 (r10_11 G) (r11_0 G r0_11))
                                      · exact Or.inr (fast10 150677172416545 0 1 6 7 5 4 3 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) (b4_3 G b3_4) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))
                                  · exact Or.inr (fast10 9523673976865 0 1 5 4 3 7 6 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) b3_7 (b7_6 G) b6_10 (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                                · exact Or.inr (fast10 185853556314145 0 1 5 4 3 7 6 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) b3_7 (b7_6 G) b6_8 b8_10 (b10_11 G) (b11_0 G b0_11))
                          · exact Or.inr (fast10 113976679616545 0 1 6 7 3 11 10 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) b3_11 (b11_10 G) (b10_5 G b5_10) b5_8 (b8_9 G) (b9_0 G b0_9))
                    · rcases e46 G with r5_10|b5_10
                      · rcases e28 G with r3_4|b3_4
                        · rcases e18 G with r1_10|b1_10
                          · exact Or.inl (fast9 144038008457505 0 1 10 4 5 6 7 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_4 G r4_10) (r4_5 G) r5_6 (r6_7 G) r7_11 (r11_2 G r2_11) (r2_0 G r0_2))
                          · rcases e9 G with r0_11|b0_11
                            · exact Or.inl (fast9 167127217877505 0 2 3 4 7 6 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_4 r4_7 (r7_6 G) (r6_5 G r5_6) r5_10 (r10_11 G) (r11_0 G r0_11))
                            · exact Or.inr (fast10 186333985265185 0 1 6 7 3 2 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                        · rcases e9 G with r0_11|b0_11
                          · rcases e50 G with r6_10|b6_10
                            · rcases e47 G with r5_11|b5_11
                              · rcases e11 G with r1_3|b1_3
                                · exact Or.inl (fast9 158331945956385 0 1 3 2 4 5 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_4 (r4_5 G) r5_6 (r6_7 G) r7_11 (r11_0 G r0_11))
                                · rcases e33 G with r3_9|b3_9
                                  · exact Or.inl (fast9 158606823862785 0 2 3 9 4 5 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_9 (r9_4 G r4_9) (r4_5 G) r5_6 (r6_7 G) r7_11 (r11_0 G r0_11))
                                  · rcases e24 G with r2_8|b2_8
                                    · exact Or.inl (fast9 158619708752385 0 2 8 9 4 5 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) r5_6 (r6_7 G) r7_11 (r11_0 G r0_11))
                                    · rcases e15 G with r1_7|b1_7
                                      · exact Or.inl (fast9 167126696789025 0 1 7 2 4 5 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) r2_4 (r4_5 G) r5_6 r6_10 (r10_11 G) (r11_0 G r0_11))
                                      · rcases e18 G with r1_10|b1_10
                                        · exact Or.inl (fast9 161630194501665 0 1 10 4 5 6 7 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_4 G r4_10) (r4_5 G) r5_6 (r6_7 G) (r7_2 G r2_7) r2_11 (r11_0 G r0_11))
                                        · rcases e48 G with r6_8|b6_8
                                          · exact Or.inl (fast9 158764347359745 0 2 7 6 8 9 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_7 (r7_6 G) r6_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) r5_11 (r11_0 G r0_11))
                                          · exact Or.inr (fast10 130451914131745 0 1 7 6 8 10 11 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_8 b8_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_9 (b9_0 G b0_9))
                              · exact Or.inr (fast10 150677174505505 0 1 6 7 3 4 5 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) b3_4 (b4_5 G) b5_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))
                            · exact Or.inr (fast10 9523673976865 0 1 5 4 3 7 6 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) b3_7 (b7_6 G) b6_10 (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                          · exact Or.inr (fast10 186332864599585 0 1 5 4 3 2 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                      · rcases e4 G with r0_6|b0_6
                        · rcases e12 G with r1_4|b1_4
                          · rcases e50 G with r6_10|b6_10
                            · exact Or.inl (fast9 129744607840545 0 1 4 5 6 10 11 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_6 r6_10 (r10_11 G) (r11_7 G r7_11) (r7_2 G r2_7) (r2_0 G r0_2))
                            · exact Or.inr (fast10 5061169149985 0 1 5 10 6 7 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_10 (b10_6 G b6_10) (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_9 (b9_8 G) (b8_0 G b0_8))
                          · exact Or.inr (fast10 111712103790625 0 1 4 5 10 11 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_9 (b9_8 G) (b8_0 G b0_8))
                        · exact Or.inr (fast10 4834425079585 0 1 5 10 8 9 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_10 (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_7 (b7_6 G) (b6_0 G b0_6))
              · exact Or.inr (fast10 132668368905505 0 1 6 7 2 3 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
          · rcases e24 G with r2_8|b2_8
            · rcases e45 G with r5_9|b5_9
              · rcases e49 G with r6_9|b6_9
                · rcases e34 G with r3_10|b3_10
                  · exact Or.inl (fast9 74257039499520 2 3 10 11 7 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_11 G) (r11_7 G r7_11) (r7_4 G r4_7) (r4_5 G) r5_9 (r9_8 G) (r8_2 G r2_8))
                  · rcases e18 G with r1_10|b1_10
                    · exact Or.inl (fast9 74184017709345 0 1 10 11 7 4 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_7 G r7_11) (r7_4 G r4_7) r4_9 (r9_8 G) (r8_2 G r2_8) (r2_0 G r0_2))
                    · rcases e8 G with r0_10|b0_10
                      · exact Or.inl (fast9 150978674491905 0 2 4 5 9 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_4 (r4_5 G) r5_9 (r9_6 G r6_9) (r6_7 G) r7_11 (r11_10 G) (r10_0 G r0_10))
                      · rcases e44 G with r5_8|b5_8
                        · rcases e19 G with r1_11|b1_11
                          · exact Or.inl (fast9 53293034572065 0 1 11 7 4 5 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_7 G r7_11) (r7_4 G r4_7) (r4_5 G) r5_9 (r9_8 G) (r8_2 G r2_8) (r2_0 G r0_2))
                          · rcases e15 G with r1_7|b1_7
                            · exact Or.inl (fast9 516307552545 0 1 7 4 5 6 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_4 G r4_7) (r4_5 G) r5_6 r6_9 (r9_8 G) (r8_2 G r2_8) (r2_0 G r0_2))
                            · rcases e29 G with r3_5|b3_5
                              · exact Or.inl (fast9 158692720124160 2 3 5 8 9 4 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 r5_8 (r8_9 G) (r9_4 G r4_9) r4_6 (r6_7 G) r7_11 (r11_2 G r2_11))
                              · exact Or.inr (fast10 9523073339425 0 1 6 7 3 5 4 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) b3_5 (b5_4 G) b4_10 (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                        · exact Or.inr (fast10 7324052181025 0 1 6 7 3 10 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) b3_10 (b10_4 G b4_10) (b4_5 G) b5_8 (b8_9 G) (b9_0 G b0_9))
                · exact Or.inr (fast10 111740171087905 0 1 5 4 10 11 3 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_11 G) (b11_3 G b3_11) b3_7 (b7_6 G) b6_9 (b9_0 G b0_9))
              · exact Or.inr (fast10 113938026483745 0 1 6 7 3 11 10 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) b3_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_9 (b9_0 G b0_9))
            · exact Or.inr (fast10 111776527317025 0 1 5 4 10 11 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_8 (b8_9 G) (b9_0 G b0_9))
      · exact Or.inr (fast10 132668368901665 0 1 6 7 3 2 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
    · exact Or.inr (fast10 130041310838800 1 5 4 9 8 10 11 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_9 (b9_8 G) b8_10 (b10_11 G) (b11_3 G b3_11) b3_7 (b7_6 G) (b6_1 G b1_6))
  · rcases e28 G with r3_4|b3_4
    · rcases e45 G with r5_9|b5_9
      · rcases e26 G with r2_10|b2_10
        · rcases e38 G with r4_8|b4_8
          · rcases e16 G with r1_8|b1_8
            · exact Or.inl (fast9 287869208865 0 1 8 9 5 6 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_5 G r5_9) r5_6 (r6_4 G r4_6) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
            · rcases e25 G with r2_9|b2_9
              · rcases e15 G with r1_7|b1_7
                · exact Or.inl (fast9 580698638625 0 1 7 6 5 4 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_5 G r5_6) (r5_4 G) r4_8 (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
                · rcases e51 G with r6_11|b6_11
                  · exact Or.inl (fast9 150993994195200 2 3 4 8 9 5 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 r4_8 (r8_9 G) (r9_5 G r5_9) r5_6 r6_11 (r11_10 G) (r10_2 G r2_10))
                  · rcases e29 G with r3_5|b3_5
                    · rcases e2 G with r0_4|b0_4
                      · rcases e57 G with r8_11|b8_11
                        · exact Or.inl (fast9 151075547193600 2 3 4 6 5 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 r4_6 (r6_5 G r5_6) r5_9 (r9_8 G) r8_11 (r11_10 G) (r10_2 G r2_10))
                        · rcases e54 G with r7_10|b7_10
                          · exact Or.inl (fast9 10258653323520 2 3 4 8 9 5 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 r4_8 (r8_9 G) (r9_5 G r5_9) r5_6 (r6_7 G) r7_10 (r10_2 G r2_10))
                          · rcases e10 G with r1_2|b1_2
                            · rcases e5 G with r0_7|b0_7
                              · exact Or.inl (fast9 444803334945 0 1 2 3 5 9 8 4 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 r5_9 (r9_8 G) (r8_4 G r4_8) r4_7 (r7_0 G r0_7))
                              · rcases e41 G with r4_11|b4_11
                                · rcases e24 G with r2_8|b2_8
                                  · exact Or.inl (fast9 363049059105 0 1 2 8 9 5 6 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_8 (r8_9 G) (r9_5 G r5_9) r5_6 (r6_7 G) (r7_4 G r4_7) (r4_0 G r0_4))
                                  · exact Or.inr (fast10 111777647982625 0 1 6 7 10 11 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_8 (b8_9 G) (b9_0 G b0_9))
                                · exact Or.inr (fast10 97484855836705 0 1 5 4 11 6 7 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_6 G b6_11) (b6_7 G) b7_10 (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                            · exact Or.inr (fast10 132668687663905 0 1 2 3 7 6 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 (b7_6 G) b6_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                      · exact Or.inr (fast10 132668942581825 0 4 5 1 6 7 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) (b5_1 G b1_5) b1_6 (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                    · exact Or.inr (fast10 132668690808865 0 1 5 3 7 6 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_3 G b3_5) b3_7 (b7_6 G) b6_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
              · rcases e51 G with r6_11|b6_11
                · exact Or.inl (fast9 150993994195200 2 3 4 8 9 5 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 r4_8 (r8_9 G) (r9_5 G r5_9) r5_6 r6_11 (r11_10 G) (r10_2 G r2_10))
                · exact Or.inr (fast10 93061036149025 0 1 8 10 11 6 7 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 b8_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_9 (b9_0 G b0_9))
          · rcases e4 G with r0_6|b0_6
            · rcases e25 G with r2_9|b2_9
              · rcases e16 G with r1_8|b1_8
                · exact Or.inl (fast9 287922677025 0 1 8 9 2 3 4 5 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_4 (r4_5 G) r5_6 (r6_0 G r0_6))
                · rcases e46 G with r5_10|b5_10
                  · rcases e57 G with r8_11|b8_11
                    · exact Or.inl (fast9 94781497147905 0 2 9 8 11 10 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_9 (r9_8 G) r8_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) r4_6 (r6_0 G r0_6))
                    · rcases e19 G with r1_11|b1_11
                      · exact Or.inl (fast9 57174764512545 0 1 11 10 2 3 4 5 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_2 G r2_10) (r2_3 G) r3_4 (r4_5 G) r5_6 (r6_0 G r0_6))
                      · rcases e27 G with r2_11|b2_11
                        · rcases e52 G with r7_8|b7_8
                          · exact Or.inl (fast9 444685627905 0 2 3 4 5 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_4 (r4_5 G) r5_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_0 G r0_6))
                          · rcases e58 G with r9_10|b9_10
                            · exact Or.inl (fast9 57520507257345 0 2 11 10 9 5 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_11 (r11_10 G) (r10_9 G r9_10) (r9_5 G r5_9) (r5_4 G) r4_7 (r7_6 G) (r6_0 G r0_6))
                            · exact Or.inr (fast10 130105735348240 1 5 4 8 9 10 11 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_8 (b8_9 G) b9_10 (b10_11 G) (b11_3 G b3_11) b3_7 (b7_6 G) (b6_1 G b1_6))
                        · exact Or.inr (fast10 132668368901665 0 1 6 7 3 2 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                  · exact Or.inr (fast10 95284981399585 0 1 6 7 11 10 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_8 (b8_9 G) (b9_0 G b0_9))
              · exact Or.inr (fast10 130451045124385 0 1 5 4 8 10 11 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 b8_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_9 (b9_0 G b0_9))
            · exact Or.inr (fast10 129766434045985 0 1 5 4 8 10 11 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 b8_10 (b10_11 G) (b11_3 G b3_11) b3_7 (b7_6 G) (b6_0 G b0_6))
        · exact Or.inr (fast10 97483996817185 0 1 6 7 11 3 2 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_3 G b3_11) (b3_2 G) b2_10 (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
      · rcases e46 G with r5_10|b5_10
        · rcases e27 G with r2_11|b2_11
          · rcases e12 G with r1_4|b1_4
            · exact Or.inl (fast9 148435233868065 0 1 4 7 6 5 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_7 (r7_6 G) (r6_5 G r5_6) r5_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
            · exact Or.inr (fast10 130041311821840 1 4 5 9 8 10 11 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_3 G b3_11) b3_7 (b7_6 G) (b6_1 G b1_6))
          · exact Or.inr (fast10 132668368901665 0 1 6 7 3 2 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
        · rcases e24 G with r2_8|b2_8
          · rcases e27 G with r2_11|b2_11
            · rcases e4 G with r0_6|b0_6
              · rcases e39 G with r4_9|b4_9
                · rcases e40 G with r4_10|b4_10
                  · rcases e23 G with r2_7|b2_7
                    · rcases e17 G with r1_9|b1_9
                      · exact Or.inl (fast9 111259131578145 0 1 9 4 10 11 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_4 G r4_9) r4_10 (r10_11 G) (r11_2 G r2_11) r2_7 (r7_6 G) (r6_0 G r0_6))
                      · rcases e16 G with r1_8|b1_8
                        · exact Or.inl (fast9 94571044733985 0 1 8 2 11 10 4 5 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) r2_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) r5_6 (r6_0 G r0_6))
                        · rcases e11 G with r1_3|b1_3
                          · exact Or.inl (fast9 433951552545 0 1 3 2 8 9 4 5 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) r5_6 (r6_0 G r0_6))
                          · rcases e6 G with r0_8|b0_8
                            · exact Or.inl (fast9 95147249828865 0 6 7 2 11 10 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_7 G) (r7_2 G r2_7) r2_11 (r11_10 G) (r10_4 G r4_10) r4_9 (r9_8 G) (r8_0 G r0_8))
                            · exact Or.inr (fast10 113912255107105 0 1 6 7 3 11 10 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) b3_11 (b11_10 G) (b10_5 G b5_10) b5_9 (b9_8 G) (b8_0 G b0_8))
                    · exact Or.inr (fast10 132629723637025 0 1 6 7 2 3 11 10 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_11 (b11_10 G) (b10_5 G b5_10) b5_9 (b9_0 G b0_9))
                  · exact Or.inr (fast10 113938026483745 0 1 6 7 3 11 10 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) b3_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_9 (b9_0 G b0_9))
                · exact Or.inr (fast10 113938025500705 0 1 6 7 3 11 10 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) b3_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_9 (b9_0 G b0_9))
              · exact Or.inr (fast10 130041311690785 0 1 5 9 8 10 11 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_3 G b3_11) b3_7 (b7_6 G) (b6_0 G b0_6))
            · exact Or.inr (fast10 132629723633185 0 1 6 7 3 2 11 10 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_11 (b11_10 G) (b10_5 G b5_10) b5_9 (b9_0 G b0_9))
          · exact Or.inr (fast10 93086439995425 0 1 5 10 11 7 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_10 (b10_11 G) (b11_7 G b7_11) (b7_3 G b3_7) (b3_2 G) b2_8 (b8_9 G) (b9_0 G b0_9))
    · exact Or.inr (fast10 132668858847265 0 1 5 4 3 7 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) b3_7 b7_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))

theorem b910_157 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (r1_9 : G.red 1 9) (r3_11 : G.red 3 11) (r0_5 : G.red 0 5) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e28 G with r3_4|b3_4
  · exact Or.inl (fast9 111274022694945 0 1 9 8 10 11 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_11 G) (r11_3 G r3_11) r3_4 (r4_5 G) (r5_0 G r0_5))
  · rcases e39 G with r4_9|b4_9
    · exact Or.inl (fast9 76373118431745 0 2 3 11 10 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_4 G r4_9) (r4_5 G) (r5_0 G r0_5))
    · rcases e21 G with r2_5|b2_5
      · exact Or.inl (fast9 111274022172705 0 1 9 8 10 11 3 2 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_5 (r5_0 G r0_5))
      · rcases e52 G with r7_8|b7_8
        · rcases e37 G with r4_7|b4_7
          · exact Or.inl (fast9 75893961142785 0 2 3 11 10 8 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_7 G r7_8) (r7_4 G r4_7) (r4_5 G) (r5_0 G r0_5))
          · rcases e51 G with r6_11|b6_11
            · exact Or.inl (fast9 123370083485985 0 1 9 8 7 6 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) r6_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
            · rcases e8 G with r0_10|b0_10
              · rcases e30 G with r3_6|b3_6
                · exact Or.inl (fast9 150857874173985 0 1 9 8 7 6 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_3 G r3_6) r3_11 (r11_10 G) (r10_0 G r0_10))
                · rcases e18 G with r1_10|b1_10
                  · rcases e22 G with r2_6|b2_6
                    · exact Or.inl (fast9 150784574518800 1 9 8 7 6 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_11 (r11_10 G) (r10_1 G r1_10))
                    · rcases e42 G with r5_6|b5_6
                      · exact Or.inl (fast9 75894094836225 0 2 3 11 10 8 7 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_7 G r7_8) (r7_6 G) (r6_5 G r5_6) (r5_0 G r0_5))
                      · rcases e54 G with r7_10|b7_10
                        · exact Or.inl (fast9 129967052589345 0 1 9 8 7 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_7 G r7_8) r7_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                        · rcases e57 G with r8_11|b8_11
                          · rcases e32 G with r3_8|b3_8
                            · rcases e20 G with r2_4|b2_4
                              · exact Or.inl (fast9 88184278509345 0 1 9 8 11 3 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_11 (r11_3 G r3_11) (r3_2 G) r2_4 (r4_5 G) (r5_0 G r0_5))
                              · rcases e12 G with r1_4|b1_4
                                · exact Or.inl (fast9 94575189832305 0 2 3 8 11 10 1 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 r8_11 (r11_10 G) (r10_1 G r1_10) r1_4 (r4_5 G) (r5_0 G r0_5))
                                · rcases e5 G with r0_7|b0_7
                                  · exact Or.inl (fast9 76384114324065 0 2 3 11 10 1 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_10 G) (r10_1 G r1_10) r1_9 (r9_8 G) (r8_7 G r7_8) (r7_0 G r0_7))
                                  · exact Or.inr (fast10 150635899217185 0 1 4 5 2 3 6 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_6 b6_11 (b11_10 G) (b10_7 G b7_10) (b7_0 G b0_7))
                            · rcases e47 G with r5_11|b5_11
                              · rcases e23 G with r2_7|b2_7
                                · exact Or.inl (fast9 140962178299425 0 1 9 8 7 2 3 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_7 G r7_8) (r7_2 G r2_7) (r2_3 G) r3_11 (r11_5 G r5_11) (r5_0 G r0_5))
                                · exact Or.inr (fast10 150923664236800 2 3 8 9 4 5 6 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_6 b6_11 (b11_10 G) (b10_7 G b7_10) (b7_2 G b2_7))
                              · exact Or.inr (fast10 132231748460800 2 3 8 9 4 5 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_2 G b2_6))
                          · exact Or.inr (fast10 113548359573760 2 3 4 9 8 11 10 7 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 b4_9 (b9_8 G) b8_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_5 G b5_6) (b5_2 G b2_5))
                  · rcases e5 G with r0_7|b0_7
                    · rcases e25 G with r2_9|b2_9
                      · exact Or.inl (fast9 113492631770145 0 1 9 2 3 11 10 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) (r2_3 G) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_7 G r7_8) (r7_0 G r0_7))
                      · rcases e16 G with r1_8|b1_8
                        · rcases e7 G with r0_9|b0_9
                          · rcases e22 G with r2_6|b2_6
                            · exact Or.inl (fast9 150647135565345 0 1 8 7 6 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_7 G r7_8) (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_11 (r11_10 G) (r10_0 G r0_10))
                            · rcases e6 G with r0_8|b0_8
                              · rcases e57 G with r8_11|b8_11
                                · rcases e20 G with r2_4|b2_4
                                  · exact Or.inl (fast9 92371871622945 0 1 8 10 11 3 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_4 (r4_5 G) (r5_0 G r0_5))
                                  · rcases e49 G with r6_9|b6_9
                                    · exact Or.inl (fast9 123378639866145 0 1 9 6 7 8 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) (r6_7 G) r7_8 r8_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                                    · rcases e2 G with r0_4|b0_4
                                      · rcases e42 G with r5_6|b5_6
                                        · exact Or.inl (fast9 70391956058625 0 2 3 11 8 7 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_8 G r8_11) (r8_7 G r7_8) (r7_6 G) (r6_5 G r5_6) (r5_4 G) (r4_0 G r0_4))
                                        · rcases e13 G with r1_5|b1_5
                                          · exact Or.inl (fast9 70802544865905 0 2 3 11 8 9 1 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_8 G r8_11) (r8_9 G) (r9_1 G r1_9) r1_5 (r5_4 G) (r4_0 G r0_4))
                                          · rcases e55 G with r7_11|b7_11
                                            · rcases e24 G with r2_8|b2_8
                                              · rcases e14 G with r1_6|b1_6
                                                · exact Or.inl (fast9 150655691945505 0 1 6 7 8 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_8 (r8_2 G r2_8) (r2_3 G) r3_11 (r11_10 G) (r10_0 G r0_10))
                                                · rcases e50 G with r6_10|b6_10
                                                  · exact Or.inl (fast9 115463619105825 0 1 8 2 3 11 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) (r2_3 G) r3_11 (r11_7 G r7_11) (r7_6 G) r6_10 (r10_0 G r0_10))
                                                  · rcases e29 G with r3_5|b3_5
                                                    · exact Or.inl (fast9 105777805750305 0 1 9 8 7 11 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_7 G r7_8) r7_11 (r11_3 G r3_11) r3_5 (r5_4 G) (r4_0 G r0_4))
                                                    · rcases e38 G with r4_8|b4_8
                                                      · rcases e43 G with r5_7|b5_7
                                                        · exact Or.inl (fast9 105567889216545 0 1 8 2 3 11 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) (r2_3 G) r3_11 (r11_7 G r7_11) (r7_5 G r5_7) (r5_4 G) (r4_0 G r0_4))
                                                        · rcases e58 G with r9_10|b9_10
                                                          · exact Or.inl (fast9 92599495517985 0 1 9 10 11 3 2 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 r9_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_8 (r8_4 G r4_8) (r4_0 G r0_4))
                                                          · rcases e4 G with r0_6|b0_6
                                                            · exact Or.inl (fast9 123370939114785 0 1 9 8 2 3 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) r3_11 (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
                                                            · exact Or.inr (fast10 167606974961185 0 1 5 4 3 2 9 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_9 b9_10 (b10_11 G) (b11_6 G b6_11) (b6_0 G b0_6))
                                                      · exact Or.inr (fast10 169685704472080 1 5 4 8 9 2 3 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_6 b6_11 (b11_10 G) (b10_1 G b1_10))
                                              · exact Or.inr (fast10 169831733347600 1 5 4 3 2 8 9 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_8 (b8_9 G) (b9_6 G b6_9) b6_11 (b11_10 G) (b10_1 G b1_10))
                                            · exact Or.inr (fast10 169739374773520 1 5 4 3 2 9 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_9 (b9_6 G b6_9) (b6_7 G) b7_11 (b11_10 G) (b10_1 G b1_10))
                                      · rcases e55 G with r7_11|b7_11
                                        · rcases e24 G with r2_8|b2_8
                                          · rcases e14 G with r1_6|b1_6
                                            · exact Or.inl (fast9 150655691945505 0 1 6 7 8 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_8 (r8_2 G r2_8) (r2_3 G) r3_11 (r11_10 G) (r10_0 G r0_10))
                                            · rcases e31 G with r3_7|b3_7
                                              · exact Or.inl (fast9 150858310378785 0 1 9 8 2 3 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) r3_7 r7_11 (r11_10 G) (r10_0 G r0_10))
                                              · exact Or.inr (fast10 73668983683105 0 1 10 11 6 7 3 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_5 (b5_4 G) (b4_0 G b0_4))
                                          · exact Or.inr (fast10 74320198657825 0 1 10 11 6 3 2 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_6 G b6_11) (b6_3 G b3_6) (b3_2 G) b2_8 (b8_9 G) (b9_4 G b4_9) (b4_0 G b0_4))
                                        · exact Or.inr (fast10 73668732024865 0 1 10 11 7 6 3 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_5 (b5_4 G) (b4_0 G b0_4))
                                · rcases e14 G with r1_6|b1_6
                                  · exact Or.inl (fast9 129764971022625 0 1 6 7 8 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_8 r8_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                                  · exact Or.inr (fast10 169840225956880 1 6 3 2 5 4 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_3 G b3_6) (b3_2 G) b2_5 (b5_4 G) b4_9 (b9_8 G) b8_11 (b11_10 G) (b10_1 G b1_10))
                              · exact Or.inr (fast10 74328788465185 0 1 10 11 6 2 3 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_6 G b6_11) (b6_2 G b2_6) (b2_3 G) b3_4 b4_9 (b9_8 G) (b8_0 G b0_8))
                          · exact Or.inr (fast10 74354566719265 0 1 10 11 6 3 2 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_6 G b6_11) (b6_3 G b3_6) (b3_2 G) b2_5 (b5_4 G) b4_9 (b9_0 G b0_9))
                        · exact Or.inr (fast10 169541552722960 1 8 9 2 3 4 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_4 b4_7 (b7_6 G) b6_11 (b11_10 G) (b10_1 G b1_10))
                    · exact Or.inr (fast10 73670056306465 0 1 10 11 6 3 2 5 4 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_6 G b6_11) (b6_3 G b3_6) (b3_2 G) b2_5 (b5_4 G) b4_7 (b7_0 G b0_7))
              · rcases e13 G with r1_5|b1_5
                · exact Or.inl (fast9 76373117907585 0 2 3 11 10 8 9 1 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_1 G r1_9) r1_5 (r5_0 G r0_5))
                · exact Or.inr (fast10 169326807503905 0 1 5 2 3 4 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_2 G b2_5) (b2_3 G) b3_4 b4_7 (b7_6 G) b6_11 (b11_10 G) (b10_0 G b0_10))
        · rcases e13 G with r1_5|b1_5
          · exact Or.inl (fast9 76373117907585 0 2 3 11 10 8 9 1 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_1 G r1_9) r1_5 (r5_0 G r0_5))
          · rcases e4 G with r0_6|b0_6
            · rcases e51 G with r6_11|b6_11
              · rcases e7 G with r0_9|b0_9
                · rcases e31 G with r3_7|b3_7
                  · exact Or.inl (fast9 111276311212065 0 1 9 8 10 11 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_11 G) (r11_3 G r3_11) r3_7 (r7_6 G) (r6_0 G r0_6))
                  · rcases e54 G with r7_10|b7_10
                    · exact Or.inl (fast9 78719855112705 0 2 3 11 6 7 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_6 G r6_11) (r6_7 G) r7_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                    · rcases e57 G with r8_11|b8_11
                      · rcases e23 G with r2_7|b2_7
                        · exact Or.inl (fast9 111276277631265 0 1 9 8 10 11 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_2 G r2_7) (r2_0 G r0_2))
                        · rcases e20 G with r2_4|b2_4
                          · exact Or.inl (fast9 88184278509345 0 1 9 8 11 3 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_11 (r11_3 G r3_11) (r3_2 G) r2_4 (r4_5 G) (r5_0 G r0_5))
                          · rcases e50 G with r6_10|b6_10
                            · exact Or.inl (fast9 128866299447585 0 1 9 8 10 6 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_6 G r6_10) r6_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                            · rcases e9 G with r0_11|b0_11
                              · rcases e47 G with r5_11|b5_11
                                · rcases e37 G with r4_7|b4_7
                                  · exact Or.inl (fast9 88186573750305 0 1 9 8 11 5 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_11 (r11_5 G r5_11) (r5_4 G) r4_7 (r7_6 G) (r6_0 G r0_6))
                                  · rcases e32 G with r3_8|b3_8
                                    · rcases e43 G with r5_7|b5_7
                                      · exact Or.inl (fast9 105778760405025 0 1 9 8 3 11 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_3 G r3_8) r3_11 (r11_5 G r5_11) r5_7 (r7_6 G) (r6_0 G r0_6))
                                      · rcases e15 G with r1_7|b1_7
                                        · exact Or.inl (fast9 94588937210145 0 1 7 6 11 10 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_11 (r11_10 G) (r10_8 G r8_10) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                                        · rcases e26 G with r2_10|b2_10
                                          · exact Or.inl (fast9 148657417508385 0 1 9 8 3 2 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) r2_10 (r10_11 G) (r11_5 G r5_11) (r5_0 G r0_5))
                                          · rcases e6 G with r0_8|b0_8
                                            · rcases e11 G with r1_3|b1_3
                                              · exact Or.inl (fast9 148803446387265 0 2 3 1 9 8 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) (r3_1 G r1_3) r1_9 (r9_8 G) r8_10 (r10_11 G) (r11_5 G r5_11) (r5_0 G r0_5))
                                              · exact Or.inr (fast10 4979572679440 1 3 2 10 6 7 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_10 (b10_6 G b6_10) (b6_7 G) b7_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_1 G b1_5))
                                            · exact Or.inr (fast10 663156708385 0 1 5 2 3 7 6 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_2 G b2_5) (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) b4_9 (b9_8 G) (b8_0 G b0_8))
                                    · rcases e59 G with r9_11|b9_11
                                      · rcases e18 G with r1_10|b1_10
                                        · rcases e53 G with r7_9|b7_9
                                          · exact Or.inl (fast9 144398537981985 0 1 10 8 9 7 6 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_9 G) (r9_7 G r7_9) (r7_6 G) r6_11 (r11_5 G r5_11) (r5_0 G r0_5))
                                          · rcases e41 G with r4_11|b4_11
                                            · rcases e43 G with r5_7|b5_7
                                              · exact Or.inl (fast9 111276318523425 0 1 9 8 10 11 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_11 G) (r11_5 G r5_11) r5_7 (r7_6 G) (r6_0 G r0_6))
                                              · rcases e27 G with r2_11|b2_11
                                                · rcases e29 G with r3_5|b3_5
                                                  · exact Or.inl (fast9 111274022176545 0 1 9 8 10 11 2 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) r3_5 (r5_0 G r0_5))
                                                  · rcases e1 G with r0_3|b0_3
                                                    · rcases e38 G with r4_8|b4_8
                                                      · exact Or.inl (fast9 123368647268385 0 1 9 8 4 5 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) r5_11 (r11_2 G r2_11) (r2_3 G) (r3_0 G r0_3))
                                                      · rcases e10 G with r1_2|b1_2
                                                        · exact Or.inl (fast9 130038734783025 0 2 1 9 8 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_1 G r1_2) r1_9 (r9_8 G) r8_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) (r5_0 G r0_5))
                                                        · rcases e19 G with r1_11|b1_11
                                                          · rcases e8 G with r0_10|b0_10
                                                            · rcases e40 G with r4_10|b4_10
                                                              · exact Or.inl (fast9 146458392529185 0 1 9 8 10 4 5 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_4 G r4_10) (r4_5 G) r5_11 (r11_2 G r2_11) (r2_0 G r0_2))
                                                              · exact Or.inr (fast10 9158609416720 1 2 3 8 9 7 6 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) b6_10 (b10_4 G b4_10) (b4_5 G) (b5_1 G b1_5))
                                                            · exact Or.inr (fast10 11504221242145 0 1 2 3 4 8 9 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 b4_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) b6_10 (b10_0 G b0_10))
                                                          · exact Or.inr (fast10 186253270331920 1 2 3 4 8 9 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_4 b4_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) b6_10 (b10_11 G) (b11_1 G b1_11))
                                                    · rcases e19 G with r1_11|b1_11
                                                      · rcases e24 G with r2_8|b2_8
                                                        · exact Or.inl (fast9 123368650597665 0 1 9 8 2 3 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) r3_11 (r11_4 G r4_11) (r4_5 G) (r5_0 G r0_5))
                                                        · exact Or.inr (fast10 517094025505 0 1 5 4 6 7 9 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) (b3_0 G b0_3))
                                                      · exact Or.inr (fast10 57176843790625 0 1 11 10 6 4 5 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_6 G b6_10) (b6_4 G b4_6) (b4_5 G) b5_7 (b7_2 G b2_7) (b2_3 G) (b3_0 G b0_3))
                                                · exact Or.inr (fast10 186107247796480 2 3 8 9 4 5 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_7 (b7_6 G) b6_10 (b10_11 G) (b11_2 G b2_11))
                                            · exact Or.inr (fast10 148723286483200 2 3 8 9 7 6 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) b6_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_2 G b2_5))
                                        · exact Or.inr (fast10 11293769819920 1 5 4 9 8 3 2 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_7 (b7_6 G) b6_10 (b10_1 G b1_10))
                                      · exact Or.inr (fast10 113611425521920 2 3 7 8 9 11 10 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 b7_8 (b8_9 G) b9_11 (b11_10 G) (b10_6 G b6_10) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5))
                                · exact Or.inr (fast10 167423858909440 2 3 4 9 8 7 6 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 b4_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) b6_10 (b10_11 G) (b11_5 G b5_11) (b5_2 G b2_5))
                              · exact Or.inr (fast10 185819733578785 0 1 5 2 3 4 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_2 G b2_5) (b2_3 G) b3_4 b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
                      · rcases e10 G with r1_2|b1_2
                        · rcases e30 G with r3_6|b3_6
                          · exact Or.inl (fast9 113902616593185 0 1 2 3 6 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_6 r6_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                          · exact Or.inr (fast10 111631630147840 2 3 6 7 10 11 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_6 (b6_7 G) b7_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_2 G b2_5))
                        · exact Or.inr (fast10 111631579820560 1 2 3 7 10 11 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_7 b7_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_1 G b1_5))
                · exact Or.inr (fast10 728117957665 0 1 5 2 3 4 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_2 G b2_5) (b2_3 G) b3_4 b4_6 (b6_7 G) b7_8 (b8_9 G) (b9_0 G b0_9))
              · rcases e34 G with r3_10|b3_10
                · rcases e46 G with r5_10|b5_10
                  · rcases e7 G with r0_9|b0_9
                    · rcases e23 G with r2_7|b2_7
                      · exact Or.inl (fast9 5723194943265 0 1 9 8 10 3 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_3 G r3_10) (r3_2 G) r2_7 (r7_6 G) (r6_0 G r0_6))
                      · rcases e37 G with r4_7|b4_7
                        · exact Or.inl (fast9 5723201667105 0 1 9 8 10 5 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_5 G r5_10) (r5_4 G) r4_7 (r7_6 G) (r6_0 G r0_6))
                        · rcases e38 G with r4_8|b4_8
                          · exact Or.inl (fast9 7919926348065 0 1 9 8 4 5 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) r5_10 (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
                          · rcases e11 G with r1_3|b1_3
                            · rcases e20 G with r2_4|b2_4
                              · exact Or.inl (fast9 8349423055905 0 1 3 2 4 5 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_4 (r4_5 G) r5_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                              · rcases e12 G with r1_4|b1_4
                                · exact Or.inl (fast9 8349423055425 0 2 3 1 4 5 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) (r3_1 G r1_3) r1_4 (r4_5 G) r5_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                                · rcases e59 G with r9_11|b9_11
                                  · rcases e41 G with r4_11|b4_11
                                    · exact Or.inl (fast9 127977150492705 0 1 3 10 8 9 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_10 (r10_8 G r8_10) (r8_9 G) r9_11 (r11_4 G r4_11) (r4_5 G) (r5_0 G r0_5))
                                    · rcases e32 G with r3_8|b3_8
                                      · rcases e54 G with r7_10|b7_10
                                        · exact Or.inl (fast9 113612773404705 0 1 3 8 9 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_8 (r8_9 G) r9_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_0 G r0_6))
                                        · rcases e25 G with r2_9|b2_9
                                          · rcases e42 G with r5_6|b5_6
                                            · exact Or.inl (fast9 8066107978785 0 1 3 2 9 8 10 5 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_9 (r9_8 G) r8_10 (r10_5 G r5_10) r5_6 (r6_0 G r0_6))
                                            · rcases e2 G with r0_4|b0_4
                                              · exact Or.inl (fast9 8065957573665 0 1 3 2 9 8 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_9 (r9_8 G) r8_10 (r10_5 G r5_10) (r5_4 G) (r4_0 G r0_4))
                                              · rcases e30 G with r3_6|b3_6
                                                · rcases e43 G with r5_7|b5_7
                                                  · exact Or.inl (fast9 8350832013345 0 1 3 6 7 5 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_6 (r6_7 G) (r7_5 G r5_7) r5_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                                                  · rcases e55 G with r7_11|b7_11
                                                    · exact Or.inl (fast9 113903941988385 0 1 3 6 7 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_6 (r6_7 G) r7_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                                                    · rcases e16 G with r1_8|b1_8
                                                      · exact Or.inl (fast9 132366606550305 0 1 8 3 2 9 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_3 G r3_8) (r3_2 G) r2_9 r9_11 (r11_10 G) (r10_5 G r5_10) (r5_0 G r0_5))
                                                      · rcases e27 G with r2_11|b2_11
                                                        · exact Or.inl (fast9 97199414326305 0 1 3 2 11 9 8 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_11 (r11_9 G r9_11) (r9_8 G) r8_10 (r10_5 G r5_10) (r5_0 G r0_5))
                                                        · exact Or.inr (fast10 129743785203745 0 1 5 6 7 10 11 2 3 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_6 (b6_7 G) b7_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_4 (b4_0 G b0_4))
                                                · exact Or.inr (fast10 654818563105 0 1 5 2 3 6 7 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_2 G b2_5) (b2_3 G) b3_6 (b6_7 G) b7_8 (b8_9 G) (b9_4 G b4_9) (b4_0 G b0_4))
                                          · rcases e19 G with r1_11|b1_11
                                            · exact Or.inl (fast9 132302182036065 0 2 3 8 9 1 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 (r8_9 G) (r9_1 G r1_9) r1_11 (r11_10 G) (r10_5 G r5_10) (r5_0 G r0_5))
                                            · exact Or.inr (fast10 176366542865680 1 5 4 3 2 9 8 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) b6_11 (b11_1 G b1_11))
                                      · rcases e8 G with r0_10|b0_10
                                        · rcases e54 G with r7_10|b7_10
                                          · exact Or.inl (fast9 78436991250465 0 1 3 11 9 8 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_11 (r11_9 G r9_11) (r9_8 G) r8_10 (r10_7 G r7_10) (r7_6 G) (r6_0 G r0_6))
                                          · rcases e49 G with r6_9|b6_9
                                            · rcases e5 G with r0_7|b0_7
                                              · exact Or.inl (fast9 76375658606625 0 1 3 11 10 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_0 G r0_7))
                                              · exact Or.inr (fast10 509645181985 0 1 5 2 3 8 9 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_2 G b2_5) (b2_3 G) b3_8 (b8_9 G) (b9_4 G b4_9) b4_6 (b6_7 G) (b7_0 G b0_7))
                                            · exact Or.inr (fast10 148723538141440 2 3 8 9 6 7 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) b7_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_2 G b2_5))
                                        · exact Or.inr (fast10 169352573965345 0 1 4 2 3 8 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_2 G b2_4) (b2_3 G) b3_8 (b8_7 G b7_8) (b7_6 G) b6_11 (b11_10 G) (b10_0 G b0_10))
                                  · rcases e8 G with r0_10|b0_10
                                    · rcases e31 G with r3_7|b3_7
                                      · exact Or.inl (fast9 111276311212065 0 1 9 8 10 11 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_11 G) (r11_3 G r3_11) r3_7 (r7_6 G) (r6_0 G r0_6))
                                      · rcases e6 G with r0_8|b0_8
                                        · rcases e10 G with r1_2|b1_2
                                          · exact Or.inl (fast9 74255691699825 0 5 10 11 3 2 1 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 r5_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) (r2_1 G r1_2) r1_9 (r9_8 G) (r8_0 G r0_8))
                                          · exact Or.inr (fast10 106069681058320 1 2 3 7 6 11 9 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_7 (b7_6 G) b6_11 (b11_9 G b9_11) (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_1 G b1_5))
                                        · exact Or.inr (fast10 141400641590305 0 1 4 2 3 7 6 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_2 G b2_4) (b2_3 G) b3_7 (b7_6 G) b6_11 (b11_9 G b9_11) (b9_8 G) (b8_0 G b0_8))
                                    · exact Or.inr (fast10 169906222089505 0 1 4 3 2 7 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_3 G b3_4) (b3_2 G) b2_7 b7_8 (b8_9 G) b9_11 (b11_10 G) (b10_0 G b0_10))
                            · rcases e57 G with r8_11|b8_11
                              · rcases e26 G with r2_10|b2_10
                                · exact Or.inl (fast9 96980371007265 0 1 9 8 11 3 2 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_11 (r11_3 G r3_11) (r3_2 G) r2_10 (r10_5 G r5_10) (r5_0 G r0_5))
                                · exact Or.inr (fast10 92395327267600 1 3 2 10 11 6 7 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) b7_8 (b8_4 G b4_8) (b4_5 G) (b5_1 G b1_5))
                              · exact Or.inr (fast10 106134105563920 1 3 2 7 6 11 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_7 (b7_6 G) b6_11 (b11_8 G b8_11) (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_1 G b1_5))
                    · exact Or.inr (fast10 728117957665 0 1 5 2 3 4 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_2 G b2_5) (b2_3 G) b3_4 b4_6 (b6_7 G) b7_8 (b8_9 G) (b9_0 G b0_9))
                  · exact Or.inr (fast10 150931184492800 2 3 4 9 8 7 6 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 b4_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) b6_11 (b11_10 G) (b10_5 G b5_10) (b5_2 G b2_5))
                · exact Or.inr (fast10 74248805228800 2 3 10 11 6 7 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) b7_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_2 G b2_5))
            · exact Or.inr (fast10 517983327265 0 1 5 2 3 4 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_2 G b2_5) (b2_3 G) b3_4 b4_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))

theorem b910_158 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (r1_9 : G.red 1 9) (r3_11 : G.red 3 11) (b0_5 : G.blue 0 5) (r3_7 : G.red 3 7) (b6_10 : G.blue 6 10) (b0_6 : G.blue 0 6) (b7_11 : G.blue 7 11) (r1_8 : G.red 1 8) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e51 G with r6_11|b6_11
  · exact Or.inl (fast9 92373841381665 0 1 8 10 11 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
  · rcases e23 G with r2_7|b2_7
    · exact Or.inl (fast9 111276160219425 0 1 9 8 10 11 3 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_11 G) (r11_3 G r3_11) r3_7 (r7_2 G r2_7) (r2_0 G r0_2))
    · rcases e28 G with r3_4|b3_4
      · rcases e45 G with r5_9|b5_9
        · rcases e11 G with r1_3|b1_3
          · rcases e41 G with r4_11|b4_11
            · exact Or.inl (fast9 123433070790945 0 1 8 9 5 4 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
            · rcases e18 G with r1_10|b1_10
              · exact Or.inl (fast9 3659318921505 0 1 10 8 9 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
              · rcases e44 G with r5_8|b5_8
                · exact Or.inl (fast9 129970009573665 0 1 9 5 8 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_5 G r5_9) r5_8 r8_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                · rcases e7 G with r0_9|b0_9
                  · exact Or.inl (fast9 92990345797665 0 1 8 10 11 3 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_10 (r10_11 G) (r11_3 G r3_11) r3_4 (r4_5 G) r5_9 (r9_0 G r0_9))
                  · exact Or.inr (fast10 109578918756385 0 1 10 6 7 11 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_6 G b6_10) (b6_7 G) b7_11 (b11_4 G b4_11) (b4_5 G) b5_8 (b8_9 G) (b9_0 G b0_9))
          · exact Or.inr (fast10 113251185144865 0 1 3 2 7 11 10 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_7 b7_11 (b11_10 G) (b10_6 G b6_10) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
        · rcases e18 G with r1_10|b1_10
          · rcases e49 G with r6_9|b6_9
            · exact Or.inl (fast9 3661291882785 0 1 10 8 9 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
            · rcases e38 G with r4_8|b4_8
              · rcases e47 G with r5_11|b5_11
                · exact Or.inl (fast9 92371868420385 0 1 8 10 11 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
                · rcases e46 G with r5_10|b5_10
                  · exact Or.inl (fast9 129755262519585 0 1 8 4 5 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_4 G r4_8) (r4_5 G) r5_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                  · rcases e11 G with r1_3|b1_3
                    · rcases e21 G with r2_5|b2_5
                      · exact Or.inl (fast9 75892080982305 0 1 3 11 10 8 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_11 (r11_10 G) (r10_8 G r8_10) (r8_4 G r4_8) (r4_5 G) (r5_2 G r2_5) (r2_0 G r0_2))
                      · rcases e32 G with r3_8|b3_8
                        · rcases e42 G with r5_6|b5_6
                          · exact Or.inl (fast9 14870153505 0 1 8 4 5 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_4 G r4_8) (r4_5 G) r5_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                          · rcases e43 G with r5_7|b5_7
                            · exact Or.inl (fast9 225224001825 0 1 9 8 4 5 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) r5_7 (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                            · rcases e57 G with r8_11|b8_11
                              · rcases e22 G with r2_6|b2_6
                                · exact Or.inl (fast9 92373874927905 0 1 8 10 11 3 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_10 (r10_11 G) (r11_3 G r3_11) r3_7 (r7_6 G) (r6_2 G r2_6) (r2_0 G r0_2))
                                · rcases e12 G with r1_4|b1_4
                                  · rcases e39 G with r4_9|b4_9
                                    · exact Or.inl (fast9 130038725052705 0 1 4 9 8 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_9 (r9_8 G) r8_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                                    · rcases e48 G with r6_8|b6_8
                                      · exact Or.inl (fast9 73690733644065 0 1 10 11 8 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_8 G r8_11) (r8_6 G r6_8) (r6_7 G) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                                      · rcases e8 G with r0_10|b0_10
                                        · exact Or.inl (fast9 151075474911825 0 2 3 4 1 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_4 (r4_1 G r1_4) r1_9 (r9_8 G) r8_11 (r11_10 G) (r10_0 G r0_10))
                                        · rcases e13 G with r1_5|b1_5
                                          · exact Or.inl (fast9 129763850357025 0 1 5 4 8 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_8 r8_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                                          · exact Or.inr (fast10 169696426197025 0 1 5 4 9 8 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
                                  · rcases e59 G with r9_11|b9_11
                                    · exact Or.inl (fast9 76098231044385 0 1 9 11 10 8 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 r9_11 (r11_10 G) (r10_8 G r8_10) (r8_4 G r4_8) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
                                    · rcases e6 G with r0_8|b0_8
                                      · rcases e1 G with r0_3|b0_3
                                        · rcases e29 G with r3_5|b3_5
                                          · exact Or.inl (fast9 73688761665825 0 1 10 11 8 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_8 G r8_11) (r8_4 G r4_8) (r4_5 G) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
                                          · exact Or.inr (fast10 150635144238625 0 1 4 5 3 2 7 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_7 b7_11 (b11_10 G) (b10_6 G b6_10) (b6_0 G b0_6))
                                        · exact Or.inr (fast10 129744607881505 0 1 4 5 6 10 11 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 b6_10 (b10_11 G) (b11_7 G b7_11) (b7_2 G b2_7) (b2_3 G) (b3_0 G b0_3))
                                      · exact Or.inr (fast10 141400897422625 0 1 4 5 2 6 7 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_2 G b2_5) b2_6 (b6_7 G) b7_11 (b11_9 G b9_11) (b9_8 G) (b8_0 G b0_8))
                              · rcases e25 G with r2_9|b2_9
                                · exact Or.inl (fast9 74247100061985 0 1 10 11 3 4 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_3 G r3_11) r3_4 r4_8 (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
                                · rcases e1 G with r0_3|b0_3
                                  · rcases e10 G with r1_2|b1_2
                                    · rcases e2 G with r0_4|b0_4
                                      · exact Or.inl (fast9 76381698994785 0 2 3 11 10 1 9 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_10 G) (r10_1 G r1_10) r1_9 (r9_8 G) (r8_4 G r4_8) (r4_0 G r0_4))
                                      · exact Or.inr (fast10 92868369844225 0 4 5 10 11 8 9 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) b5_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_2 G b2_9) b2_7 (b7_6 G) (b6_0 G b0_6))
                                    · exact Or.inr (fast10 151076642751265 0 1 2 7 6 9 8 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_7 (b7_6 G) b6_9 (b9_8 G) b8_11 (b11_10 G) (b10_5 G b5_10) (b5_0 G b0_5))
                                  · exact Or.inr (fast10 151076642759425 0 3 2 7 6 9 8 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 (b3_2 G) b2_7 (b7_6 G) b6_9 (b9_8 G) b8_11 (b11_10 G) (b10_5 G b5_10) (b5_0 G b0_5))
                        · exact Or.inr (fast10 167416337670400 2 3 8 9 5 4 6 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 b6_10 (b10_11 G) (b11_7 G b7_11) (b7_2 G b2_7))
                    · exact Or.inr (fast10 113251216602145 0 1 3 2 7 11 10 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_7 b7_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_6 (b6_0 G b0_6))
              · rcases e15 G with r1_7|b1_7
                · rcases e29 G with r3_5|b3_5
                  · rcases e41 G with r4_11|b4_11
                    · exact Or.inl (fast9 92371869403425 0 1 8 10 11 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
                    · rcases e26 G with r2_10|b2_10
                      · rcases e42 G with r5_6|b5_6
                        · exact Or.inl (fast9 131942273018145 0 1 7 6 5 3 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_5 G r5_6) (r5_3 G r3_5) r3_11 (r11_10 G) (r10_2 G r2_10) (r2_0 G r0_2))
                        · rcases e33 G with r3_9|b3_9
                          · rcases e47 G with r5_11|b5_11
                            · exact Or.inl (fast9 131942207277345 0 1 7 3 4 5 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) r3_4 (r4_5 G) r5_11 (r11_10 G) (r10_2 G r2_10) (r2_0 G r0_2))
                            · rcases e24 G with r2_8|b2_8
                              · rcases e2 G with r0_4|b0_4
                                · exact Or.inl (fast9 111063568315425 0 1 8 2 10 11 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) r2_10 (r10_11 G) (r11_3 G r3_11) r3_5 (r5_4 G) (r4_0 G r0_4))
                                · rcases e58 G with r9_10|b9_10
                                  · exact Or.inl (fast9 95074201389345 0 1 7 3 11 10 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) r3_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_2 G r2_8) (r2_0 G r0_2))
                                  · rcases e11 G with r1_3|b1_3
                                    · rcases e13 G with r1_5|b1_5
                                      · exact Or.inl (fast9 9238478084385 0 1 5 4 3 9 8 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_3 G r3_4) r3_9 (r9_8 G) r8_10 (r10_2 G r2_10) (r2_0 G r0_2))
                                      · exact Or.inr (fast10 148870448545825 0 1 5 4 8 9 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_9 G) b9_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                                    · exact Or.inr (fast10 654288827425 0 1 3 2 7 6 4 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_7 (b7_6 G) (b6_4 G b4_6) b4_8 (b8_9 G) (b9_5 G b5_9) (b5_0 G b0_5))
                              · rcases e11 G with r1_3|b1_3
                                · rcases e34 G with r3_10|b3_10
                                  · rcases e19 G with r1_11|b1_11
                                    · rcases e39 G with r4_9|b4_9
                                      · exact Or.inl (fast9 9238479190305 0 1 3 5 4 9 8 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_5 (r5_4 G) r4_9 (r9_8 G) r8_10 (r10_2 G r2_10) (r2_0 G r0_2))
                                      · rcases e8 G with r0_10|b0_10
                                        · rcases e48 G with r6_8|b6_8
                                          · exact Or.inl (fast9 10330268792865 0 1 7 6 8 9 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_10 (r10_0 G r0_10))
                                          · rcases e44 G with r5_8|b5_8
                                            · exact Or.inl (fast9 131954284783905 0 1 8 5 4 3 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_5 G r5_8) (r5_4 G) (r4_3 G r3_4) r3_11 (r11_10 G) (r10_2 G r2_10) (r2_0 G r0_2))
                                            · rcases e12 G with r1_4|b1_4
                                              · exact Or.inl (fast9 9238479067425 0 1 4 5 3 9 8 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) r3_9 (r9_8 G) r8_10 (r10_2 G r2_10) (r2_0 G r0_2))
                                              · rcases e46 G with r5_10|b5_10
                                                · exact Or.inl (fast9 9083863587105 0 1 8 9 3 4 5 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_3 G r3_9) r3_4 (r4_5 G) r5_10 (r10_2 G r2_10) (r2_0 G r0_2))
                                                · exact Or.inr (fast10 148797437181985 0 1 4 8 9 5 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_8 (b8_9 G) (b9_5 G b5_9) b5_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                                        · exact Or.inr (fast10 169623158982145 0 5 4 9 8 2 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) b4_9 (b9_8 G) (b8_2 G b2_8) b2_7 (b7_6 G) b6_11 (b11_10 G) (b10_0 G b0_10))
                                    · exact Or.inr (fast10 53221528963105 0 1 11 4 5 9 8 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_4 G b4_11) (b4_5 G) b5_9 (b9_8 G) (b8_2 G b2_8) b2_7 (b7_6 G) (b6_0 G b0_6))
                                  · exact Or.inr (fast10 148453835629825 0 5 4 8 2 3 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) b4_8 (b8_2 G b2_8) (b2_3 G) b3_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                                · exact Or.inr (fast10 654288827425 0 1 3 2 7 6 4 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_7 (b7_6 G) (b6_4 G b4_6) b4_8 (b8_9 G) (b9_5 G b5_9) (b5_0 G b0_5))
                          · exact Or.inr (fast10 167351914144000 2 3 9 8 4 5 6 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_6 b6_10 (b10_11 G) (b11_7 G b7_11) (b7_2 G b2_7))
                      · rcases e11 G with r1_3|b1_3
                        · rcases e32 G with r3_8|b3_8
                          · rcases e6 G with r0_8|b0_8
                            · rcases e47 G with r5_11|b5_11
                              · exact Or.inl (fast9 131980861980705 0 1 7 3 4 5 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) r3_4 (r4_5 G) r5_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                              · rcases e42 G with r5_6|b5_6
                                · exact Or.inl (fast9 131980927721505 0 1 7 6 5 3 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_5 G r5_6) (r5_3 G r3_5) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                                · rcases e7 G with r0_9|b0_9
                                  · rcases e12 G with r1_4|b1_4
                                    · exact Or.inl (fast9 113902537101345 0 1 4 5 3 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                                    · rcases e25 G with r2_9|b2_9
                                      · exact Or.inl (fast9 95138625898785 0 1 7 3 11 10 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
                                      · exact Or.inr (fast10 148780255217185 0 1 4 5 9 2 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_2 G b2_9) b2_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                                  · exact Or.inr (fast10 111777370604545 0 6 7 2 10 11 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_6 (b6_7 G) (b7_2 G b2_7) b2_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_8 (b8_9 G) (b9_0 G b0_9))
                            · exact Or.inr (fast10 76529742841345 0 5 4 11 10 2 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) b4_11 (b11_10 G) (b10_2 G b2_10) b2_7 (b7_6 G) b6_9 (b9_8 G) (b8_0 G b0_8))
                          · exact Or.inr (fast10 148453835625985 0 5 4 8 3 2 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) b4_8 (b8_3 G b3_8) (b3_2 G) b2_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                        · exact Or.inr (fast10 654288827425 0 1 3 2 7 6 4 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_7 (b7_6 G) (b6_4 G b4_6) b4_8 (b8_9 G) (b9_5 G b5_9) (b5_0 G b0_5))
                  · exact Or.inr (fast10 167562364330240 2 3 5 4 8 9 6 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 (b5_4 G) b4_8 (b8_9 G) (b9_6 G b6_9) b6_10 (b10_11 G) (b11_7 G b7_11) (b7_2 G b2_7))
                · exact Or.inr (fast10 76382615437345 0 1 7 11 10 6 9 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_11 (b11_10 G) (b10_6 G b6_10) b6_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_0 G b0_5))
          · rcases e38 G with r4_8|b4_8
            · rcases e29 G with r3_5|b3_5
              · rcases e52 G with r7_8|b7_8
                · rcases e22 G with r2_6|b2_6
                  · exact Or.inl (fast9 14903699745 0 1 8 4 5 3 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_4 G r4_8) (r4_5 G) (r5_3 G r3_5) r3_7 (r7_6 G) (r6_2 G r2_6) (r2_0 G r0_2))
                  · rcases e39 G with r4_9|b4_9
                    · exact Or.inl (fast9 129970005641505 0 1 9 4 8 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_4 G r4_9) r4_8 r8_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                    · rcases e25 G with r2_9|b2_9
                      · rcases e57 G with r8_11|b8_11
                        · rcases e46 G with r5_10|b5_10
                          · exact Or.inl (fast9 129755262519585 0 1 8 4 5 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_4 G r4_8) (r4_5 G) r5_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                          · rcases e32 G with r3_8|b3_8
                            · rcases e14 G with r1_6|b1_6
                              · exact Or.inl (fast9 580945074465 0 1 6 7 3 4 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_3 G r3_7) r3_4 r4_8 (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
                              · rcases e47 G with r5_11|b5_11
                                · exact Or.inl (fast9 92371868420385 0 1 8 10 11 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
                                · rcases e24 G with r2_8|b2_8
                                  · rcases e33 G with r3_9|b3_9
                                    · rcases e42 G with r5_6|b5_6
                                      · exact Or.inl (fast9 14870153505 0 1 8 4 5 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_4 G r4_8) (r4_5 G) r5_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                                      · rcases e6 G with r0_8|b0_8
                                        · rcases e40 G with r4_10|b4_10
                                          · exact Or.inl (fast9 75879194986785 0 1 8 11 10 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
                                          · rcases e48 G with r6_8|b6_8
                                            · rcases e13 G with r1_5|b1_5
                                              · exact Or.inl (fast9 581266589985 0 1 5 3 7 6 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) r3_7 (r7_6 G) r6_8 (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
                                              · rcases e1 G with r0_3|b0_3
                                                · rcases e43 G with r5_7|b5_7
                                                  · exact Or.inl (fast9 14300973345 0 1 8 6 7 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_6 G r6_8) (r6_7 G) (r7_5 G r5_7) (r5_4 G) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
                                                  · rcases e54 G with r7_10|b7_10
                                                    · exact Or.inl (fast9 129756666300705 0 1 8 6 7 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_6 G r6_8) (r6_7 G) r7_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                                                    · rcases e41 G with r4_11|b4_11
                                                      · exact Or.inl (fast9 92371869403425 0 1 8 10 11 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
                                                      · rcases e11 G with r1_3|b1_3
                                                        · rcases e34 G with r3_10|b3_10
                                                          · rcases e44 G with r5_8|b5_8
                                                            · rcases e49 G with r6_9|b6_9
                                                              · exact Or.inl (fast9 246231293985 0 1 9 6 7 3 4 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) (r6_7 G) (r7_3 G r3_7) r3_4 (r4_5 G) r5_8 (r8_0 G r0_8))
                                                              · rcases e30 G with r3_6|b3_6
                                                                · rcases e37 G with r4_7|b4_7
                                                                  · exact Or.inl (fast9 581263702305 0 1 3 4 7 6 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_4 r4_7 (r7_6 G) r6_8 (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
                                                                  · rcases e12 G with r1_4|b1_4
                                                                    · exact Or.inl (fast9 581515299105 0 1 4 3 6 7 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) r3_6 (r6_7 G) r7_8 (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
                                                                    · rcases e15 G with r1_7|b1_7
                                                                      · exact Or.inl (fast9 580632529185 0 1 7 3 4 5 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) r3_4 (r4_5 G) r5_8 (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
                                                                      · rcases e27 G with r2_11|b2_11
                                                                        · exact Or.inl (fast9 148459845073185 0 1 3 4 5 8 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_4 (r4_5 G) r5_8 r8_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
                                                                        · exact Or.inr (fast10 74218774005025 0 1 10 11 2 7 6 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_2 G b2_11) b2_7 (b7_6 G) b6_9 (b9_4 G b4_9) (b4_5 G) (b5_0 G b0_5))
                                                                · exact Or.inr (fast10 111052724672545 0 1 5 4 10 11 7 2 3 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_11 G) (b11_7 G b7_11) (b7_2 G b2_7) (b2_3 G) b3_6 (b6_0 G b0_6))
                                                            · exact Or.inr (fast10 148797434232865 0 1 5 8 9 4 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_8 (b8_9 G) (b9_4 G b4_9) b4_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                                                          · exact Or.inr (fast10 94560587118625 0 1 5 4 11 10 3 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_7 (b7_6 G) (b6_0 G b0_6))
                                                        · exact Or.inr (fast10 148435775337505 0 1 3 2 6 7 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_6 (b6_7 G) b7_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
                                                · exact Or.inr (fast10 129744606898465 0 1 5 4 6 10 11 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 b6_10 (b10_11 G) (b11_7 G b7_11) (b7_2 G b2_7) (b2_3 G) (b3_0 G b0_3))
                                            · exact Or.inr (fast10 74248553562145 0 1 10 11 7 6 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) b6_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_0 G b0_5))
                                        · exact Or.inr (fast10 95220556890145 0 1 6 7 11 10 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_9 (b9_8 G) (b8_0 G b0_8))
                                    · exact Or.inr (fast10 3713439987745 0 1 10 5 4 9 3 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_5 G b5_10) (b5_4 G) b4_9 (b9_3 G b3_9) (b3_2 G) b2_7 (b7_6 G) (b6_0 G b0_6))
                                  · exact Or.inr (fast10 3743504730145 0 1 10 5 4 9 8 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_5 G b5_10) (b5_4 G) b4_9 (b9_8 G) (b8_2 G b2_8) b2_7 (b7_6 G) (b6_0 G b0_6))
                            · exact Or.inr (fast10 3741088844065 0 1 10 5 4 9 8 3 2 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_5 G b5_10) (b5_4 G) b4_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_6 (b6_0 G b0_6))
                        · exact Or.inr (fast10 109432892096545 0 1 10 6 7 11 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_6 G b6_10) (b6_7 G) b7_11 (b11_8 G b8_11) (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_0 G b0_5))
                      · exact Or.inr (fast10 74218740451105 0 1 10 11 6 7 2 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_2 G b2_7) b2_9 (b9_4 G b4_9) (b4_5 G) (b5_0 G b0_5))
                · exact Or.inr (fast10 74175604129825 0 1 10 11 7 8 9 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_7 G b7_11) b7_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_0 G b0_6))
              · exact Or.inr (fast10 73668798019105 0 1 10 11 7 2 3 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_7 G b7_11) (b7_2 G b2_7) (b2_3 G) b3_5 (b5_4 G) b4_6 (b6_0 G b0_6))
            · exact Or.inr (fast10 74321567875105 0 1 10 11 7 6 4 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) b4_8 (b8_9 G) (b9_5 G b5_9) (b5_0 G b0_5))
      · rcases e13 G with r1_5|b1_5
        · rcases e58 G with r9_10|b9_10
          · rcases e14 G with r1_6|b1_6
            · rcases e38 G with r4_8|b4_8
              · exact Or.inl (fast9 129763850357025 0 1 5 4 8 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_8 r8_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
              · rcases e59 G with r9_11|b9_11
                · rcases e46 G with r5_10|b5_10
                  · exact Or.inl (fast9 127977143699745 0 1 5 10 8 9 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_10 (r10_8 G r8_10) (r8_9 G) r9_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                  · rcases e25 G with r2_9|b2_9
                    · exact Or.inl (fast9 113800577571105 0 1 6 7 3 11 10 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_3 G r3_7) r3_11 (r11_10 G) (r10_9 G r9_10) (r9_2 G r2_9) (r2_0 G r0_2))
                    · rcases e6 G with r0_8|b0_8
                      · exact Or.inl (fast9 113839232274465 0 1 6 7 3 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_3 G r3_7) r3_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_0 G r0_8))
                      · exact Or.inr (fast10 57836068829185 0 6 11 10 5 4 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_6 b6_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_9 (b9_8 G) (b8_0 G b0_8))
                · rcases e24 G with r2_8|b2_8
                  · exact Or.inl (fast9 113285181495585 0 1 6 7 3 11 10 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_3 G r3_7) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_2 G r2_8) (r2_0 G r0_2))
                  · exact Or.inr (fast10 141246880498945 0 5 4 3 2 8 9 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_8 (b8_9 G) b9_11 (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
            · exact Or.inr (fast10 92360648787745 0 1 6 10 11 7 2 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_10 (b10_11 G) (b11_7 G b7_11) (b7_2 G b2_7) (b2_3 G) b3_4 (b4_5 G) (b5_0 G b0_5))
          · rcases e38 G with r4_8|b4_8
            · exact Or.inl (fast9 129763850357025 0 1 5 4 8 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_8 r8_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
            · rcases e14 G with r1_6|b1_6
              · rcases e7 G with r0_9|b0_9
                · exact Or.inl (fast9 113903656783905 0 1 6 7 3 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_3 G r3_7) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                · exact Or.inr (fast10 151322018137345 0 5 4 3 2 7 6 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_7 (b7_6 G) b6_11 (b11_10 G) (b10_9 G b9_10) (b9_0 G b0_9))
              · exact Or.inr (fast10 95074531213345 0 1 6 7 11 10 9 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_0 G b0_5))
        · exact Or.inr (fast10 150635143255585 0 1 5 4 3 2 7 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_7 b7_11 (b11_10 G) (b10_6 G b6_10) (b6_0 G b0_6))

theorem b910_159 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (r1_9 : G.red 1 9) (r3_11 : G.red 3 11) (b0_5 : G.blue 0 5) (r3_7 : G.red 3 7) (b6_10 : G.blue 6 10) (b0_6 : G.blue 0 6) (b7_11 : G.blue 7 11) (b1_8 : G.blue 1 8) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e53 G with r7_9|b7_9
  · rcases e58 G with r9_10|b9_10
    · rcases e27 G with r2_11|b2_11
      · rcases e14 G with r1_6|b1_6
        · exact Or.inl (fast9 148804561013025 0 1 6 7 9 8 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_9 (r9_8 G) r8_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
        · rcases e48 G with r6_8|b6_8
          · exact Or.inl (fast9 148667155613985 0 1 9 7 6 8 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_7 G r7_9) (r7_6 G) r6_8 r8_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
          · rcases e39 G with r4_9|b4_9
            · rcases e42 G with r5_6|b5_6
              · exact Or.inl (fast9 208143681825 0 1 9 4 5 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_4 G r4_9) (r4_5 G) r5_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
              · rcases e34 G with r3_10|b3_10
                · rcases e13 G with r1_5|b1_5
                  · exact Or.inl (fast9 8065952024865 0 1 5 4 9 8 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_8 G) r8_10 (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
                  · rcases e29 G with r3_5|b3_5
                    · exact Or.inl (fast9 148640233711905 0 1 9 4 5 3 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_4 G r4_9) (r4_5 G) (r5_3 G r3_5) r3_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
                    · rcases e40 G with r4_10|b4_10
                      · rcases e43 G with r5_7|b5_7
                        · exact Or.inl (fast9 7903819237665 0 1 9 7 5 4 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_7 G r7_9) (r7_5 G r5_7) (r5_4 G) r4_10 (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
                        · rcases e44 G with r5_8|b5_8
                          · exact Or.inl (fast9 7928515168545 0 1 9 4 5 8 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_4 G r4_9) (r4_5 G) r5_8 r8_10 (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
                          · rcases e26 G with r2_10|b2_10
                            · rcases e47 G with r5_11|b5_11
                              · exact Or.inl (fast9 113455861631265 0 1 9 4 5 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_4 G r4_9) (r4_5 G) r5_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
                              · rcases e23 G with r2_7|b2_7
                                · exact Or.inl (fast9 111276160219425 0 1 9 8 10 11 3 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_11 G) (r11_3 G r3_11) r3_7 (r7_2 G r2_7) (r2_0 G r0_2))
                                · rcases e9 G with r0_11|b0_11
                                  · rcases e28 G with r3_4|b3_4
                                    · exact Or.inl (fast9 164050571261985 0 1 9 8 10 4 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_4 G r4_10) (r4_3 G r3_4) (r3_2 G) r2_11 (r11_0 G r0_11))
                                    · exact Or.inr (fast10 150635143255585 0 1 5 4 3 2 7 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_7 b7_11 (b11_10 G) (b10_6 G b6_10) (b6_0 G b0_6))
                                  · exact Or.inr (fast10 185832367478305 0 1 8 5 3 2 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_5 G b5_8) (b5_3 G b3_5) (b3_2 G) b2_7 (b7_6 G) b6_10 (b10_11 G) (b11_0 G b0_11))
                            · exact Or.inr (fast10 148449542559265 0 1 8 5 3 2 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_5 G b5_8) (b5_3 G b3_5) (b3_2 G) b2_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                      · rcases e23 G with r2_7|b2_7
                        · exact Or.inl (fast9 111276160219425 0 1 9 8 10 11 3 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_11 G) (r11_3 G r3_11) r3_7 (r7_2 G r2_7) (r2_0 G r0_2))
                        · rcases e19 G with r1_11|b1_11
                          · exact Or.inl (fast9 57610275424545 0 1 11 10 8 9 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_7 G r7_9) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                          · exact Or.inr (fast10 57177194985505 0 1 11 10 4 5 3 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_7 (b7_6 G) (b6_0 G b0_6))
                · rcases e21 G with r2_5|b2_5
                  · rcases e28 G with r3_4|b3_4
                    · exact Or.inl (fast9 92565144037665 0 1 9 10 11 3 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 r9_10 (r10_11 G) (r11_3 G r3_11) r3_4 (r4_5 G) (r5_2 G r2_5) (r2_0 G r0_2))
                    · exact Or.inr (fast10 113264002957345 0 1 8 6 7 11 10 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_6 G b6_8) (b6_7 G) b7_11 (b11_10 G) (b10_3 G b3_10) b3_4 (b4_5 G) (b5_0 G b0_5))
                  · exact Or.inr (fast10 113264002369825 0 1 8 6 7 11 10 3 2 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_6 G b6_8) (b6_7 G) b7_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_5 (b5_0 G b0_5))
            · rcases e46 G with r5_10|b5_10
              · rcases e43 G with r5_7|b5_7
                · exact Or.inl (fast9 129949609527585 0 1 9 7 5 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_7 G r7_9) (r7_5 G r5_7) r5_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                · exact Or.inr (fast10 150922909253665 0 1 8 9 4 5 7 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_7 b7_11 (b11_10 G) (b10_6 G b6_10) (b6_0 G b0_6))
              · exact Or.inr (fast10 148724422869025 0 1 8 9 4 5 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
      · rcases e39 G with r4_9|b4_9
        · rcases e32 G with r3_8|b3_8
          · rcases e42 G with r5_6|b5_6
            · exact Or.inl (fast9 208143681825 0 1 9 4 5 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_4 G r4_9) (r4_5 G) r5_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
            · rcases e13 G with r1_5|b1_5
              · exact Or.inl (fast9 6970735364385 0 1 5 4 9 10 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 r9_10 (r10_8 G r8_10) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
              · rcases e33 G with r3_9|b3_9
                · rcases e28 G with r3_4|b3_4
                  · rcases e14 G with r1_6|b1_6
                    · exact Or.inl (fast9 6971856029985 0 1 6 7 9 10 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_9 r9_10 (r10_8 G r8_10) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                    · rcases e46 G with r5_10|b5_10
                      · exact Or.inl (fast9 6833298508065 0 1 9 4 5 10 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_4 G r4_9) (r4_5 G) r5_10 (r10_8 G r8_10) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                      · rcases e25 G with r2_9|b2_9
                        · rcases e51 G with r6_11|b6_11
                          · exact Or.inl (fast9 92567114909985 0 1 9 10 11 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 r9_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                          · rcases e45 G with r5_9|b5_9
                            · rcases e12 G with r1_4|b1_4
                              · exact Or.inl (fast9 95137820789025 0 1 4 3 11 10 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
                              · rcases e1 G with r0_3|b0_3
                                · rcases e47 G with r5_11|b5_11
                                  · exact Or.inl (fast9 113490221371425 0 1 9 4 5 11 10 8 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_4 G r4_9) (r4_5 G) r5_11 (r11_10 G) (r10_8 G r8_10) (r8_3 G r3_8) (r3_0 G r0_3))
                                  · rcases e19 G with r1_11|b1_11
                                    · exact Or.inl (fast9 57608396835105 0 1 11 10 8 9 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_4 G r4_9) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
                                    · rcases e48 G with r6_8|b6_8
                                      · exact Or.inl (fast9 148667155648545 0 1 9 7 6 8 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_7 G r7_9) (r7_6 G) r6_8 r8_10 (r10_11 G) (r11_3 G r3_11) (r3_0 G r0_3))
                                      · rcases e20 G with r2_4|b2_4
                                        · exact Or.inl (fast9 111274013260065 0 1 9 8 10 11 3 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_11 G) (r11_3 G r3_11) r3_4 (r4_2 G r2_4) (r2_0 G r0_2))
                                        · rcases e52 G with r7_8|b7_8
                                          · exact Or.inl (fast9 129971079121185 0 1 9 7 8 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_7 G r7_9) r7_8 r8_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                                          · exact Or.inr (fast10 129756425685025 0 1 8 7 6 10 11 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_7 G b7_8) (b7_6 G) b6_10 (b10_11 G) (b11_2 G b2_11) b2_4 (b4_5 G) (b5_0 G b0_5))
                                · exact Or.inr (fast10 146237030639905 0 1 4 5 10 6 7 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_10 (b10_6 G b6_10) (b6_7 G) b7_11 (b11_2 G b2_11) (b2_3 G) (b3_0 G b0_3))
                            · rcases e20 G with r2_4|b2_4
                              · exact Or.inl (fast9 111274013260065 0 1 9 8 10 11 3 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_11 G) (r11_3 G r3_11) r3_4 (r4_2 G r2_4) (r2_0 G r0_2))
                              · exact Or.inr (fast10 141027840493345 0 1 8 9 5 4 2 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_2 G b2_4) b2_11 (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                        · exact Or.inr (fast10 105842903418145 0 1 8 9 2 11 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_2 G b2_9) b2_11 (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                  · rcases e48 G with r6_8|b6_8
                    · exact Or.inl (fast9 4627659524385 0 1 9 10 8 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 r9_10 (r10_8 G r8_10) (r8_6 G r6_8) (r6_7 G) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                    · exact Or.inr (fast10 105567421564705 0 1 8 6 7 11 2 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_6 G b6_8) (b6_7 G) b7_11 (b11_2 G b2_11) (b2_3 G) b3_4 (b4_5 G) (b5_0 G b0_5))
                · exact Or.inr (fast10 123435374106145 0 1 8 9 3 2 11 7 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_11 (b11_7 G b7_11) (b7_6 G) (b6_5 G b5_6) (b5_0 G b0_5))
          · exact Or.inr (fast10 105568025527585 0 1 8 3 2 11 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_3 G b3_8) (b3_2 G) b2_11 (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
        · rcases e46 G with r5_10|b5_10
          · rcases e28 G with r3_4|b3_4
            · exact Or.inl (fast9 5720903223585 0 1 9 8 10 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_5 G r5_10) (r5_4 G) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
            · exact Or.inr (fast10 141027835209505 0 1 8 9 4 3 2 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_4 G b4_9) (b4_3 G b3_4) (b3_2 G) b2_11 (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
          · exact Or.inr (fast10 148724422869025 0 1 8 9 4 5 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
    · exact Or.inr (fast10 111340461555745 0 1 8 9 10 11 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
  · exact Or.inr (fast10 113538947940385 0 1 8 9 7 11 10 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_7 G b7_9) b7_11 (b11_10 G) (b10_6 G b6_10) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))

theorem b910_160 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (r1_9 : G.red 1 9) (r3_11 : G.red 3 11) (b0_5 : G.blue 0 5) (b3_7 : G.blue 3 7) (r1_8 : G.red 1 8) (r5_9 : G.red 5 9) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e40 G with r4_10|b4_10
  · exact Or.inl (fast9 129948535064865 0 1 9 5 4 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_5 G r5_9) (r5_4 G) r4_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
  · rcases e20 G with r2_4|b2_4
    · exact Or.inl (fast9 74294353155600 1 8 10 11 3 2 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_8 r8_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_4 (r4_5 G) r5_9 (r9_1 G r1_9))
    · rcases e51 G with r6_11|b6_11
      · rcases e37 G with r4_7|b4_7
        · exact Or.inl (fast9 74296047632400 1 8 10 11 6 7 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_8 r8_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_4 G r4_7) (r4_5 G) r5_9 (r9_1 G r1_9))
        · rcases e43 G with r5_7|b5_7
          · exact Or.inl (fast9 123352907811105 0 1 9 5 7 6 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_5 G r5_9) r5_7 (r7_6 G) r6_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
          · rcases e19 G with r1_11|b1_11
            · rcases e2 G with r0_4|b0_4
              · exact Or.inl (fast9 70875559309905 0 2 3 11 1 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_1 G r1_11) r1_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
              · rcases e53 G with r7_9|b7_9
                · exact Or.inl (fast9 123434507995425 0 1 8 9 7 6 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) r6_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                · rcases e14 G with r1_6|b1_6
                  · rcases e23 G with r2_7|b2_7
                    · exact Or.inl (fast9 111276277631265 0 1 9 8 10 11 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_2 G r2_7) (r2_0 G r0_2))
                    · rcases e57 G with r8_11|b8_11
                      · rcases e28 G with r3_4|b3_4
                        · exact Or.inl (fast9 53137342171425 0 1 11 8 9 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_8 G r8_11) (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
                        · rcases e54 G with r7_10|b7_10
                          · exact Or.inl (fast9 128669754362145 0 1 6 7 10 8 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_10 (r10_8 G r8_10) r8_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                          · rcases e32 G with r3_8|b3_8
                            · rcases e5 G with r0_7|b0_7
                              · exact Or.inl (fast9 123508629713505 0 2 3 8 9 1 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 (r8_9 G) (r9_1 G r1_9) r1_11 (r11_6 G r6_11) (r6_7 G) (r7_0 G r0_7))
                              · rcases e47 G with r5_11|b5_11
                                · exact Or.inl (fast9 70811181418785 0 1 6 11 5 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_11 (r11_5 G r5_11) r5_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                                · rcases e58 G with r9_10|b9_10
                                  · exact Or.inl (fast9 76308734314785 0 1 6 11 10 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                                  · rcases e11 G with r1_3|b1_3
                                    · rcases e30 G with r3_6|b3_6
                                      · exact Or.inl (fast9 111274130180385 0 1 9 8 10 11 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_11 G) (r11_6 G r6_11) (r6_3 G r3_6) (r3_2 G) (r2_0 G r0_2))
                                      · rcases e10 G with r1_2|b1_2
                                        · rcases e15 G with r1_7|b1_7
                                          · exact Or.inl (fast9 94588937210145 0 1 7 6 11 10 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_11 (r11_10 G) (r10_8 G r8_10) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                                          · exact Or.inr (fast10 167126650803745 0 1 7 6 3 2 4 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_4 b4_10 (b10_11 G) (b11_5 G b5_11) (b5_0 G b0_5))
                                        · exact Or.inr (fast10 132562561614625 0 1 2 3 4 5 11 10 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 (b4_5 G) b5_11 (b11_10 G) (b10_9 G b9_10) (b9_7 G b7_9) (b7_0 G b0_7))
                                    · exact Or.inr (fast10 132562561610785 0 1 3 2 4 5 11 10 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_4 (b4_5 G) b5_11 (b11_10 G) (b10_9 G b9_10) (b9_7 G b7_9) (b7_0 G b0_7))
                            · rcases e49 G with r6_9|b6_9
                              · exact Or.inl (fast9 130038775187745 0 1 6 9 8 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_9 (r9_8 G) r8_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                              · rcases e10 G with r1_2|b1_2
                                · rcases e15 G with r1_7|b1_7
                                  · rcases e6 G with r0_8|b0_8
                                    · exact Or.inl (fast9 70958849208945 0 2 3 11 6 7 1 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_6 G r6_11) (r6_7 G) (r7_1 G r1_7) r1_9 (r9_8 G) (r8_0 G r0_8))
                                    · rcases e34 G with r3_10|b3_10
                                      · exact Or.inl (fast9 95684153870625 0 1 7 6 11 8 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_11 (r11_8 G r8_11) r8_10 (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
                                      · exact Or.inr (fast10 7260510311425 0 5 4 2 3 10 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_10 (b10_7 G b7_10) (b7_6 G) b6_9 (b9_8 G) (b8_0 G b0_8))
                                  · exact Or.inr (fast10 507756762145 0 1 7 2 3 8 9 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_2 G b2_7) (b2_3 G) b3_8 (b8_9 G) (b9_6 G b6_9) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                                · exact Or.inr (fast10 436067713825 0 1 2 3 8 9 6 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_4 G b4_7) (b4_5 G) (b5_0 G b0_5))
                      · rcases e33 G with r3_9|b3_9
                        · exact Or.inl (fast9 76373158824225 0 1 6 11 10 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
                        · rcases e18 G with r1_10|b1_10
                          · rcases e4 G with r0_6|b0_6
                            · exact Or.inl (fast9 76373259465345 0 2 3 11 10 8 9 1 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_1 G r1_9) r1_6 (r6_0 G r0_6))
                            · exact Or.inr (fast10 74103654610945 0 4 10 11 8 9 3 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 b4_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_7 (b7_6 G) (b6_0 G b0_6))
                          · exact Or.inr (fast10 74101081864225 0 1 10 11 8 9 3 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_4 (b4_5 G) (b5_0 G b0_5))
                  · rcases e32 G with r3_8|b3_8
                    · rcases e47 G with r5_11|b5_11
                      · exact Or.inl (fast9 94794227419425 0 1 9 5 11 10 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_5 G r5_9) r5_11 (r11_10 G) (r10_8 G r8_10) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                      · exact Or.inr (fast10 167126902461985 0 1 6 7 3 2 4 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_4 b4_10 (b10_11 G) (b11_5 G b5_11) (b5_0 G b0_5))
                    · exact Or.inr (fast10 370502367265 0 1 6 7 9 8 3 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_4 (b4_5 G) (b5_0 G b0_5))
            · rcases e30 G with r3_6|b3_6
              · exact Or.inl (fast9 111274130180385 0 1 9 8 10 11 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_11 G) (r11_6 G r6_11) (r6_3 G r3_6) (r3_2 G) (r2_0 G r0_2))
              · exact Or.inr (fast10 57177165624865 0 1 11 10 4 2 3 6 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_4 G b4_10) (b4_2 G b2_4) (b2_3 G) b3_6 (b6_7 G) (b7_5 G b5_7) (b5_0 G b0_5))
      · rcases e18 G with r1_10|b1_10
        · rcases e10 G with r1_2|b1_2
          · rcases e41 G with r4_11|b4_11
            · exact Or.inl (fast9 123433070790945 0 1 8 9 5 4 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
            · rcases e2 G with r0_4|b0_4
              · exact Or.inl (fast9 76347347645025 0 2 3 11 10 1 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_10 G) (r10_1 G r1_10) r1_9 (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
              · rcases e6 G with r0_8|b0_8
                · rcases e28 G with r3_4|b3_4
                  · exact Or.inl (fast9 132186213015585 0 1 9 5 4 3 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_5 G r5_9) (r5_4 G) (r4_3 G r3_4) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                  · rcases e15 G with r1_7|b1_7
                    · rcases e21 G with r2_5|b2_5
                      · exact Or.inl (fast9 132186212689185 0 1 9 5 2 3 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_5 G r5_9) (r5_2 G r2_5) (r2_3 G) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                      · rcases e14 G with r1_6|b1_6
                        · rcases e53 G with r7_9|b7_9
                          · exact Or.inl (fast9 130039530162465 0 1 7 9 8 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_9 (r9_8 G) r8_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                          · rcases e32 G with r3_8|b3_8
                            · rcases e37 G with r4_7|b4_7
                              · exact Or.inl (fast9 443192477985 0 1 7 4 5 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_4 G r4_7) (r4_5 G) r5_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                              · rcases e44 G with r5_8|b5_8
                                · exact Or.inl (fast9 129970009573665 0 1 9 5 8 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_5 G r5_9) r5_8 r8_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                                · exact Or.inr (fast10 92949377655040 2 3 4 10 11 6 7 9 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 b4_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) b7_9 (b9_8 G) (b8_5 G b5_8) (b5_2 G b2_5))
                            · exact Or.inr (fast10 132230612066560 2 3 8 9 7 6 11 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) b6_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) (b5_2 G b2_5))
                        · rcases e54 G with r7_10|b7_10
                          · exact Or.inl (fast9 76456323461745 0 2 3 11 10 7 1 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_10 G) (r10_7 G r7_10) (r7_1 G r1_7) r1_9 (r9_8 G) (r8_0 G r0_8))
                          · exact Or.inr (fast10 111051809458465 0 1 6 7 10 11 4 3 2 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_10 (b10_11 G) (b11_4 G b4_11) (b4_3 G b3_4) (b3_2 G) b2_5 (b5_0 G b0_5))
                    · rcases e21 G with r2_5|b2_5
                      · exact Or.inl (fast9 132186212689185 0 1 9 5 2 3 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_5 G r5_9) (r5_2 G r2_5) (r2_3 G) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                      · exact Or.inr (fast10 94558883383585 0 1 7 6 11 10 4 3 2 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_11 (b11_10 G) (b10_4 G b4_10) (b4_3 G b3_4) (b3_2 G) b2_5 (b5_0 G b0_5))
                · rcases e49 G with r6_9|b6_9
                  · rcases e15 G with r1_7|b1_7
                    · exact Or.inl (fast9 76375658607120 1 2 3 11 10 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_1 G r1_7))
                    · rcases e58 G with r9_10|b9_10
                      · rcases e29 G with r3_5|b3_5
                        · rcases e59 G with r9_11|b9_11
                          · exact Or.inl (fast9 92784185870625 0 1 8 10 11 9 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_10 (r10_11 G) (r11_9 G r9_11) (r9_5 G r5_9) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
                          · exact Or.inr (fast10 149096300430625 0 1 7 3 2 4 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_3 G b3_7) (b3_2 G) b2_4 b4_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_0 G b0_8))
                        · exact Or.inr (fast10 94558883387425 0 1 7 6 11 10 4 2 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_11 (b11_10 G) (b10_4 G b4_10) (b4_2 G b2_4) (b2_3 G) b3_5 (b5_0 G b0_5))
                      · exact Or.inr (fast10 132603626013985 0 1 7 3 2 4 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_3 G b3_7) (b3_2 G) b2_4 b4_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_0 G b0_8))
                  · rcases e21 G with r2_5|b2_5
                    · rcases e15 G with r1_7|b1_7
                      · rcases e34 G with r3_10|b3_10
                        · rcases e27 G with r2_11|b2_11
                          · rcases e28 G with r3_4|b3_4
                            · exact Or.inl (fast9 141025256831265 0 1 8 9 5 4 3 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_3 G r3_4) r3_11 (r11_2 G r2_11) (r2_0 G r0_2))
                            · rcases e58 G with r9_10|b9_10
                              · rcases e37 G with r4_7|b4_7
                                · exact Or.inl (fast9 8109709101345 0 1 7 4 5 9 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_4 G r4_7) (r4_5 G) r5_9 r9_10 (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
                                · rcases e42 G with r5_6|b5_6
                                  · exact Or.inl (fast9 8109775948065 0 1 7 6 5 9 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_5 G r5_6) r5_9 r9_10 (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
                                  · rcases e43 G with r5_7|b5_7
                                    · exact Or.inl (fast9 8066758117665 0 1 7 5 9 8 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) r5_9 (r9_8 G) r8_10 (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
                                    · rcases e12 G with r1_4|b1_4
                                      · exact Or.inl (fast9 8065953007905 0 1 4 5 9 8 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_9 (r9_8 G) r8_10 (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
                                      · rcases e46 G with r5_10|b5_10
                                        · exact Or.inl (fast9 130030140164385 0 1 8 9 5 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_5 G r5_9) r5_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                                        · exact Or.inr (fast10 150634831762465 0 1 4 2 3 7 6 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_2 G b2_4) (b2_3 G) b3_7 (b7_6 G) b6_11 (b11_10 G) (b10_5 G b5_10) (b5_0 G b0_5))
                              · exact Or.inr (fast10 132604263285505 0 4 2 3 7 6 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_2 G b2_4) (b2_3 G) b3_7 (b7_6 G) b6_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_0 G b0_8))
                          · exact Or.inr (fast10 74330717447425 0 4 10 11 2 3 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 b4_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_7 (b7_6 G) b6_9 (b9_8 G) (b8_0 G b0_8))
                        · exact Or.inr (fast10 130403933574145 0 5 4 2 3 10 11 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_10 (b10_11 G) (b11_6 G b6_11) b6_9 (b9_8 G) (b8_0 G b0_8))
                      · rcases e29 G with r3_5|b3_5
                        · exact Or.inl (fast9 111274021124385 0 1 9 8 10 11 3 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_11 G) (r11_3 G r3_11) r3_5 (r5_2 G r2_5) (r2_0 G r0_2))
                        · exact Or.inr (fast10 94558883387425 0 1 7 6 11 10 4 2 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_11 (b11_10 G) (b10_4 G b4_10) (b4_2 G b2_4) (b2_3 G) b3_5 (b5_0 G b0_5))
                    · rcases e12 G with r1_4|b1_4
                      · exact Or.inl (fast9 76373117448720 1 2 3 11 10 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_1 G r1_4))
                      · exact Or.inr (fast10 663442646305 0 1 4 5 2 3 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_7 (b7_6 G) b6_9 (b9_8 G) (b8_0 G b0_8))
          · exact Or.inr (fast10 131942849266465 0 1 2 3 7 6 11 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 (b7_6 G) b6_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) (b5_0 G b0_5))
        · exact Or.inr (fast10 73668984666145 0 1 10 11 6 7 3 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_4 (b4_5 G) (b5_0 G b0_5))

theorem b910_161 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (r1_9 : G.red 1 9) (r3_11 : G.red 3 11) (b0_5 : G.blue 0 5) (b3_7 : G.blue 3 7) (r1_8 : G.red 1 8) (b5_9 : G.blue 5 9) (r1_2 : G.red 1 2) (r7_10 : G.red 7 10) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e49 G with r6_9|b6_9
  · exact Or.inl (fast9 129949939829025 0 1 9 6 7 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) (r6_7 G) r7_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
  · rcases e48 G with r6_8|b6_8
    · exact Or.inl (fast9 129756666300705 0 1 8 6 7 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_6 G r6_8) (r6_7 G) r7_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
    · rcases e27 G with r2_11|b2_11
      · rcases e51 G with r6_11|b6_11
        · exact Or.inl (fast9 127557676599585 0 1 8 10 7 6 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_10 (r10_7 G r7_10) (r7_6 G) r6_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
        · rcases e30 G with r3_6|b3_6
          · exact Or.inl (fast9 5722624526625 0 1 9 8 10 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_7 G r7_10) (r7_6 G) (r6_3 G r3_6) (r3_2 G) (r2_0 G r0_2))
          · rcases e20 G with r2_4|b2_4
            · rcases e42 G with r5_6|b5_6
              · exact Or.inl (fast9 4412382120225 0 1 8 10 7 6 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_10 (r10_7 G r7_10) (r7_6 G) (r6_5 G r5_6) (r5_4 G) (r4_2 G r2_4) (r2_0 G r0_2))
              · rcases e43 G with r5_7|b5_7
                · exact Or.inl (fast9 5722514917665 0 1 9 8 10 7 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_7 G r7_10) (r7_5 G r5_7) (r5_4 G) (r4_2 G r2_4) (r2_0 G r0_2))
                · rcases e39 G with r4_9|b4_9
                  · rcases e29 G with r3_5|b3_5
                    · exact Or.inl (fast9 141025257814305 0 1 8 9 4 5 3 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) (r5_3 G r3_5) r3_11 (r11_2 G r2_11) (r2_0 G r0_2))
                    · rcases e37 G with r4_7|b4_7
                      · exact Or.inl (fast9 148723443501345 0 1 8 9 4 7 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_4 G r4_9) r4_7 r7_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
                      · rcases e14 G with r1_6|b1_6
                        · exact Or.inl (fast9 6005488879905 0 1 6 7 10 8 9 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_10 (r10_8 G r8_10) (r8_9 G) (r9_4 G r4_9) (r4_2 G r2_4) (r2_0 G r0_2))
                        · rcases e6 G with r0_8|b0_8
                          · exact Or.inl (fast9 132186208757025 0 1 9 4 2 3 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_4 G r4_9) (r4_2 G r2_4) (r2_3 G) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                          · rcases e26 G with r2_10|b2_10
                            · rcases e46 G with r5_10|b5_10
                              · exact Or.inl (fast9 148721839180065 0 1 8 9 4 5 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) r5_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
                              · rcases e25 G with r2_9|b2_9
                                · rcases e11 G with r1_3|b1_3
                                  · exact Or.inl (fast9 76373108996385 0 1 3 11 10 8 9 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_4 G r4_9) (r4_2 G r2_4) (r2_0 G r0_2))
                                  · exact Or.inr (fast10 113912288653345 0 1 3 7 6 11 10 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_7 (b7_6 G) b6_11 (b11_10 G) (b10_5 G b5_10) b5_9 (b9_8 G) (b8_0 G b0_8))
                                · exact Or.inr (fast10 663091443745 0 1 6 4 5 7 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) b5_7 (b7_3 G b3_7) (b3_2 G) b2_9 (b9_8 G) (b8_0 G b0_8))
                            · exact Or.inr (fast10 76527786030625 0 1 6 11 10 2 3 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_5 b5_9 (b9_8 G) (b8_0 G b0_8))
                  · rcases e26 G with r2_10|b2_10
                    · rcases e11 G with r1_3|b1_3
                      · rcases e4 G with r0_6|b0_6
                        · exact Or.inl (fast9 8068247073345 0 2 3 1 9 8 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) (r3_1 G r1_3) r1_9 (r9_8 G) r8_10 (r10_7 G r7_10) (r7_6 G) (r6_0 G r0_6))
                        · rcases e44 G with r5_8|b5_8
                          · exact Or.inl (fast9 75892079999265 0 1 3 11 10 8 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_11 (r11_10 G) (r10_8 G r8_10) (r8_5 G r5_8) (r5_4 G) (r4_2 G r2_4) (r2_0 G r0_2))
                          · rcases e25 G with r2_9|b2_9
                            · rcases e29 G with r3_5|b3_5
                              · exact Or.inl (fast9 92371869526305 0 1 8 10 11 3 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_10 (r10_11 G) (r11_3 G r3_11) r3_5 (r5_4 G) (r4_2 G r2_4) (r2_0 G r0_2))
                              · rcases e2 G with r0_4|b0_4
                                · exact Or.inl (fast9 76373109061665 0 1 3 11 10 8 9 2 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9) r2_4 (r4_0 G r0_4))
                                · rcases e15 G with r1_7|b1_7
                                  · rcases e57 G with r8_11|b8_11
                                    · rcases e50 G with r6_10|b6_10
                                      · exact Or.inl (fast9 128669502703905 0 1 7 6 10 8 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_10 (r10_8 G r8_10) r8_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                                      · rcases e22 G with r2_6|b2_6
                                        · exact Or.inl (fast9 94783351556385 0 1 9 8 11 10 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_2 G r2_6) (r2_0 G r0_2))
                                        · rcases e32 G with r3_8|b3_8
                                          · exact Or.inl (fast9 92939602651425 0 1 7 10 11 3 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_10 (r10_11 G) (r11_3 G r3_11) r3_8 (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
                                          · rcases e19 G with r1_11|b1_11
                                            · rcases e18 G with r1_10|b1_10
                                              · rcases e9 G with r0_11|b0_11
                                                · exact Or.inl (fast9 163162317948705 0 1 7 10 8 9 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_10 (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_11 (r11_0 G r0_11))
                                                · exact Or.inr (fast10 186113955358465 0 4 5 9 8 3 2 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) b5_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_6 b6_10 (b10_11 G) (b11_0 G b0_11))
                                              · exact Or.inr (fast10 3878433678625 0 1 10 6 2 3 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_6 G b6_10) (b6_2 G b2_6) (b2_3 G) b3_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_0 G b0_5))
                                            · exact Or.inr (fast10 53356456928545 0 1 11 6 2 3 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_6 G b6_11) (b6_2 G b2_6) (b2_3 G) b3_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_0 G b0_5))
                                    · rcases e18 G with r1_10|b1_10
                                      · rcases e14 G with r1_6|b1_6
                                        · exact Or.inl (fast9 92948226139920 1 6 7 10 11 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 (r6_7 G) r7_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_9 (r9_8 G) (r8_1 G r1_8))
                                        · rcases e46 G with r5_10|b5_10
                                          · exact Or.inl (fast9 57763020810000 1 3 11 10 5 4 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 r3_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) (r4_2 G r2_4) r2_9 (r9_8 G) (r8_1 G r1_8))
                                          · exact Or.inr (fast10 130396337078305 0 1 6 7 5 10 11 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_5 G b5_7) b5_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_4 G b4_9) (b4_0 G b0_4))
                                      · exact Or.inr (fast10 74321816584225 0 1 10 11 6 7 5 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_5 G b5_7) b5_8 (b8_9 G) (b9_4 G b4_9) (b4_0 G b0_4))
                                  · rcases e22 G with r2_6|b2_6
                                    · exact Or.inl (fast9 57764458014480 1 3 11 10 7 6 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 r3_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_2 G r2_6) r2_9 (r9_8 G) (r8_1 G r1_8))
                                    · exact Or.inr (fast10 580737647905 0 1 7 3 2 6 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_3 G b3_7) (b3_2 G) b2_6 b6_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_0 G b0_5))
                            · rcases e41 G with r4_11|b4_11
                              · rcases e46 G with r5_10|b5_10
                                · exact Or.inl (fast9 127556239395105 0 1 8 10 5 4 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_10 (r10_5 G r5_10) (r5_4 G) r4_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                                · rcases e1 G with r0_3|b0_3
                                  · exact Or.inl (fast9 111274013202465 0 1 9 8 10 11 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_11 G) (r11_4 G r4_11) (r4_2 G r2_4) (r2_3 G) (r3_0 G r0_3))
                                  · rcases e19 G with r1_11|b1_11
                                    · rcases e18 G with r1_10|b1_10
                                      · rcases e13 G with r1_5|b1_5
                                        · exact Or.inl (fast9 113902535005200 1 5 4 2 3 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_1 G r1_9))
                                        · exact Or.inr (fast10 92938901170465 0 1 5 10 11 6 8 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_10 (b10_11 G) (b11_6 G b6_11) b6_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) (b3_0 G b0_3))
                                      · exact Or.inr (fast10 3878460696865 0 1 10 5 4 6 8 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_5 G b5_10) (b5_4 G) b4_6 b6_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) (b3_0 G b0_3))
                                    · exact Or.inr (fast10 53356452489505 0 1 11 6 4 5 8 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_6 G b6_11) (b6_4 G b4_6) (b4_5 G) b5_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) (b3_0 G b0_3))
                              · rcases e18 G with r1_10|b1_10
                                · rcases e46 G with r5_10|b5_10
                                  · rcases e9 G with r0_11|b0_11
                                    · exact Or.inl (fast9 162740611483425 0 1 8 10 5 4 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_10 (r10_5 G r5_10) (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_11 (r11_0 G r0_11))
                                    · exact Or.inr (fast10 176365089932545 0 6 7 3 2 9 8 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_11 (b11_0 G b0_11))
                                  · exact Or.inr (fast10 113976428273920 2 3 7 6 4 11 10 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) b4_11 (b11_10 G) (b10_5 G b5_10) b5_8 (b8_9 G) (b9_2 G b2_9))
                                · exact Or.inr (fast10 74148489828385 0 1 10 11 4 5 9 2 3 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_9 (b9_2 G b2_9) (b2_3 G) b3_6 (b6_0 G b0_6))
                      · rcases e57 G with r8_11|b8_11
                        · rcases e58 G with r9_10|b9_10
                          · rcases e4 G with r0_6|b0_6
                            · exact Or.inl (fast9 95685579916065 0 1 2 3 11 8 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_11 (r11_8 G r8_11) r8_10 (r10_7 G r7_10) (r7_6 G) (r6_0 G r0_6))
                            · rcases e40 G with r4_10|b4_10
                              · rcases e47 G with r5_11|b5_11
                                · exact Or.inl (fast9 146522817038625 0 1 8 9 10 4 5 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) r9_10 (r10_4 G r4_10) (r4_5 G) r5_11 (r11_2 G r2_11) (r2_0 G r0_2))
                                · rcases e8 G with r0_10|b0_10
                                  · exact Or.inl (fast9 98079873722145 0 1 9 8 11 3 2 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_11 (r11_3 G r3_11) (r3_2 G) r2_4 r4_10 (r10_0 G r0_10))
                                  · exact Or.inr (fast10 169758658342945 0 1 3 6 8 9 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_6 b6_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_11 (b11_10 G) (b10_0 G b0_10))
                              · rcases e9 G with r0_11|b0_11
                                · rcases e23 G with r2_7|b2_7
                                  · exact Or.inl (fast9 164116605994785 0 1 8 9 10 7 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) r9_10 (r10_7 G r7_10) (r7_2 G r2_7) (r2_3 G) r3_11 (r11_0 G r0_11))
                                  · exact Or.inr (fast10 589927232545 0 1 3 2 7 5 4 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_7 (b7_5 G b5_7) (b5_4 G) b4_9 (b9_8 G) (b8_6 G b6_8) (b6_0 G b0_6))
                                · exact Or.inr (fast10 186251331776545 0 1 3 6 8 9 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_6 b6_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_10 (b10_11 G) (b11_0 G b0_11))
                          · exact Or.inr (fast10 113800622190625 0 1 3 7 6 11 10 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_7 (b7_6 G) b6_11 (b11_10 G) (b10_9 G b9_10) (b9_4 G b4_9) (b4_5 G) (b5_0 G b0_5))
                        · exact Or.inr (fast10 106134105567265 0 1 3 7 6 11 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_7 (b7_6 G) b6_11 (b11_8 G b8_11) (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_0 G b0_5))
                    · exact Or.inr (fast10 169768116363520 2 3 7 5 4 9 8 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 (b7_5 G b5_7) (b5_4 G) b4_9 (b9_8 G) (b8_6 G b6_8) b6_11 (b11_10 G) (b10_2 G b2_10))
            · rcases e15 G with r1_7|b1_7
              · rcases e6 G with r0_8|b0_8
                · exact Or.inl (fast9 76456323461745 0 2 3 11 10 7 1 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_10 G) (r10_7 G r7_10) (r7_1 G r1_7) r1_9 (r9_8 G) (r8_0 G r0_8))
                · rcases e59 G with r9_11|b9_11
                  · exact Or.inl (fast9 127977945860385 0 1 7 10 8 9 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_10 (r10_8 G r8_10) (r8_9 G) r9_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                  · exact Or.inr (fast10 141400643687425 0 5 4 2 3 7 6 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_7 (b7_6 G) b6_11 (b11_9 G b9_11) (b9_8 G) (b8_0 G b0_8))
              · rcases e52 G with r7_8|b7_8
                · exact Or.inl (fast9 129967052589345 0 1 9 8 7 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_7 G r7_8) r7_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                · exact Or.inr (fast10 361694328865 0 1 7 8 9 6 3 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_8 (b8_9 G) (b9_6 G b6_9) (b6_3 G b3_6) (b3_2 G) b2_4 (b4_5 G) (b5_0 G b0_5))
      · rcases e40 G with r4_10|b4_10
        · rcases e44 G with r5_8|b5_8
          · exact Or.inl (fast9 129755261536545 0 1 8 5 4 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_5 G r5_8) (r5_4 G) r4_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
          · rcases e58 G with r9_10|b9_10
            · rcases e19 G with r1_11|b1_11
              · rcases e30 G with r3_6|b3_6
                · exact Or.inl (fast9 5787049036065 0 1 8 9 10 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) r9_10 (r10_7 G r7_10) (r7_6 G) (r6_3 G r3_6) (r3_2 G) (r2_0 G r0_2))
                · rcases e18 G with r1_10|b1_10
                  · rcases e29 G with r3_5|b3_5
                    · exact Or.inl (fast9 5785328716065 0 1 8 9 10 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) r9_10 (r10_4 G r4_10) (r4_5 G) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
                    · rcases e15 G with r1_7|b1_7
                      · rcases e22 G with r2_6|b2_6
                        · exact Or.inl (fast9 113903119914000 1 7 6 2 3 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_7 (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_1 G r1_9))
                        · rcases e4 G with r0_6|b0_6
                          · exact Or.inl (fast9 75894370611825 0 2 3 11 10 8 1 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_1 G r1_8) r1_7 (r7_6 G) (r6_0 G r0_6))
                          · rcases e12 G with r1_4|b1_4
                            · rcases e42 G with r5_6|b5_6
                              · exact Or.inl (fast9 75868860199440 1 2 3 11 10 4 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) r5_6 (r6_7 G) (r7_1 G r1_7))
                              · rcases e21 G with r2_5|b2_5
                                · exact Or.inl (fast9 113902535988240 1 4 5 2 3 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_1 G r1_9))
                                · rcases e51 G with r6_11|b6_11
                                  · exact Or.inl (fast9 127544791894305 0 1 4 10 7 6 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_10 (r10_7 G r7_10) (r7_6 G) r6_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                                  · rcases e6 G with r0_8|b0_8
                                    · exact Or.inl (fast9 76454713242225 0 2 3 11 10 4 1 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_10 G) (r10_4 G r4_10) (r4_1 G r1_4) r1_9 (r9_8 G) (r8_0 G r0_8))
                                    · rcases e46 G with r5_10|b5_10
                                      · rcases e41 G with r4_11|b4_11
                                        · exact Or.inl (fast9 127544159799585 0 1 7 10 5 4 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_10 (r10_5 G r5_10) (r5_4 G) r4_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                                        · exact Or.inr (fast10 71032184726785 0 5 4 11 2 3 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) b4_11 (b11_2 G b2_11) (b2_3 G) b3_7 (b7_6 G) b6_9 (b9_8 G) (b8_0 G b0_8))
                                      · exact Or.inr (fast10 74330719413505 0 5 10 11 2 3 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 b5_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_7 (b7_6 G) b6_9 (b9_8 G) (b8_0 G b0_8))
                            · rcases e5 G with r0_7|b0_7
                              · exact Or.inl (fast9 76375524389505 0 2 3 11 10 8 9 1 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_1 G r1_9) r1_7 (r7_0 G r0_7))
                              · exact Or.inr (fast10 436597921825 0 1 4 5 8 9 6 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 (b8_9 G) (b9_6 G b6_9) (b6_2 G b2_6) (b2_3 G) b3_7 (b7_0 G b0_7))
                      · rcases e57 G with r8_11|b8_11
                        · rcases e8 G with r0_10|b0_10
                          · rcases e22 G with r2_6|b2_6
                            · exact Or.inl (fast9 80279498675745 0 1 8 11 3 2 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_11 (r11_3 G r3_11) (r3_2 G) r2_6 (r6_7 G) r7_10 (r10_0 G r0_10))
                            · rcases e2 G with r0_4|b0_4
                              · exact Or.inl (fast9 97263829992225 0 1 2 3 11 8 9 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_11 (r11_8 G r8_11) (r8_9 G) r9_10 (r10_4 G r4_10) (r4_0 G r0_4))
                              · exact Or.inr (fast10 580736664865 0 1 7 3 2 6 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_3 G b3_7) (b3_2 G) b2_6 b6_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))
                          · exact Or.inr (fast10 169325669742625 0 1 7 6 4 5 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_11 (b11_10 G) (b10_0 G b0_10))
                        · exact Or.inr (fast10 123799020262945 0 1 7 6 3 2 11 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_11 (b11_8 G b8_11) (b8_9 G) (b9_5 G b5_9) (b5_0 G b0_5))
                  · exact Or.inr (fast10 74320242042145 0 1 10 11 2 3 6 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_6 b6_8 (b8_9 G) (b9_5 G b5_9) (b5_0 G b0_5))
              · exact Or.inr (fast10 53431131722785 0 1 11 2 3 7 6 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_2 G b2_11) (b2_3 G) b3_7 (b7_6 G) b6_8 (b8_9 G) (b9_5 G b5_9) (b5_0 G b0_5))
            · exact Or.inr (fast10 186398164721920 2 3 7 6 4 5 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_8 (b8_9 G) b9_10 (b10_11 G) (b11_2 G b2_11))
        · exact Or.inr (fast10 186252137079040 2 3 7 6 8 9 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 (b7_6 G) b6_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_10 (b10_11 G) (b11_2 G b2_11))

theorem b910_162 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (r1_9 : G.red 1 9) (r3_11 : G.red 3 11) (b0_5 : G.blue 0 5) (b3_7 : G.blue 3 7) (r1_8 : G.red 1 8) (b5_9 : G.blue 5 9) (r1_2 : G.red 1 2) (b7_10 : G.blue 7 10) (r8_11 : G.red 8 11) (r6_10 : G.red 6 10) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e5 G with r0_7|b0_7
  · exact Or.inl (fast9 95685831574305 0 1 2 3 11 8 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_11 (r11_8 G r8_11) r8_10 (r10_6 G r6_10) (r6_7 G) (r7_0 G r0_7))
  · rcases e53 G with r7_9|b7_9
    · exact Or.inl (fast9 129949688170785 0 1 9 7 6 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_7 G r7_9) (r7_6 G) r6_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
    · rcases e23 G with r2_7|b2_7
      · exact Or.inl (fast9 94783603214625 0 1 9 8 11 10 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_2 G r2_7) (r2_0 G r0_2))
      · rcases e32 G with r3_8|b3_8
        · rcases e15 G with r1_7|b1_7
          · exact Or.inl (fast9 128669502703905 0 1 7 6 10 8 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_10 (r10_8 G r8_10) r8_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
          · rcases e48 G with r6_8|b6_8
            · exact Or.inl (fast9 129965794298145 0 1 9 8 6 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_6 G r6_8) r6_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
            · rcases e41 G with r4_11|b4_11
              · rcases e29 G with r3_5|b3_5
                · exact Or.inl (fast9 92371869403425 0 1 8 10 11 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
                · rcases e39 G with r4_9|b4_9
                  · exact Or.inl (fast9 94794223487265 0 1 9 4 11 10 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_4 G r4_9) r4_11 (r11_10 G) (r10_8 G r8_10) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                  · rcases e12 G with r1_4|b1_4
                    · rcases e51 G with r6_11|b6_11
                      · exact Or.inl (fast9 128866299447585 0 1 9 8 10 6 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_6 G r6_10) r6_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                      · exact Or.inr (fast10 92939714363425 0 1 7 10 11 6 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_10 (b10_11 G) (b11_6 G b6_11) b6_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_0 G b0_5))
                    · exact Or.inr (fast10 298343176225 0 1 4 9 8 6 7 2 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_5 (b5_0 G b0_5))
              · rcases e14 G with r1_6|b1_6
                · rcases e25 G with r2_9|b2_9
                  · exact Or.inl (fast9 92938847676705 0 1 6 10 11 3 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_10 (r10_11 G) (r11_3 G r3_11) r3_8 (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
                  · exact Or.inr (fast10 443332248865 0 1 7 3 2 9 8 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_3 G b3_7) (b3_2 G) b2_9 (b9_8 G) (b8_6 G b6_8) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                · exact Or.inr (fast10 150996611694625 0 1 6 8 9 5 4 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_11 (b11_10 G) (b10_7 G b7_10) (b7_0 G b0_7))
        · rcases e12 G with r1_4|b1_4
          · rcases e51 G with r6_11|b6_11
            · exact Or.inl (fast9 128866299447585 0 1 9 8 10 6 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_6 G r6_10) r6_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
            · exact Or.inr (fast10 150923663253760 2 3 8 9 5 4 6 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 b6_11 (b11_10 G) (b10_7 G b7_10) (b7_2 G b2_7))
          · exact Or.inr (fast10 654255027745 0 1 4 6 7 2 3 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_8 (b8_9 G) (b9_5 G b5_9) (b5_0 G b0_5))

theorem b910_163 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (r1_9 : G.red 1 9) (r3_11 : G.red 3 11) (b0_5 : G.blue 0 5) (b3_7 : G.blue 3 7) (r1_8 : G.red 1 8) (b5_9 : G.blue 5 9) (r1_2 : G.red 1 2) (b7_10 : G.blue 7 10) (r8_11 : G.red 8 11) (b6_10 : G.blue 6 10) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e41 G with r4_11|b4_11
  · rcases e29 G with r3_5|b3_5
    · exact Or.inl (fast9 92371869403425 0 1 8 10 11 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
    · rcases e46 G with r5_10|b5_10
      · exact Or.inl (fast9 127556239395105 0 1 8 10 5 4 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_10 (r10_5 G r5_10) (r5_4 G) r4_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
      · rcases e6 G with r0_8|b0_8
        · rcases e21 G with r2_5|b2_5
          · exact Or.inl (fast9 111274021554465 0 1 9 8 10 11 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) (r5_2 G r2_5) (r2_0 G r0_2))
          · rcases e52 G with r7_8|b7_8
            · rcases e42 G with r5_6|b5_6
              · exact Or.inl (fast9 70409670439425 0 2 3 11 4 5 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_4 G r4_11) (r4_5 G) r5_6 (r6_7 G) r7_8 (r8_0 G r0_8))
              · rcases e43 G with r5_7|b5_7
                · exact Or.inl (fast9 88001740161825 0 1 2 3 11 4 5 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_11 (r11_4 G r4_11) (r4_5 G) r5_7 r7_8 (r8_0 G r0_8))
                · rcases e59 G with r9_11|b9_11
                  · rcases e30 G with r3_6|b3_6
                    · exact Or.inl (fast9 70598105532705 0 1 9 11 8 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 r9_11 (r11_8 G r8_11) (r8_7 G r7_8) (r7_6 G) (r6_3 G r3_6) (r3_2 G) (r2_0 G r0_2))
                    · rcases e49 G with r6_9|b6_9
                      · exact Or.inl (fast9 88414166729505 0 1 2 3 11 9 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_11 (r11_9 G r9_11) (r9_6 G r6_9) (r6_7 G) r7_8 (r8_0 G r0_8))
                      · rcases e12 G with r1_4|b1_4
                        · rcases e22 G with r2_6|b2_6
                          · exact Or.inl (fast9 70409664026145 0 1 4 11 3 2 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_11 (r11_3 G r3_11) (r3_2 G) r2_6 (r6_7 G) r7_8 (r8_0 G r0_8))
                          · rcases e7 G with r0_9|b0_9
                            · rcases e44 G with r5_8|b5_8
                              · exact Or.inl (fast9 88613773001505 0 1 2 3 11 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_11 (r11_4 G r4_11) (r4_5 G) r5_8 (r8_9 G) (r9_0 G r0_9))
                              · rcases e2 G with r0_4|b0_4
                                · exact Or.inl (fast9 76373109060225 0 2 3 11 10 8 9 1 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_1 G r1_9) r1_4 (r4_0 G r0_4))
                                · rcases e19 G with r1_11|b1_11
                                  · rcases e15 G with r1_7|b1_7
                                    · rcases e4 G with r0_6|b0_6
                                      · exact Or.inl (fast9 88405610349345 0 1 2 3 11 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_11 (r11_9 G r9_11) (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_0 G r0_6))
                                      · rcases e51 G with r6_11|b6_11
                                        · exact Or.inl (fast9 88615744979745 0 1 2 3 11 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_11 (r11_6 G r6_11) (r6_7 G) r7_8 (r8_9 G) (r9_0 G r0_9))
                                        · rcases e25 G with r2_9|b2_9
                                          · exact Or.inl (fast9 111687134902305 0 1 7 8 10 11 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_8 r8_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_9 (r9_0 G r0_9))
                                          · exact Or.inr (fast10 93085741031680 2 3 7 10 11 6 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 b7_10 (b10_11 G) (b11_6 G b6_11) (b6_4 G b4_6) (b4_5 G) b5_8 (b8_9 G) (b9_2 G b2_9))
                                    · exact Or.inr (fast10 516312155425 0 1 7 3 2 6 9 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_3 G b3_7) (b3_2 G) b2_6 b6_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) (b4_0 G b0_4))
                                  · exact Or.inr (fast10 57176909051425 0 1 11 10 5 2 3 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_5 G b5_10) (b5_2 G b2_5) (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_0 G b0_4))
                            · rcases e19 G with r1_11|b1_11
                              · rcases e44 G with r5_8|b5_8
                                · exact Or.inl (fast9 123579098433825 0 1 4 5 8 9 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_8 (r8_9 G) r9_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                                · rcases e18 G with r1_10|b1_10
                                  · rcases e14 G with r1_6|b1_6
                                    · exact Or.inl (fast9 123580218116385 0 1 6 7 8 9 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_8 (r8_9 G) r9_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                                    · rcases e20 G with r2_4|b2_4
                                      · rcases e37 G with r4_7|b4_7
                                        · exact Or.inl (fast9 123580167981345 0 1 4 7 8 9 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_7 r7_8 (r8_9 G) r9_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                                        · exact Or.inr (fast10 727519286305 0 1 6 2 3 7 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_2 G b2_6) (b2_3 G) b3_7 (b7_4 G b4_7) (b4_5 G) b5_8 (b8_9 G) (b9_0 G b0_9))
                                      · exact Or.inr (fast10 726982415905 0 1 6 7 3 2 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_4 (b4_5 G) b5_8 (b8_9 G) (b9_0 G b0_9))
                                  · exact Or.inr (fast10 4025802057505 0 1 10 6 7 3 2 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_6 G b6_10) (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_5 b5_8 (b8_9 G) (b9_0 G b0_9))
                              · exact Or.inr (fast10 57864103163425 0 1 11 10 5 2 3 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_5 G b5_10) (b5_2 G b2_5) (b2_3 G) b3_7 (b7_6 G) b6_9 (b9_0 G b0_9))
                        · rcases e4 G with r0_6|b0_6
                          · exact Or.inl (fast9 88405610349345 0 1 2 3 11 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_11 (r11_9 G r9_11) (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_0 G r0_6))
                          · rcases e27 G with r2_11|b2_11
                            · rcases e24 G with r2_8|b2_8
                              · rcases e51 G with r6_11|b6_11
                                · exact Or.inl (fast9 123370083485985 0 1 9 8 7 6 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) r6_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                                · exact Or.inr (fast10 167127818659105 0 1 4 5 2 3 7 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_7 b7_10 (b10_11 G) (b11_6 G b6_11) (b6_0 G b0_6))
                              · exact Or.inr (fast10 654349395745 0 1 4 5 7 3 2 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_7 (b7_3 G b3_7) (b3_2 G) b2_8 (b8_9 G) (b9_6 G b6_9) (b6_0 G b0_6))
                            · exact Or.inr (fast10 131943983437345 0 1 4 5 3 2 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
                  · rcases e14 G with r1_6|b1_6
                    · exact Or.inl (fast9 129764971022625 0 1 6 7 8 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_8 r8_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                    · rcases e2 G with r0_4|b0_4
                      · rcases e25 G with r2_9|b2_9
                        · rcases e32 G with r3_8|b3_8
                          · exact Or.inl (fast9 148665998595105 0 1 9 2 3 8 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) (r2_3 G) r3_8 r8_10 (r10_11 G) (r11_4 G r4_11) (r4_0 G r0_4))
                          · exact Or.inr (fast10 151141033725985 0 1 6 7 3 8 9 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) b3_8 (b8_9 G) b9_11 (b11_10 G) (b10_5 G b5_10) (b5_0 G b0_5))
                        · exact Or.inr (fast10 151115263923745 0 1 6 7 3 2 9 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_9 b9_11 (b11_10 G) (b10_5 G b5_10) (b5_0 G b0_5))
                      · rcases e24 G with r2_8|b2_8
                        · rcases e44 G with r5_8|b5_8
                          · exact Or.inl (fast9 123368646281505 0 1 9 8 5 4 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) r4_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                          · exact Or.inr (fast10 111567204646945 0 1 6 7 10 11 9 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_5 G b5_8) (b5_4 G) (b4_0 G b0_4))
                        · exact Or.inr (fast10 580954773025 0 1 6 7 3 2 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))
            · rcases e12 G with r1_4|b1_4
              · rcases e7 G with r0_9|b0_9
                · rcases e11 G with r1_3|b1_3
                  · exact Or.inl (fast9 113902533030465 0 2 3 1 4 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) (r3_1 G r1_3) r1_4 r4_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                  · rcases e25 G with r2_9|b2_9
                    · rcases e2 G with r0_4|b0_4
                      · exact Or.inl (fast9 76373109060225 0 2 3 11 10 8 9 1 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_1 G r1_9) r1_4 (r4_0 G r0_4))
                      · exact Or.inr (fast10 444686021665 0 1 3 2 5 9 8 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_5 b5_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_0 G b0_4))
                    · exact Or.inr (fast10 371391542305 0 1 3 2 9 8 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                · rcases e14 G with r1_6|b1_6
                  · rcases e27 G with r2_11|b2_11
                    · rcases e43 G with r5_7|b5_7
                      · exact Or.inl (fast9 123146432055585 0 1 6 7 5 4 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_5 G r5_7) (r5_4 G) r4_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                      · rcases e19 G with r1_11|b1_11
                        · rcases e53 G with r7_9|b7_9
                          · exact Or.inl (fast9 148804561013025 0 1 6 7 9 8 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_9 (r9_8 G) r8_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
                          · rcases e23 G with r2_7|b2_7
                            · exact Or.inl (fast9 131981174138145 0 1 6 7 2 3 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                            · rcases e32 G with r3_8|b3_8
                              · rcases e42 G with r5_6|b5_6
                                · exact Or.inl (fast9 105591825860385 0 1 6 5 4 11 2 3 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_5 G r5_6) (r5_4 G) r4_11 (r11_2 G r2_11) (r2_3 G) r3_8 (r8_0 G r0_8))
                                · rcases e37 G with r4_7|b4_7
                                  · exact Or.inl (fast9 105592895407905 0 1 6 7 4 11 2 3 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_4 G r4_7) r4_11 (r11_2 G r2_11) (r2_3 G) r3_8 (r8_0 G r0_8))
                                  · rcases e34 G with r3_10|b3_10
                                    · exact Or.inl (fast9 92947387658865 0 2 3 10 11 4 1 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_10 (r10_11 G) (r11_4 G r4_11) (r4_1 G r1_4) r1_9 (r9_8 G) (r8_0 G r0_8))
                                    · rcases e13 G with r1_5|b1_5
                                      · exact Or.inl (fast9 94588068202785 0 1 5 4 11 10 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_10 G) (r10_8 G r8_10) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                                      · exact Or.inr (fast10 7325187331105 0 1 5 2 3 10 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_2 G b2_5) (b2_3 G) b3_10 (b10_6 G b6_10) (b6_7 G) b7_8 (b8_9 G) (b9_0 G b0_9))
                              · rcases e13 G with r1_5|b1_5
                                · exact Or.inl (fast9 70957161329265 0 2 3 11 4 5 1 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_4 G r4_11) (r4_5 G) (r5_1 G r1_5) r1_9 (r9_8 G) (r8_0 G r0_8))
                                · exact Or.inr (fast10 727547414305 0 1 5 4 6 7 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_8 (b8_9 G) (b9_0 G b0_9))
                        · exact Or.inr (fast10 57902606874145 0 1 11 10 5 2 3 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_5 G b5_10) (b5_2 G b2_5) (b2_3 G) b3_7 b7_8 (b8_9 G) (b9_0 G b0_9))
                    · exact Or.inr (fast10 95286116496385 0 5 3 2 11 10 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_3 G b3_5) (b3_2 G) b2_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) b7_8 (b8_9 G) (b9_0 G b0_9))
                  · exact Or.inr (fast10 728052823585 0 1 6 4 5 2 3 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_7 b7_8 (b8_9 G) (b9_0 G b0_9))
              · rcases e4 G with r0_6|b0_6
                · rcases e25 G with r2_9|b2_9
                  · rcases e43 G with r5_7|b5_7
                    · exact Or.inl (fast9 87963236451105 0 1 2 3 11 4 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_11 (r11_4 G r4_11) (r4_5 G) r5_7 (r7_6 G) (r6_0 G r0_6))
                    · rcases e42 G with r5_6|b5_6
                      · exact Or.inl (fast9 105849628853025 0 1 2 9 8 11 4 5 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_9 (r9_8 G) r8_11 (r11_4 G r4_11) (r4_5 G) r5_6 (r6_0 G r0_6))
                      · rcases e55 G with r7_11|b7_11
                        · exact Or.inl (fast9 130041023300385 0 1 2 9 8 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_9 (r9_8 G) r8_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
                        · rcases e18 G with r1_10|b1_10
                          · rcases e1 G with r0_3|b0_3
                            · rcases e37 G with r4_7|b4_7
                              · exact Or.inl (fast9 105851767948065 0 1 2 9 8 11 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_9 (r9_8 G) r8_11 (r11_4 G r4_11) r4_7 (r7_6 G) (r6_0 G r0_6))
                              · rcases e53 G with r7_9|b7_9
                                · exact Or.inl (fast9 88470034858785 0 1 2 3 11 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_11 (r11_8 G r8_11) (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_0 G r0_6))
                                · rcases e48 G with r6_8|b6_8
                                  · exact Or.inl (fast9 113490366845985 0 1 9 2 3 11 10 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) (r2_3 G) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_6 G r6_8) (r6_0 G r0_6))
                                  · rcases e20 G with r2_4|b2_4
                                    · exact Or.inl (fast9 111274013202465 0 1 9 8 10 11 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_11 G) (r11_4 G r4_11) (r4_2 G r2_4) (r2_3 G) (r3_0 G r0_3))
                                    · exact Or.inr (fast10 654573786145 0 1 4 2 3 7 6 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_2 G b2_4) (b2_3 G) b3_7 (b7_6 G) b6_8 (b8_9 G) (b9_5 G b5_9) (b5_0 G b0_5))
                            · exact Or.inr (fast10 508224055585 0 1 4 6 7 8 9 5 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 (b6_7 G) b7_8 (b8_9 G) (b9_5 G b5_9) (b5_2 G b2_5) (b2_3 G) (b3_0 G b0_3))
                          · rcases e49 G with r6_9|b6_9
                            · exact Or.inl (fast9 95137971585825 0 1 2 3 11 10 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_6 G r6_9) (r6_0 G r0_6))
                            · exact Or.inr (fast10 74175572672545 0 1 10 11 7 8 9 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_7 G b7_11) b7_8 (b8_9 G) (b9_6 G b6_9) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                  · exact Or.inr (fast10 508226148385 0 1 4 6 7 8 9 2 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 (b6_7 G) b7_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_5 (b5_0 G b0_5))
                · rcases e27 G with r2_11|b2_11
                  · rcases e33 G with r3_9|b3_9
                    · rcases e55 G with r7_11|b7_11
                      · rcases e49 G with r6_9|b6_9
                        · exact Or.inl (fast9 141121720173345 0 1 2 3 9 6 7 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_9 (r9_6 G r6_9) (r6_7 G) r7_11 (r11_8 G r8_11) (r8_0 G r0_8))
                        · exact Or.inr (fast10 654886266145 0 1 4 5 2 3 7 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_7 b7_8 (b8_9 G) (b9_6 G b6_9) (b6_0 G b0_6))
                      · exact Or.inr (fast10 150635144242465 0 1 4 5 2 3 7 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_7 b7_11 (b11_10 G) (b10_6 G b6_10) (b6_0 G b0_6))
                    · exact Or.inr (fast10 517984183585 0 1 4 5 2 3 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
                  · exact Or.inr (fast10 131943983437345 0 1 4 5 3 2 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
        · rcases e15 G with r1_7|b1_7
          · rcases e25 G with r2_9|b2_9
            · rcases e42 G with r5_6|b5_6
              · exact Or.inl (fast9 123146180397345 0 1 7 6 5 4 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_5 G r5_6) (r5_4 G) r4_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
              · rcases e43 G with r5_7|b5_7
                · exact Or.inl (fast9 106133746682145 0 1 7 5 4 11 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) (r5_4 G) r4_11 (r11_8 G r8_11) (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
                · rcases e49 G with r6_9|b6_9
                  · exact Or.inl (fast9 123515541948705 0 1 7 6 9 8 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_9 (r9_8 G) r8_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                  · rcases e19 G with r1_11|b1_11
                    · rcases e12 G with r1_4|b1_4
                      · rcases e30 G with r3_6|b3_6
                        · exact Or.inl (fast9 106133809289505 0 1 7 6 3 11 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_3 G r3_6) r3_11 (r11_8 G r8_11) (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
                        · rcases e21 G with r2_5|b2_5
                          · exact Or.inl (fast9 111274021554465 0 1 9 8 10 11 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) (r5_2 G r2_5) (r2_0 G r0_2))
                          · rcases e18 G with r1_10|b1_10
                            · rcases e44 G with r5_8|b5_8
                              · exact Or.inl (fast9 129763851340065 0 1 4 5 8 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_8 r8_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                              · rcases e9 G with r0_11|b0_11
                                · rcases e28 G with r3_4|b3_4
                                  · exact Or.inl (fast9 167568149267745 0 1 4 3 2 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) (r3_2 G) r2_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                                  · rcases e11 G with r1_3|b1_3
                                    · rcases e4 G with r0_6|b0_6
                                      · exact Or.inl (fast9 70804834366065 0 2 3 11 8 9 1 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_8 G r8_11) (r8_9 G) (r9_1 G r1_9) r1_7 (r7_6 G) (r6_0 G r0_6))
                                      · rcases e27 G with r2_11|b2_11
                                        · rcases e59 G with r9_11|b9_11
                                          · rcases e48 G with r6_8|b6_8
                                            · exact Or.inl (fast9 158764338546465 0 1 7 6 8 9 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_11 (r11_0 G r0_11))
                                            · rcases e22 G with r2_6|b2_6
                                              · exact Or.inl (fast9 167569021469985 0 1 7 6 2 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_2 G r2_6) r2_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                                              · rcases e47 G with r5_11|b5_11
                                                · exact Or.inl (fast9 95137824966945 0 1 4 5 11 10 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
                                                · rcases e39 G with r4_9|b4_9
                                                  · exact Or.inl (fast9 130038725052705 0 1 4 9 8 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_9 (r9_8 G) r8_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                                                  · exact Or.inr (fast10 132240338264320 2 3 4 9 8 5 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 b4_9 (b9_8 G) (b8_5 G b5_8) b5_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_2 G b2_6))
                                          · exact Or.inr (fast10 149097191326465 0 5 2 3 6 7 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_2 G b2_5) (b2_3 G) b3_6 (b6_7 G) b7_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_0 G b0_8))
                                        · exact Or.inr (fast10 95221440328705 0 5 3 2 11 10 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_3 G b3_5) (b3_2 G) b2_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) b6_9 (b9_8 G) (b8_0 G b0_8))
                                    · exact Or.inr (fast10 7260513252385 0 1 3 2 5 10 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_5 b5_10 (b10_7 G b7_10) (b7_6 G) b6_9 (b9_8 G) (b8_0 G b0_8))
                                · exact Or.inr (fast10 186034482603265 0 8 9 5 2 3 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_8 (b8_9 G) (b9_5 G b5_9) (b5_2 G b2_5) (b2_3 G) b3_6 (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
                            · exact Or.inr (fast10 3961977333025 0 1 10 5 2 3 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_5 G b5_10) (b5_2 G b2_5) (b2_3 G) b3_7 (b7_6 G) b6_9 (b9_8 G) (b8_0 G b0_8))
                      · rcases e21 G with r2_5|b2_5
                        · exact Or.inl (fast9 111274021554465 0 1 9 8 10 11 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) (r5_2 G r2_5) (r2_0 G r0_2))
                        · exact Or.inr (fast10 663442646305 0 1 4 5 2 3 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_7 (b7_6 G) b6_9 (b9_8 G) (b8_0 G b0_8))
                    · exact Or.inr (fast10 57838048141345 0 1 11 10 5 3 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_5 G b5_10) (b5_3 G b3_5) b3_7 (b7_6 G) b6_9 (b9_8 G) (b8_0 G b0_8))
            · rcases e13 G with r1_5|b1_5
              · rcases e8 G with r0_10|b0_10
                · rcases e22 G with r2_6|b2_6
                  · exact Or.inl (fast9 133076139140385 0 1 7 6 2 3 11 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_11 (r11_8 G r8_11) r8_10 (r10_0 G r0_10))
                  · rcases e59 G with r9_11|b9_11
                    · rcases e28 G with r3_4|b3_4
                      · exact Or.inl (fast9 115964117336865 0 1 2 3 4 11 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_4 r4_11 (r11_9 G r9_11) (r9_8 G) r8_10 (r10_0 G r0_10))
                      · rcases e19 G with r1_11|b1_11
                        · rcases e30 G with r3_6|b3_6
                          · exact Or.inl (fast9 115964989427745 0 1 7 6 3 11 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_3 G r3_6) r3_11 (r11_9 G r9_11) (r9_8 G) r8_10 (r10_0 G r0_10))
                          · rcases e40 G with r4_10|b4_10
                            · exact Or.inl (fast9 128668633696545 0 1 5 4 10 8 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_8 G r8_10) r8_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                            · exact Or.inr (fast10 5061168297985 0 5 4 10 6 7 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) b4_10 (b10_6 G b6_10) (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_9 (b9_8 G) (b8_0 G b0_8))
                        · exact Or.inr (fast10 57836035274785 0 1 11 10 5 4 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_9 (b9_8 G) (b8_0 G b0_8))
                    · exact Or.inr (fast10 149097191322625 0 5 3 2 6 7 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_3 G b3_5) (b3_2 G) b2_6 (b6_7 G) b7_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_0 G b0_8))
                · exact Or.inr (fast10 11212421551105 0 8 9 2 3 5 4 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_5 (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_0 G b0_10))
              · exact Or.inr (fast10 663122901025 0 1 5 4 6 7 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_9 (b9_8 G) (b8_0 G b0_8))
          · rcases e22 G with r2_6|b2_6
            · rcases e27 G with r2_11|b2_11
              · rcases e59 G with r9_11|b9_11
                · rcases e43 G with r5_7|b5_7
                  · exact Or.inl (fast9 70383648966945 0 1 8 11 4 5 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_11 (r11_4 G r4_11) (r4_5 G) r5_7 (r7_6 G) (r6_2 G r2_6) (r2_0 G r0_2))
                  · rcases e37 G with r4_7|b4_7
                    · exact Or.inl (fast9 88250706692385 0 1 8 9 11 4 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) r9_11 (r11_4 G r4_11) r4_7 (r7_6 G) (r6_2 G r2_6) (r2_0 G r0_2))
                    · rcases e42 G with r5_6|b5_6
                      · exact Or.inl (fast9 88248834984225 0 1 8 9 11 4 5 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) r9_11 (r11_4 G r4_11) (r4_5 G) r5_6 (r6_2 G r2_6) (r2_0 G r0_2))
                      · rcases e34 G with r3_10|b3_10
                        · rcases e20 G with r2_4|b2_4
                          · rcases e5 G with r0_7|b0_7
                            · exact Or.inl (fast9 88251243194145 0 1 8 9 11 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) r9_11 (r11_3 G r3_11) (r3_2 G) r2_6 (r6_7 G) (r7_0 G r0_7))
                            · rcases e9 G with r0_11|b0_11
                              · exact Or.inl (fast9 164050571388705 0 1 9 8 10 3 2 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_3 G r3_10) (r3_2 G) r2_4 r4_11 (r11_0 G r0_11))
                              · rcases e33 G with r3_9|b3_9
                                · exact Or.inl (fast9 130030135433505 0 1 8 9 3 10 11 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_3 G r3_9) r3_10 (r10_11 G) (r11_4 G r4_11) (r4_2 G r2_4) (r2_0 G r0_2))
                                · exact Or.inr (fast10 186034484035585 0 8 9 3 5 4 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_8 (b8_9 G) (b9_3 G b3_9) b3_5 (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
                          · exact Or.inr (fast10 662306125345 0 1 7 6 4 2 3 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_2 G b2_4) (b2_3 G) b3_5 b5_9 (b9_8 G) (b8_0 G b0_8))
                        · rcases e25 G with r2_9|b2_9
                          · rcases e39 G with r4_9|b4_9
                            · rcases e21 G with r2_5|b2_5
                              · exact Or.inl (fast9 92784187345185 0 1 8 10 11 9 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_10 (r10_11 G) (r11_9 G r9_11) (r9_4 G r4_9) (r4_5 G) (r5_2 G r2_5) (r2_0 G r0_2))
                              · exact Or.inr (fast10 6159863932705 0 1 7 6 10 3 2 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_10 (b10_3 G b3_10) (b3_2 G) b2_5 b5_9 (b9_8 G) (b8_0 G b0_8))
                            · exact Or.inr (fast10 6159863406625 0 1 7 6 10 3 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_10 (b10_3 G b3_10) b3_5 (b5_4 G) b4_9 (b9_8 G) (b8_0 G b0_8))
                          · exact Or.inr (fast10 7259305572385 0 1 7 4 5 10 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_4 G b4_7) (b4_5 G) b5_10 (b10_3 G b3_10) (b3_2 G) b2_9 (b9_8 G) (b8_0 G b0_8))
                · exact Or.inr (fast10 149096373747745 0 1 7 6 4 5 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_0 G b0_8))
              · exact Or.inr (fast10 113911936337185 0 1 7 3 2 11 10 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_3 G b3_7) (b3_2 G) b2_11 (b11_10 G) (b10_5 G b5_10) b5_9 (b9_8 G) (b8_0 G b0_8))
            · exact Or.inr (fast10 662339798305 0 1 7 3 2 6 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_3 G b3_7) (b3_2 G) b2_6 (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) (b8_0 G b0_8))
  · rcases e22 G with r2_6|b2_6
    · rcases e15 G with r1_7|b1_7
      · exact Or.inl (fast9 113903119914000 1 7 6 2 3 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_7 (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_1 G r1_9))
      · rcases e38 G with r4_8|b4_8
        · rcases e43 G with r5_7|b5_7
          · exact Or.inl (fast9 225358186785 0 1 9 8 4 5 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) r5_7 (r7_6 G) (r6_2 G r2_6) (r2_0 G r0_2))
          · rcases e6 G with r0_8|b0_8
            · rcases e46 G with r5_10|b5_10
              · exact Or.inl (fast9 94596662575905 0 1 2 3 11 10 5 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) r4_8 (r8_0 G r0_8))
              · rcases e1 G with r0_3|b0_3
                · rcases e53 G with r7_9|b7_9
                  · exact Or.inl (fast9 141181279310625 0 1 2 6 7 9 8 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_6 (r6_7 G) r7_9 (r9_8 G) r8_11 (r11_3 G r3_11) (r3_0 G r0_3))
                  · rcases e55 G with r7_11|b7_11
                    · exact Or.inl (fast9 92373589727265 0 1 8 10 11 7 6 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_2 G r2_6) (r2_3 G) (r3_0 G r0_3))
                    · rcases e26 G with r2_10|b2_10
                      · rcases e48 G with r6_8|b6_8
                        · exact Or.inl (fast9 148657491973665 0 1 9 8 6 2 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_6 G r6_8) (r6_2 G r2_6) r2_10 (r10_11 G) (r11_3 G r3_11) (r3_0 G r0_3))
                        · exact Or.inr (fast10 148731339538465 0 1 7 9 8 6 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_9 (b9_8 G) (b8_6 G b6_8) b6_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
                      · rcases e30 G with r3_6|b3_6
                        · exact Or.inl (fast9 111274146953505 0 1 9 8 10 11 3 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_11 G) (r11_3 G r3_11) r3_6 (r6_2 G r2_6) (r2_0 G r0_2))
                        · exact Or.inr (fast10 148434953262625 0 1 7 6 3 2 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
                · rcases e21 G with r2_5|b2_5
                  · rcases e59 G with r9_11|b9_11
                    · exact Or.inl (fast9 70613565199905 0 1 9 11 3 2 5 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 r9_11 (r11_3 G r3_11) (r3_2 G) r2_5 (r5_4 G) r4_8 (r8_0 G r0_8))
                    · rcases e24 G with r2_8|b2_8
                      · rcases e12 G with r1_4|b1_4
                        · exact Or.inl (fast9 131980054455585 0 1 4 5 2 3 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                        · exact Or.inr (fast10 113595849613345 0 1 4 5 9 11 10 6 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 b9_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_3 G b3_7) (b3_0 G b0_3))
                      · exact Or.inr (fast10 141245110895905 0 1 7 3 2 8 9 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_3 G b3_7) (b3_2 G) b2_8 (b8_9 G) b9_11 (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
                  · exact Or.inr (fast10 113250578835745 0 1 7 6 4 11 10 5 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) b4_11 (b11_10 G) (b10_5 G b5_10) (b5_2 G b2_5) (b2_3 G) (b3_0 G b0_3))
            · exact Or.inr (fast10 111712980631585 0 1 7 6 10 11 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_9 (b9_8 G) (b8_0 G b0_8))
        · exact Or.inr (fast10 111704392794145 0 1 7 6 10 11 4 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_10 (b10_11 G) (b11_4 G b4_11) b4_8 (b8_9 G) (b9_5 G b5_9) (b5_0 G b0_5))
    · rcases e15 G with r1_7|b1_7
      · rcases e48 G with r6_8|b6_8
        · exact Or.inl (fast9 129764719364385 0 1 7 6 8 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_8 r8_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
        · exact Or.inr (fast10 92948368072960 2 3 7 10 11 4 5 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 b7_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_9 (b9_8 G) (b8_6 G b6_8) (b6_2 G b2_6))
      · exact Or.inr (fast10 148434986812705 0 1 7 3 2 6 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_3 G b3_7) (b3_2 G) b2_6 b6_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))

theorem b910_164 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (r1_9 : G.red 1 9) (r3_11 : G.red 3 11) (b0_5 : G.blue 0 5) (b3_7 : G.blue 3 7) (r1_8 : G.red 1 8) (b5_9 : G.blue 5 9) (r1_2 : G.red 1 2) (b7_10 : G.blue 7 10) (b8_11 : G.blue 8 11) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e22 G with r2_6|b2_6
  · rcases e12 G with r1_4|b1_4
    · rcases e26 G with r2_10|b2_10
      · rcases e43 G with r5_7|b5_7
        · exact Or.inl (fast9 8350577329680 1 4 5 7 6 2 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) r5_7 (r7_6 G) (r6_2 G r2_6) r2_10 (r10_8 G r8_10) (r8_9 G) (r9_1 G r1_9))
        · rcases e53 G with r7_9|b7_9
          · exact Or.inl (fast9 74296609232400 1 8 10 11 3 2 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_8 r8_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_6 (r6_7 G) r7_9 (r9_1 G r1_9))
          · rcases e47 G with r5_11|b5_11
            · exact Or.inl (fast9 78718163899920 1 4 5 11 3 2 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) r5_11 (r11_3 G r3_11) (r3_2 G) r2_10 (r10_8 G r8_10) (r8_9 G) (r9_1 G r1_9))
            · rcases e14 G with r1_6|b1_6
              · rcases e55 G with r7_11|b7_11
                · exact Or.inl (fast9 111276025973025 0 1 9 8 10 11 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_2 G r2_6) (r2_0 G r0_2))
                · rcases e25 G with r2_9|b2_9
                  · rcases e29 G with r3_5|b3_5
                    · exact Or.inl (fast9 111274021712400 1 2 9 8 10 11 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 r2_9 (r9_8 G) r8_10 (r10_11 G) (r11_3 G r3_11) r3_5 (r5_4 G) (r4_1 G r1_4))
                    · rcases e1 G with r0_3|b0_3
                      · exact Or.inl (fast9 148803487306785 0 1 6 2 9 8 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) r2_9 (r9_8 G) r8_10 (r10_11 G) (r11_3 G r3_11) (r3_0 G r0_3))
                      · rcases e8 G with r0_10|b0_10
                        · rcases e20 G with r2_4|b2_4
                          · rcases e37 G with r4_7|b4_7
                            · exact Or.inl (fast9 150634250860065 0 1 4 7 6 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_7 (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_11 (r11_10 G) (r10_0 G r0_10))
                            · rcases e42 G with r5_6|b5_6
                              · exact Or.inl (fast9 150633181312545 0 1 4 5 6 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_6 (r6_2 G r2_6) (r2_3 G) r3_11 (r11_10 G) (r10_0 G r0_10))
                              · rcases e7 G with r0_9|b0_9
                                · exact Or.inl (fast9 113902532908065 0 1 4 2 3 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) (r2_3 G) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                                · exact Or.inr (fast10 149161617137665 0 3 5 4 6 7 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 b3_5 (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
                          · exact Or.inr (fast10 113548352692480 2 3 5 9 8 11 10 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 b5_9 (b9_8 G) b8_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) (b4_2 G b2_4))
                        · exact Or.inr (fast10 169841884667905 0 3 5 4 6 7 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 b3_5 (b5_4 G) b4_6 (b6_7 G) b7_9 (b9_8 G) b8_11 (b11_10 G) (b10_0 G b0_10))
                  · rcases e30 G with r3_6|b3_6
                    · exact Or.inl (fast9 111274146953505 0 1 9 8 10 11 3 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_11 G) (r11_3 G r3_11) r3_6 (r6_2 G r2_6) (r2_0 G r0_2))
                    · exact Or.inr (fast10 149161585680640 2 3 6 4 5 7 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_6 (b6_4 G b4_6) (b4_5 G) b5_7 b7_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_2 G b2_9))
              · rcases e2 G with r0_4|b0_4
                · exact Or.inl (fast9 76373109060225 0 2 3 11 10 8 9 1 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_1 G r1_9) r1_4 (r4_0 G r0_4))
                · exact Or.inr (fast10 111631629156385 0 1 6 7 10 11 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))
      · exact Or.inr (fast10 169841065795840 2 3 7 6 4 5 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) b8_11 (b11_10 G) (b10_2 G b2_10))
    · exact Or.inr (fast10 130396627075105 0 1 4 6 7 10 11 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_5 G b5_9) (b5_0 G b0_5))
  · exact Or.inr (fast10 92866764939520 2 3 7 10 11 8 9 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 b7_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_2 G b2_6))

theorem b910_165 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (_r8_10 : G.red 8 10) (r1_9 : G.red 1 9) (r3_11 : G.red 3 11) (b0_5 : G.blue 0 5) (b3_7 : G.blue 3 7) (r1_8 : G.red 1 8) (b5_9 : G.blue 5 9) (b1_2 : G.blue 1 2) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e38 G with r4_8|b4_8
  · rcases e51 G with r6_11|b6_11
    · rcases e53 G with r7_9|b7_9
      · exact Or.inl (fast9 123434507995425 0 1 8 9 7 6 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) r6_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
      · rcases e32 G with r3_8|b3_8
        · rcases e46 G with r5_10|b5_10
          · exact Or.inl (fast9 129755262519585 0 1 8 4 5 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_4 G r4_8) (r4_5 G) r5_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
          · rcases e9 G with r0_11|b0_11
            · rcases e23 G with r2_7|b2_7
              · exact Or.inl (fast9 158555025987105 0 1 9 8 3 2 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) r2_7 (r7_6 G) r6_11 (r11_0 G r0_11))
              · rcases e48 G with r6_8|b6_8
                · rcases e43 G with r5_7|b5_7
                  · exact Or.inl (fast9 158555032584225 0 1 9 8 4 5 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) r5_7 (r7_6 G) r6_11 (r11_0 G r0_11))
                  · rcases e41 G with r4_11|b4_11
                    · rcases e21 G with r2_5|b2_5
                      · exact Or.inl (fast9 158553020585505 0 1 9 8 3 2 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) r2_5 (r5_4 G) r4_11 (r11_0 G r0_11))
                      · rcases e15 G with r1_7|b1_7
                        · exact Or.inl (fast9 123167649990945 0 1 7 6 8 4 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_8 (r8_4 G r4_8) r4_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                        · rcases e13 G with r1_5|b1_5
                          · exact Or.inl (fast9 123166881253665 0 1 5 4 8 6 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_8 (r8_6 G r6_8) r6_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                          · rcases e34 G with r3_10|b3_10
                            · exact Or.inl (fast9 113473036323105 0 1 9 8 4 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_4 G r4_8) r4_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
                            · rcases e57 G with r8_11|b8_11
                              · rcases e55 G with r7_11|b7_11
                                · exact Or.inl (fast9 123370335144225 0 1 9 8 6 7 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) r7_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                                · exact Or.inr (fast10 111052698764065 0 1 2 3 10 11 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                              · exact Or.inr (fast10 151076827317025 0 1 2 3 7 9 8 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 b7_9 (b9_8 G) b8_11 (b11_10 G) (b10_5 G b5_10) (b5_0 G b0_5))
                    · exact Or.inr (fast10 150634546807585 0 1 2 3 7 6 4 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) b4_11 (b11_10 G) (b10_5 G b5_10) (b5_0 G b0_5))
                · exact Or.inr (fast10 443869119265 0 1 2 3 7 9 8 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 b7_9 (b9_8 G) (b8_6 G b6_8) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
            · exact Or.inr (fast10 185818916799265 0 1 2 3 7 6 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_11 G) (b11_0 G b0_11))
        · exact Or.inr (fast10 435816055585 0 1 2 3 8 9 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
    · rcases e40 G with r4_10|b4_10
      · exact Or.inl (fast9 129965710739745 0 1 9 8 4 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_4 G r4_8) r4_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
      · exact Or.inr (fast10 131942849266465 0 1 2 3 7 6 11 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 (b7_6 G) b6_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) (b5_0 G b0_5))
  · exact Or.inr (fast10 654288831265 0 1 2 3 7 6 4 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) b4_8 (b8_9 G) (b9_5 G b5_9) (b5_0 G b0_5))
end WildCycles.Offset
