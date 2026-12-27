import FivePairs
set_option autoImplicit false
set_option maxHeartbeats 80000000
set_option maxRecDepth 8192
namespace WildCycles.Diagonal
open WildCycles.Offset

/- By fivePairs and color symmetry it suffices to treat a fixed red path on
   five pairs. The remaining branches exhibit explicit 9-cycles. -/
private def DoneD (G : Game 12) := Has 12 9 G.red ∨ Has 12 9 G.blue

private theorem viaD (u : Ren) (G : Game 12) (h : DoneD (u.game G)) : DoneD G :=
  u.pull G h

variable (G : Game 12)

private theorem chainD5 (r0_2 : G.red 0 2) (r1_5 : G.red 1 5) (r4_6 : G.red 4 6) (r3_8 : G.red 3 8) : DoneD G := by
  rcases e49 G with r6_9|b6_9
  · exact Or.inl (fast9 0x6705348921 0 1 5 4 6 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 r6_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
  · rcases e52 G with r7_8|b7_8
    · exact Or.inl (fast9 0x765348921 0 1 5 4 6 7 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_7 G) r7_8 (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
    · rcases e34 G with r3_10|b3_10
      · rcases e54 G with r7_10|b7_10
        · exact Or.inl (fast9 0x70065348921 0 1 5 4 6 7 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_7 G) r7_10 (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
        · rcases e51 G with r6_11|b6_11
          · exact Or.inl (fast9 0x670005348921 0 1 5 4 6 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 r6_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
          · rcases e39 G with r4_9|b4_9
            · rcases e26 G with r2_10|b2_10
              · exact Or.inl (fast9 0x85600347921 0 1 5 4 9 8 3 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_8 G) (r8_3 G r3_8) r3_10 (r10_2 G r2_10) (r2_0 G r0_2))
              · rcases e9 G with r0_11|b0_11
                · exact Or.inl (fast9 0x985600347021 0 1 5 4 9 8 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_8 G) (r8_3 G r3_8) r3_10 (r10_11 G) (r11_0 G r0_11))
                · rcases e15 G with r1_7|b1_7
                  · exact Or.inl (fast9 0x6734058921 0 1 7 6 4 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) r4_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                  · rcases e42 G with r5_6|b5_6
                    · exact Or.inl (fast9 0x6704358921 0 1 5 6 4 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_6 (r6_4 G r4_6) r4_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                    · rcases e56 G with r8_10|b8_10
                      · exact Or.inl (fast9 0x75600348921 0 1 5 4 9 8 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_8 G) r8_10 (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
                      · rcases e59 G with r9_11|b9_11
                        · exact Or.inl (fast9 0x675000348921 0 1 5 4 9 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 r9_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
                        · rcases e27 G with r2_11|b2_11
                          · rcases e12 G with r1_4|b1_4
                            · exact Or.inl (fast9 0x874500036921 0 1 4 9 8 3 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_9 (r9_8 G) (r8_3 G r3_8) r3_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
                            · exact Or.inr (fast9 0x908765430021 0 1 4 5 6 7 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 (b6_7 G) b7_8 (b8_9 G) b9_11 (b11_0 G b0_11))
                          · exact Or.inr (fast9 0x975634000821 0 1 7 6 9 8 10 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_9 (b9_8 G) b8_10 (b10_2 G b2_10) b2_11 (b11_0 G b0_11))
            · rcases e47 G with r5_11|b5_11
              · rcases e14 G with r1_6|b1_6
                · exact Or.inl (fast9 0x670003548921 0 1 6 4 5 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) r5_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
                · rcases e2 G with r0_4|b0_4
                  · rcases e43 G with r5_7|b5_7
                    · exact Or.inl (fast9 0x540078693201 0 2 3 10 11 5 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_10 (r10_11 G) (r11_5 G r5_11) r5_7 (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
                    · rcases e16 G with r1_8|b1_8
                      · rcases e7 G with r0_9|b0_9
                        · exact Or.inl (fast9 0x549800603271 0 2 3 10 11 5 1 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_10 (r10_11 G) (r11_5 G r5_11) (r5_1 G r1_5) r1_8 (r8_9 G) (r9_0 G r0_9))
                        · exact Or.inr (fast9 0x459063780021 0 1 6 11 10 7 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_11 (b11_10 G) (b10_7 G b7_10) (b7_5 G b5_7) (b5_4 G) b4_9 (b9_0 G b0_9))
                      · exact Or.inr (fast9 0x348952670010 1 6 11 10 7 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 b6_11 (b11_10 G) (b10_7 G b7_10) (b7_5 G b5_7) (b5_4 G) b4_9 (b9_8 G) (b8_1 G b1_8))
                  · exact Or.inr (fast9 0x458763090021 0 1 6 11 10 7 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_11 (b11_10 G) (b10_7 G b7_10) b7_8 (b8_9 G) (b9_4 G b4_9) (b4_0 G b0_4))
              · rcases e31 G with r3_7|b3_7
                · rcases e26 G with r2_10|b2_10
                  · exact Or.inl (fast9 0x80065347921 0 1 5 4 6 7 3 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_7 G) (r7_3 G r3_7) r3_10 (r10_2 G r2_10) (r2_0 G r0_2))
                  · rcases e24 G with r2_8|b2_8
                    · exact Or.inl (fast9 0x865347921 0 1 5 4 6 7 3 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_7 G) (r7_3 G r3_7) r3_8 (r8_2 G r2_8) (r2_0 G r0_2))
                    · exact Or.inr (fast9 0x895234760100 2 8 7 6 9 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl b2_8 (b8_7 G b7_8) (b7_6 G) b6_9 (b9_4 G b4_9) (b4_5 G) b5_11 (b11_10 G) (b10_2 G b2_10))
                · rcases e22 G with r2_6|b2_6
                  · rcases e9 G with r0_11|b0_11
                    · exact Or.inl (fast9 0x980005347621 0 1 5 4 6 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_2 G r2_6) (r2_3 G) r3_10 (r10_11 G) (r11_0 G r0_11))
                    · rcases e16 G with r1_8|b1_8
                      · rcases e57 G with r8_11|b8_11
                        · exact Or.inl (fast9 0x870904236510 1 5 4 6 2 3 10 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_6 (r6_2 G r2_6) (r2_3 G) r3_10 (r10_11 G) (r11_8 G r8_11) (r8_1 G r1_8))
                        · rcases e5 G with r0_7|b0_7
                          · exact Or.inl (fast9 0x498673251 0 2 3 8 1 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 (r8_1 G r1_8) r1_5 (r5_4 G) r4_6 (r6_7 G) (r7_0 G r0_7))
                          · rcases e21 G with r2_5|b2_5
                            · rcases e11 G with r1_3|b1_3
                              · rcases e3 G with r0_5|b0_5
                                · rcases e15 G with r1_7|b1_7
                                  · exact Or.inl (fast9 0x467983251 0 2 3 8 1 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 (r8_1 G r1_8) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                                  · rcases e25 G with r2_9|b2_9
                                    · exact Or.inl (fast9 0x5407983621 0 1 3 8 9 2 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_8 (r8_9 G) (r9_2 G r2_9) r2_6 (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                                    · exact Or.inr (fast9 0x906030874521 0 1 7 3 2 9 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_3 G b3_7) (b3_2 G) b2_9 (b9_4 G b4_9) (b4_5 G) b5_11 (b11_0 G b0_11))
                                · rcases e56 G with r8_10|b8_10
                                  · rcases e4 G with r0_6|b0_6
                                    · exact Or.inl (fast9 0x40309785621 0 1 8 10 3 2 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_10 (r10_3 G r3_10) (r3_2 G) r2_5 (r5_4 G) r4_6 (r6_0 G r0_6))
                                    · exact Or.inr (fast9 0x874569230001 0 5 4 9 8 7 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) b4_9 (b9_8 G) (b8_7 G b7_8) b7_10 (b10_11 G) (b11_6 G b6_11) (b6_0 G b0_6))
                                  · exact Or.inr (fast9 0x984765230001 0 5 4 9 6 7 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) b4_9 (b9_6 G b6_9) (b6_7 G) b7_8 b8_10 (b10_11 G) (b11_0 G b0_11))
                              · exact Or.inr (fast9 0x906045873021 0 1 3 7 6 9 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_7 (b7_6 G) b6_9 (b9_4 G b4_9) (b4_5 G) b5_11 (b11_0 G b0_11))
                            · exact Or.inr (fast9 0x907820563401 0 7 3 2 5 4 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 (b7_3 G b3_7) (b3_2 G) b2_5 (b5_4 G) b4_9 (b9_8 G) b8_11 (b11_0 G b0_11))
                      · exact Or.inr (fast9 0x906345870021 0 1 8 7 6 9 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_7 G b7_8) (b7_6 G) b6_9 (b9_4 G b4_9) (b4_5 G) b5_11 (b11_0 G b0_11))
                  · exact Or.inr (fast9 0x805439762100 2 3 7 8 9 4 5 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 b7_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_11 (b11_6 G b6_11) (b6_2 G b2_6))
      · rcases e23 G with r2_7|b2_7
        · rcases e6 G with r0_8|b0_8
          · exact Or.inl (fast9 0x965348721 0 1 5 4 6 7 2 3 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_8 (r8_0 G r0_8))
          · rcases e17 G with r1_9|b1_9
            · exact Or.inl (fast9 0x9854237610 1 5 4 6 7 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_6 (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_8 (r8_9 G) (r9_1 G r1_9))
            · rcases e19 G with r1_11|b1_11
              · rcases e57 G with r8_11|b8_11
                · exact Or.inl (fast9 0x900854237610 1 5 4 6 7 2 3 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_6 (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_8 r8_11 (r11_1 G r1_11))
                · rcases e31 G with r3_7|b3_7
                  · rcases e1 G with r0_3|b0_3
                    · rcases e22 G with r2_6|b2_6
                      · rcases e25 G with r2_9|b2_9
                        · exact Or.inl (fast9 0x7805349621 0 1 5 4 6 2 9 8 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_2 G r2_6) r2_9 (r9_8 G) (r8_3 G r3_8) (r3_0 G r0_3))
                        · rcases e9 G with r0_11|b0_11
                          · exact Or.inl (fast9 0x900045763281 0 2 3 7 6 4 5 1 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_1 G r1_5) r1_11 (r11_0 G r0_11))
                          · exact Or.inr (fast9 0x985234007601 0 8 7 6 9 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_8 (b8_7 G b7_8) (b7_6 G) b6_9 (b9_2 G b2_9) (b2_3 G) b3_10 (b10_11 G) (b11_0 G b0_11))
                      · exact Or.inr (fast9 0x873904006521 0 1 9 6 2 3 10 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_6 G b6_9) (b6_2 G b2_6) (b2_3 G) b3_10 (b10_11 G) (b11_8 G b8_11) (b8_0 G b0_8))
                    · exact Or.inr (fast9 0x783654009021 0 1 9 6 7 8 11 10 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_6 G b6_9) (b6_7 G) b7_8 b8_11 (b11_10 G) (b10_3 G b3_10) (b3_0 G b0_3))
                  · exact Or.inr (fast9 0x873954006021 0 1 9 6 7 3 10 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_6 G b6_9) (b6_7 G) (b7_3 G b3_7) b3_10 (b10_11 G) (b11_8 G b8_11) (b8_0 G b0_8))
              · rcases e31 G with r3_7|b3_7
                · rcases e24 G with r2_8|b2_8
                  · exact Or.inl (fast9 0x865347921 0 1 5 4 6 7 3 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_7 G) (r7_3 G r3_7) r3_8 (r8_2 G r2_8) (r2_0 G r0_2))
                  · exact Or.inr (fast9 0x982543007610 1 9 6 7 8 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_9 (b9_6 G b6_9) (b6_7 G) b7_8 (b8_2 G b2_8) (b2_3 G) b3_10 (b10_11 G) (b11_1 G b1_11))
                · exact Or.inr (fast9 0x348967005021 0 1 11 10 3 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_3 G b3_10) b3_7 (b7_6 G) b6_9 (b9_8 G) (b8_0 G b0_8))
        · rcases e41 G with r4_11|b4_11
          · rcases e59 G with r9_11|b9_11
            · exact Or.inl (fast9 0x506700348921 0 1 5 4 11 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_9 G r9_11) (r9_8 G) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
            · rcases e56 G with r8_10|b8_10
              · exact Or.inl (fast9 0x560700348921 0 1 5 4 11 10 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_10 G) (r10_8 G r8_10) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
              · rcases e39 G with r4_9|b4_9
                · rcases e42 G with r5_6|b5_6
                  · exact Or.inl (fast9 0x6704358921 0 1 5 6 4 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_6 (r6_4 G r4_6) r4_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                  · rcases e47 G with r5_11|b5_11
                    · exact Or.inl (fast9 0x406700358921 0 1 5 11 4 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_11 (r11_4 G r4_11) r4_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                    · exact Or.inr (fast9 0x635498702100 2 3 10 8 9 11 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_10 (b10_8 G b8_10) (b8_9 G) b9_11 (b11_5 G b5_11) b5_6 (b6_7 G) (b7_2 G b2_7))
                · rcases e44 G with r5_8|b5_8
                  · rcases e18 G with r1_10|b1_10
                    · exact Or.inl (fast9 0x430700658921 0 1 10 11 4 5 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) r5_8 (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                    · rcases e15 G with r1_7|b1_7
                      · exact Or.inl (fast9 0x734658921 0 1 7 6 4 5 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_8 (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                      · rcases e9 G with r0_11|b0_11
                        · rcases e50 G with r6_10|b6_10
                          · exact Or.inl (fast9 0x980407563201 0 2 3 8 5 4 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 (r8_5 G r5_8) (r5_4 G) r4_6 r6_10 (r10_11 G) (r11_0 G r0_11))
                          · rcases e4 G with r0_6|b0_6
                            · rcases e26 G with r2_10|b2_10
                              · exact Or.inl (fast9 0x980502436701 0 6 4 5 8 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_4 G r4_6) (r4_5 G) r5_8 (r8_3 G r3_8) (r3_2 G) r2_10 (r10_11 G) (r11_0 G r0_11))
                              · rcases e21 G with r2_5|b2_5
                                · rcases e31 G with r3_7|b3_7
                                  · exact Or.inl (fast9 0x900067385421 0 1 5 2 3 7 6 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) r4_11 (r11_0 G r0_11))
                                  · rcases e29 G with r3_5|b3_5
                                    · rcases e10 G with r1_2|b1_2
                                      · rcases e7 G with r0_9|b0_9
                                        · exact Or.inl (fast9 0x9802437651 0 6 4 5 1 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_4 G r4_6) (r4_5 G) (r5_1 G r1_5) r1_2 (r2_3 G) r3_8 (r8_9 G) (r9_0 G r0_9))
                                        · rcases e43 G with r5_7|b5_7
                                          · exact Or.inl (fast9 0x900067584321 0 1 2 3 5 7 6 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 r5_7 (r7_6 G) (r6_4 G r4_6) r4_11 (r11_0 G r0_11))
                                          · exact Or.inr (fast9 0x39060785421 0 1 10 2 3 7 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_2 G b2_10) (b2_3 G) b3_7 (b7_5 G b5_7) (b5_4 G) b4_9 (b9_0 G b0_9))
                                      · rcases e51 G with r6_11|b6_11
                                        · rcases e5 G with r0_7|b0_7
                                          · exact Or.inl (fast9 0x700498563201 0 2 3 8 5 4 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 (r8_5 G r5_8) (r5_4 G) r4_11 (r11_6 G r6_11) (r6_7 G) (r7_0 G r0_7))
                                          · exact Or.inr (fast9 0x57896004321 0 1 2 3 10 6 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_10 (b10_6 G b6_10) b6_9 (b9_8 G) (b8_7 G b7_8) (b7_0 G b0_7))
                                        · exact Or.inr (fast9 0x697845003210 1 2 3 7 6 11 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_7 (b7_6 G) b6_11 (b11_9 G b9_11) (b9_8 G) b8_10 (b10_1 G b1_10))
                                    · exact Or.inr (fast9 0x97820564310 1 7 2 3 5 4 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_2 G b2_7) (b2_3 G) b3_5 (b5_4 G) b4_9 (b9_8 G) b8_10 (b10_1 G b1_10))
                                · exact Or.inr (fast9 0x94023658710 1 7 6 9 4 5 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) b6_9 (b9_4 G b4_9) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_10 (b10_1 G b1_10))
                            · exact Or.inr (fast9 0x68739005421 0 1 7 2 3 10 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_2 G b2_7) (b2_3 G) b3_10 (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_0 G b0_6))
                        · exact Or.inr (fast9 0x968730005421 0 1 7 2 3 10 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_2 G b2_7) (b2_3 G) b3_10 (b10_8 G b8_10) (b8_9 G) b9_11 (b11_0 G b0_11))
                  · exact Or.inr (fast9 0x37498562100 2 3 10 8 5 4 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_10 (b10_8 G b8_10) (b8_5 G b5_8) (b5_4 G) b4_9 (b9_6 G b6_9) (b6_7 G) (b7_2 G b2_7))
          · rcases e45 G with r5_9|b5_9
            · rcases e14 G with r1_6|b1_6
              · exact Or.inl (fast9 0x6703548921 0 1 6 4 5 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) r5_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
              · rcases e8 G with r0_10|b0_10
                · rcases e19 G with r1_11|b1_11
                  · exact Or.inl (fast9 0x895400603271 0 2 3 8 9 5 1 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 (r8_9 G) (r9_5 G r5_9) (r5_1 G r1_5) r1_11 (r11_10 G) (r10_0 G r0_10))
                  · exact Or.inr (fast9 0x983452007610 1 6 9 8 7 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 b6_9 (b9_8 G) (b8_7 G b7_8) (b7_2 G b2_7) (b2_3 G) b3_10 (b10_11 G) (b11_1 G b1_11))
                · exact Or.inr (fast9 0x94563008721 0 1 6 9 8 7 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_9 (b9_8 G) (b8_7 G b7_8) (b7_2 G b2_7) (b2_3 G) b3_10 (b10_0 G b0_10))
            · exact Or.inr (fast9 0x437098652100 2 3 10 11 4 5 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_9 (b9_6 G b6_9) (b6_7 G) (b7_2 G b2_7))

theorem seed99 : Has 12 9 G.red ∨ Has 12 9 G.blue := by
  obtain ⟨u, h|h⟩ := Five.fivePairs G
  · exact viaD u G (chainD5 _ h.1 h.2.1 h.2.2.1 h.2.2.2)
  · exact (viaD u G.swap (chainD5 _ h.1 h.2.1 h.2.2.1 h.2.2.2)).symm

end WildCycles.Diagonal
