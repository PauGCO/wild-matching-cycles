import FivePairs
set_option autoImplicit false
set_option maxHeartbeats 80000000
set_option maxRecDepth 8192
namespace WildCycles.Offset
open WildCycles.Offset

/- R asks for red 9 or blue 10. B is the color-swapped problem. We handle
   a six-pair path in either orientation, then a red five-pair path in R,
   then a red five-pair path in B. This order makes the reductions acyclic. -/
private def DoneR (G : Game 12) := Has 12 9 G.red ∨ Has 12 10 G.blue

private theorem viaR (u : Ren) (G : Game 12) (h : DoneR (u.game G)) : DoneR G :=
  u.pull G h

private def DoneB (G : Game 12) := Has 12 10 G.red ∨ Has 12 9 G.blue

private theorem viaB (u : Ren) (G : Game 12) (h : DoneB (u.game G)) : DoneB G :=
  u.pull G h

variable (G : Game 12)

private theorem chainR6 (r0_2 : G.red 0 2) (r1_5 : G.red 1 5) (r4_6 : G.red 4 6) (r3_8 : G.red 3 8) (r7_10 : G.red 7 10) : DoneR G := by
  rcases e34 G with r3_10|b3_10
  · exact Or.inl (fast9 0x70065348921 0 1 5 4 6 7 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_7 G) r7_10 (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
  · rcases e49 G with r6_9|b6_9
    · exact Or.inl (fast9 0x6705348921 0 1 5 4 6 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 r6_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
    · rcases e52 G with r7_8|b7_8
      · exact Or.inl (fast9 0x765348921 0 1 5 4 6 7 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_7 G) r7_8 (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
      · rcases e27 G with r2_11|b2_11
        · exact Or.inl (fast9 0x870065340921 0 1 5 4 6 7 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_7 G) r7_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
        · rcases e56 G with r8_10|b8_10
          · rcases e10 G with r1_2|b1_2
            · exact Or.inl (fast9 0x50467983210 1 2 3 8 10 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_8 r8_10 (r10_7 G r7_10) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_1 G r1_5))
            · rcases e7 G with r0_9|b0_9
              · exact Or.inl (fast9 0x79865340021 0 1 5 4 6 7 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_7 G) r7_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
              · rcases e57 G with r8_11|b8_11
                · rcases e51 G with r6_11|b6_11
                  · exact Or.inl (fast9 0x600705348921 0 1 5 4 6 11 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 r6_11 (r11_8 G r8_11) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                  · exact Or.inr (fast10 0x65A987004321 0 1 2 3 10 11 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) b7_8 (b8_9 G) (b9_0 G b0_9))
                · exact Or.inr (fast10 0x65A789004321 0 1 2 3 10 11 8 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_10 (b10_11 G) (b11_8 G b8_11) (b8_7 G b7_8) (b7_6 G) b6_9 (b9_0 G b0_9))
          · rcases e15 G with r1_7|b1_7
            · rcases e39 G with r4_9|b4_9
              · exact Or.inl (fast9 0x6734058921 0 1 7 6 4 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) r4_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
              · rcases e29 G with r3_5|b3_5
                · rcases e41 G with r4_11|b4_11
                  · exact Or.inl (fast9 0x540030768921 0 1 7 10 11 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
                  · rcases e44 G with r5_8|b5_8
                    · exact Or.inl (fast9 0x734658921 0 1 7 6 4 5 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_8 (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                    · rcases e25 G with r2_9|b2_9
                      · rcases e31 G with r3_7|b3_7
                        · rcases e23 G with r2_7|b2_7
                          · rcases e11 G with r1_3|b1_3
                            · exact Or.inl (fast9 0x4367982510 1 3 8 9 2 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 r3_8 (r8_9 G) (r9_2 G r2_9) r2_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_1 G r1_5))
                            · rcases e3 G with r0_5|b0_5
                              · exact Or.inl (fast9 0x3467985201 0 2 9 8 3 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_9 (r9_8 G) (r8_3 G r3_8) r3_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                              · exact Or.inr (fast10 0x568700A93421 0 1 3 2 11 10 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_0 G b0_5))
                          · exact Or.inr (fast10 0x4387A9652100 2 3 10 11 4 5 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_2 G b2_7))
                        · exact Or.inr (fast10 0xA95834762100 2 3 7 6 9 4 5 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 (b7_6 G) b6_9 (b9_4 G b4_9) (b4_5 G) b5_8 b8_10 (b10_11 G) (b11_2 G b2_11))
                      · exact Or.inr (fast10 0x43A789652100 2 3 10 11 4 5 8 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_8 (b8_7 G b7_8) (b7_6 G) b6_9 (b9_2 G b2_9))
                · exact Or.inr (fast10 0xA95876342100 2 3 5 4 9 6 7 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 (b5_4 G) b4_9 (b9_6 G b6_9) (b6_7 G) b7_8 b8_10 (b10_11 G) (b11_2 G b2_11))
            · rcases e9 G with r0_11|b0_11
              · rcases e1 G with r0_3|b0_3
                · rcases e29 G with r3_5|b3_5
                  · exact Or.inl (fast9 0x980076453201 0 2 3 5 4 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_5 (r5_4 G) r4_6 (r6_7 G) r7_10 (r10_11 G) (r11_0 G r0_11))
                  · rcases e39 G with r4_9|b4_9
                    · exact Or.inl (fast9 0x984376052001 0 3 8 9 4 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 r3_8 (r8_9 G) (r9_4 G r4_9) r4_6 (r6_7 G) r7_10 (r10_11 G) (r11_0 G r0_11))
                    · exact Or.inr (fast10 0xA95876342100 2 3 5 4 9 6 7 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 (b5_4 G) b4_9 (b9_6 G b6_9) (b6_7 G) b7_8 b8_10 (b10_11 G) (b11_2 G b2_11))
                · exact Or.inr (fast10 0x87563400A921 0 1 7 6 9 8 10 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_9 (b9_8 G) b8_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) (b3_0 G b0_3))
              · exact Or.inr (fast10 0xA75634008921 0 1 7 6 9 8 10 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_9 (b9_8 G) b8_10 (b10_3 G b3_10) (b3_2 G) b2_11 (b11_0 G b0_11))

private theorem chainB6 (r0_2 : G.red 0 2) (r1_5 : G.red 1 5) (r4_6 : G.red 4 6) (r3_8 : G.red 3 8) (r7_10 : G.red 7 10) : DoneB G := by
  rcases e56 G with r8_10|b8_10
  · exact Or.inl (fast10 0x70865349A21 0 1 5 4 6 7 10 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_7 G) r7_10 (r10_8 G r8_10) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
  · rcases e35 G with r3_11|b3_11
    · exact Or.inl (fast10 0x870065349A21 0 1 5 4 6 7 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_7 G) r7_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
    · rcases e53 G with r7_9|b7_9
      · exact Or.inl (fast10 0x7865349A21 0 1 5 4 6 7 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_7 G) r7_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
      · rcases e9 G with r0_11|b0_11
        · rcases e11 G with r1_3|b1_3
          · exact Or.inl (fast10 0xA90087563241 0 2 3 1 5 4 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) (r3_1 G r1_3) r1_5 (r5_4 G) r4_6 (r6_7 G) r7_10 (r10_11 G) (r11_0 G r0_11))
          · rcases e39 G with r4_9|b4_9
            · exact Or.inl (fast10 0xA95487063201 0 2 3 8 9 4 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 (r8_9 G) (r9_4 G r4_9) r4_6 (r6_7 G) r7_10 (r10_11 G) (r11_0 G r0_11))
            · rcases e44 G with r5_8|b5_8
              · exact Or.inl (fast10 0xA90487563201 0 2 3 8 5 4 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 (r8_5 G r5_8) (r5_4 G) r4_6 (r6_7 G) r7_10 (r10_11 G) (r11_0 G r0_11))
              · rcases e7 G with r0_9|b0_9
                · rcases e23 G with r2_7|b2_7
                  · exact Or.inl (fast10 0xA965348721 0 1 5 4 6 7 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_8 (r8_9 G) (r9_0 G r0_9))
                  · exact Or.inr (fast9 0x348590672100 2 3 11 10 8 5 4 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_5 G b5_8) (b5_4 G) b4_9 (b9_7 G b7_9) (b7_2 G b2_7))
                · exact Or.inr (fast9 0x459600783021 0 1 3 11 10 8 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_11 (b11_10 G) (b10_8 G b8_10) (b8_5 G b5_8) (b5_4 G) b4_9 (b9_0 G b0_9))
        · rcases e45 G with r5_9|b5_9
          · rcases e15 G with r1_7|b1_7
            · exact Or.inl (fast10 0x7834659A21 0 1 7 6 4 5 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
            · rcases e26 G with r2_10|b2_10
              · rcases e27 G with r2_11|b2_11
                · exact Or.inl (fast10 0xA94387562100 2 3 8 9 5 4 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_6 (r6_7 G) r7_10 (r10_11 G) (r11_2 G r2_11))
                · rcases e8 G with r0_10|b0_10
                  · exact Or.inl (fast10 0xA5498673201 0 2 3 8 9 5 4 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_6 (r6_7 G) r7_10 (r10_0 G r0_10))
                  · rcases e55 G with r7_11|b7_11
                    · exact Or.inl (fast10 0x9A4387562100 2 3 8 9 5 4 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_10 G) (r10_2 G r2_10))
                    · rcases e1 G with r0_3|b0_3
                      · rcases e48 G with r6_8|b6_8
                        · exact Or.inl (fast10 0x8457630A921 0 1 5 9 8 6 7 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) r7_10 (r10_2 G r2_10) (r2_3 G) (r3_0 G r0_3))
                        · rcases e58 G with r9_10|b9_10
                          · exact Or.inl (fast10 0x7896534A021 0 1 5 4 6 7 10 9 8 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_7 G) r7_10 (r10_9 G r9_10) (r9_8 G) (r8_3 G r3_8) (r3_0 G r0_3))
                          · rcases e57 G with r8_11|b8_11
                            · exact Or.inl (fast10 0x87096534A021 0 1 5 4 6 7 10 11 8 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_7 G) r7_10 (r10_11 G) (r11_8 G r8_11) (r8_3 G r3_8) (r3_0 G r0_3))
                            · rcases e23 G with r2_7|b2_7
                              · rcases e10 G with r1_2|b1_2
                                · exact Or.inl (fast10 0x894576A321 0 1 2 7 6 4 5 9 8 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_9 (r9_8 G) (r8_3 G r3_8) (r3_0 G r0_3))
                                · exact Or.inr (fast9 0x590867004321 0 1 2 3 11 7 6 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_11 (b11_7 G b7_11) (b7_6 G) b6_8 b8_10 (b10_0 G b0_10))
                              · exact Or.inr (fast9 0x698730005421 0 1 7 2 3 11 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_2 G b2_7) (b2_3 G) b3_11 (b11_8 G b8_11) (b8_9 G) b9_10 (b10_0 G b0_10))
                      · exact Or.inr (fast9 0x764530009821 0 1 7 9 8 10 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_9 (b9_8 G) b8_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) (b3_0 G b0_3))
              · exact Or.inr (fast9 0x964530008721 0 1 7 9 8 10 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_9 (b9_8 G) b8_10 (b10_2 G b2_10) (b2_3 G) b3_11 (b11_0 G b0_11))
          · rcases e12 G with r1_4|b1_4
            · rcases e58 G with r9_10|b9_10
              · exact Or.inl (fast10 0x67854039A21 0 1 4 6 7 10 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) r7_10 (r10_9 G r9_10) (r9_8 G) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
              · rcases e48 G with r6_8|b6_8
                · rcases e40 G with r4_10|b4_10
                  · exact Or.inl (fast10 0x50867349A21 0 1 5 4 10 7 6 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_7 G r7_10) (r7_6 G) r6_8 (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                  · rcases e47 G with r5_11|b5_11
                    · exact Or.inl (fast10 0x450867309A21 0 1 5 11 10 7 6 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) r6_8 (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                    · rcases e46 G with r5_10|b5_10
                      · exact Or.inl (fast10 0x50867439A21 0 1 4 5 10 7 6 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_10 (r10_7 G r7_10) (r7_6 G) r6_8 (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                      · rcases e41 G with r4_11|b4_11
                        · exact Or.inl (fast10 0x450867039A21 0 1 4 11 10 7 6 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) r6_8 (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                        · rcases e23 G with r2_7|b2_7
                          · rcases e7 G with r0_9|b0_9
                            · exact Or.inl (fast10 0xA965348721 0 1 5 4 6 7 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_8 (r8_9 G) (r9_0 G r0_9))
                            · rcases e21 G with r2_5|b2_5
                              · rcases e8 G with r0_10|b0_10
                                · exact Or.inl (fast10 0xA0798436521 0 1 4 5 2 3 8 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_8 (r8_6 G r6_8) (r6_7 G) r7_10 (r10_0 G r0_10))
                                · rcases e19 G with r1_11|b1_11
                                  · exact Or.inl (fast10 0xA90687325410 1 4 5 2 3 8 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_8 (r8_6 G r6_8) (r6_7 G) r7_10 (r10_11 G) (r11_1 G r1_11))
                                  · rcases e5 G with r0_7|b0_7
                                    · rcases e33 G with r3_9|b3_9
                                      · exact Or.inl (fast10 0x78A9436521 0 1 4 5 2 3 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_0 G r0_7))
                                      · rcases e17 G with r1_9|b1_9
                                        · exact Or.inl (fast10 0x34A9785621 0 1 9 8 3 2 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) r2_5 (r5_4 G) r4_6 (r6_7 G) (r7_0 G r0_7))
                                        · rcases e27 G with r2_11|b2_11
                                          · rcases e1 G with r0_3|b0_3
                                            · exact Or.inl (fast10 0x87006534A921 0 1 5 4 6 7 10 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_7 G) r7_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) (r3_0 G r0_3))
                                            · exact Or.inr (fast9 0x853400769021 0 1 9 8 10 4 5 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_4 G b4_10) (b4_5 G) b5_11 (b11_3 G b3_11) (b3_0 G b0_3))
                                          · exact Or.inr (fast9 0x693000874521 0 1 9 3 2 11 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_3 G b3_9) (b3_2 G) b2_11 (b11_4 G b4_11) (b4_5 G) b5_10 (b10_0 G b0_10))
                                    · exact Or.inr (fast9 0x368790540021 0 1 11 4 5 10 8 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_4 G b4_11) (b4_5 G) b5_10 (b10_8 G b8_10) (b8_9 G) (b9_7 G b7_9) (b7_0 G b0_7))
                              · exact Or.inr (fast9 0x942300658701 0 9 8 10 4 5 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_9 (b9_8 G) b8_10 (b10_4 G b4_10) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_11 (b11_0 G b0_11))
                          · exact Or.inr (fast9 0x368790542100 2 3 11 4 5 10 8 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_4 G b4_11) (b4_5 G) b5_10 (b10_8 G b8_10) (b8_9 G) (b9_7 G b7_9) (b7_2 G b2_7))
                · rcases e21 G with r2_5|b2_5
                  · rcases e28 G with r3_4|b3_4
                    · rcases e47 G with r5_11|b5_11
                      · exact Or.inl (fast10 0x450067389A21 0 1 5 11 10 7 6 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_4 G r4_6) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
                      · rcases e2 G with r0_4|b0_4
                        · rcases e17 G with r1_9|b1_9
                          · rcases e26 G with r2_10|b2_10
                            · exact Or.inl (fast10 0x734890A5621 0 1 9 8 3 2 10 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) r2_10 (r10_7 G r7_10) (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
                            · rcases e5 G with r0_7|b0_7
                              · exact Or.inl (fast10 0x34A9785621 0 1 9 8 3 2 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) r2_5 (r5_4 G) r4_6 (r6_7 G) (r7_0 G r0_7))
                              · exact Or.inr (fast9 0x965423008701 0 7 6 8 9 10 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 (b7_6 G) b6_8 (b8_9 G) b9_10 (b10_2 G b2_10) (b2_3 G) b3_11 (b11_0 G b0_11))
                          · rcases e43 G with r5_7|b5_7
                            · rcases e39 G with r4_9|b4_9
                              · exact Or.inl (fast10 0x7845369A21 0 1 5 7 6 4 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_7 (r7_6 G) (r6_4 G r4_6) r4_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                              · rcases e16 G with r1_8|b1_8
                                · rcases e8 G with r0_10|b0_10
                                  · exact Or.inl (fast10 0xA0398674521 0 1 8 3 2 5 4 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_3 G r3_8) (r3_2 G) r2_5 (r5_4 G) r4_6 (r6_7 G) r7_10 (r10_0 G r0_10))
                                  · rcases e27 G with r2_11|b2_11
                                    · exact Or.inl (fast10 0x6703809A4521 0 1 8 3 2 11 10 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_3 G r3_8) (r3_2 G) r2_11 (r11_10 G) (r10_7 G r7_10) (r7_5 G r5_7) (r5_4 G) (r4_0 G r0_4))
                                    · rcases e34 G with r3_10|b3_10
                                      · rcases e44 G with r5_8|b5_8
                                        · exact Or.inl (fast10 0x80376459A21 0 1 8 5 4 6 7 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_5 G r5_8) (r5_4 G) r4_6 (r6_7 G) r7_10 (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
                                        · exact Or.inr (fast9 0x893645700021 0 1 9 7 6 8 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_7 G b7_9) (b7_6 G) b6_8 (b8_5 G b5_8) b5_11 (b11_10 G) (b10_0 G b0_10))
                                      · exact Or.inr (fast9 0x693000548721 0 1 9 4 5 11 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_4 G b4_9) (b4_5 G) b5_11 (b11_2 G b2_11) (b2_3 G) b3_10 (b10_0 G b0_10))
                                · exact Or.inr (fast9 0x906354870021 0 1 8 6 7 9 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_6 G b6_8) (b6_7 G) b7_9 (b9_4 G b4_9) (b4_5 G) b5_11 (b11_0 G b0_11))
                            · exact Or.inr (fast9 0x983756400021 0 1 9 5 7 6 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_5 G b5_9) b5_7 (b7_6 G) b6_8 b8_10 (b10_11 G) (b11_0 G b0_11))
                        · exact Or.inr (fast9 0x984756320001 0 4 5 9 7 6 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) b5_9 (b9_7 G b7_9) (b7_6 G) b6_8 b8_10 (b10_11 G) (b11_0 G b0_11))
                    · exact Or.inr (fast9 0x984756321000 3 4 5 9 7 6 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl b3_4 (b4_5 G) b5_9 (b9_7 G b7_9) (b7_6 G) b6_8 b8_10 (b10_11 G) (b11_3 G b3_11))
                  · exact Or.inr (fast9 0x348576902100 2 3 11 10 8 6 7 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_6 G b6_8) (b6_7 G) b7_9 (b9_5 G b5_9) (b5_2 G b2_5))
            · rcases e34 G with r3_10|b3_10
              · rcases e55 G with r7_11|b7_11
                · exact Or.inl (fast10 0x780065349A21 0 1 5 4 6 7 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
                · rcases e6 G with r0_8|b0_8
                  · rcases e24 G with r2_8|b2_8
                    · exact Or.inl (fast10 0x70A65348921 0 1 5 4 6 7 10 3 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_7 G) r7_10 (r10_3 G r3_10) (r3_2 G) r2_8 (r8_0 G r0_8))
                    · exact Or.inr (fast9 0x905600438721 0 1 4 5 9 8 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_11 (b11_0 G b0_11))
                  · exact Or.inr (fast9 0x785960430021 0 1 4 5 9 7 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_7 G b7_9) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))
              · exact Or.inr (fast9 0x975600438021 0 1 4 5 9 8 10 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_3 G b3_10) b3_11 (b11_0 G b0_11))

private theorem chainR5 (r0_2 : G.red 0 2) (r1_5 : G.red 1 5) (r4_6 : G.red 4 6) (r3_8 : G.red 3 8) : DoneR G := by
  rcases e49 G with r6_9|b6_9
  · exact Or.inl (fast9 0x6705348921 0 1 5 4 6 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 r6_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
  · rcases e54 G with r7_10|b7_10
    · exact viaR (ren 0xBA9876543210 0xBA9876543210 (by decide)) G (chainR6 _ r0_2 r1_5 r4_6 r3_8 r7_10)
    · rcases e55 G with r7_11|b7_11
      · exact viaR (ren 0xAB9876543210 0xAB9876543210 (by decide)) G (chainR6 _ r0_2 r1_5 r4_6 r3_8 r7_11)
      · rcases e58 G with r9_10|b9_10
        · exact viaR (ren 0xBA7698234501 0xBA7698234501 (by decide)) G (chainR6 _ r1_5 r0_2 r3_8 r4_6 r9_10)
        · rcases e52 G with r7_8|b7_8
          · exact Or.inl (fast9 0x765348921 0 1 5 4 6 7 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_7 G) r7_8 (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
          · rcases e59 G with r9_11|b9_11
            · exact viaR (ren 0xAB7698234501 0xAB7698234501 (by decide)) G (chainR6 _ r1_5 r0_2 r3_8 r4_6 r9_11)
            · rcases e26 G with r2_10|b2_10
              · rcases e9 G with r0_11|b0_11
                · exact viaR (ren 0x987632BA4501 0x54BA98237601 (by decide)) G (chainR6 _ r1_5 r0_11 (r10_2 G r2_10) r4_6 r3_8)
                · rcases e30 G with r3_6|b3_6
                  · rcases e35 G with r3_11|b3_11
                    · exact Or.inl (fast9 0x780005346921 0 1 5 4 6 3 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_3 G r3_6) r3_11 (r11_10 G) (r10_2 G r2_10) (r2_0 G r0_2))
                    · rcases e25 G with r2_9|b2_9
                      · exact Or.inl (fast9 0x8705346921 0 1 5 4 6 3 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_3 G r3_6) r3_8 (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
                      · rcases e38 G with r4_8|b4_8
                        · rcases e23 G with r2_7|b2_7
                          · exact Or.inl (fast9 0x587346921 0 1 5 4 8 3 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_8 (r8_3 G r3_8) r3_6 (r6_7 G) (r7_2 G r2_7) (r2_0 G r0_2))
                          · rcases e45 G with r5_9|b5_9
                            · exact Or.inl (fast9 0x4507368921 0 1 5 9 8 4 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_8 G) (r8_4 G r4_8) r4_6 (r6_3 G r3_6) (r3_2 G) (r2_0 G r0_2))
                            · rcases e48 G with r6_8|b6_8
                              · rcases e8 G with r0_10|b0_10
                                · exact Or.inl (fast9 0x90605347821 0 1 5 4 6 8 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 r6_8 (r8_3 G r3_8) (r3_2 G) r2_10 (r10_0 G r0_10))
                                · rcases e37 G with r4_7|b4_7
                                  · exact Or.inl (fast9 0x756348921 0 1 5 4 7 6 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_7 (r7_6 G) r6_8 (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                                  · rcases e19 G with r1_11|b1_11
                                    · exact Or.inl (fast9 0x980504236710 1 5 4 6 8 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_6 r6_8 (r8_3 G r3_8) (r3_2 G) r2_10 (r10_11 G) (r11_1 G r1_11))
                                    · rcases e15 G with r1_7|b1_7
                                      · rcases e2 G with r0_4|b0_4
                                        · exact Or.inl (fast9 0x465893271 0 2 3 8 6 7 1 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 (r8_6 G r6_8) (r6_7 G) (r7_1 G r1_7) r1_5 (r5_4 G) (r4_0 G r0_4))
                                        · exact Or.inr (fast10 0x3080679A4521 0 1 11 3 2 7 6 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_3 G b3_11) (b3_2 G) b2_7 (b7_6 G) b6_9 (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))
                                      · exact Or.inr (fast10 0x9A6030548721 0 1 7 4 5 9 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_4 G b4_7) (b4_5 G) b5_9 (b9_2 G b2_9) (b2_3 G) b3_11 (b11_10 G) (b10_0 G b0_10))
                              · rcases e8 G with r0_10|b0_10
                                · rcases e15 G with r1_7|b1_7
                                  · exact Or.inl (fast9 0x90634057821 0 1 7 6 4 8 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) r4_8 (r8_3 G r3_8) (r3_2 G) r2_10 (r10_0 G r0_10))
                                  · rcases e33 G with r3_9|b3_9
                                    · exact Or.inl (fast9 0x96500347821 0 1 5 4 8 9 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_10 (r10_0 G r0_10))
                                    · rcases e50 G with r6_10|b6_10
                                      · rcases e4 G with r0_6|b0_6
                                        · exact Or.inl (fast9 0x80509346721 0 1 5 4 8 3 2 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_8 (r8_3 G r3_8) (r3_2 G) r2_10 (r10_6 G r6_10) (r6_0 G r0_6))
                                        · exact Or.inr (fast10 0x67893A005421 0 1 7 2 3 11 10 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_2 G b2_7) (b2_3 G) b3_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_6 G b6_8) (b6_0 G b0_6))
                                      · exact Or.inr (fast10 0xA96738005421 0 1 7 2 3 9 8 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_2 G b2_7) (b2_3 G) b3_9 (b9_8 G) (b8_6 G b6_8) b6_10 (b10_11 G) (b11_0 G b0_11))
                                · exact (viaB (ren 0x45109876AB23 0x237654AB0198 (by decide)) G.swap (chainB6 _ b3_11 b2_7 b6_8 (b10_0 G b0_10) (b9_5 G b5_9))).symm
                        · rcases e46 G with r5_10|b5_10
                          · rcases e15 G with r1_7|b1_7
                            · exact viaR (ren 0xBA9854763210 0xBA9854763210 (by decide)) G (chainR6 _ r0_2 r1_7 (r6_4 G r4_6) r3_8 r5_10)
                            · rcases e8 G with r0_10|b0_10
                              · rcases e48 G with r6_8|b6_8
                                · exact Or.inl (fast9 0x90605347821 0 1 5 4 6 8 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 r6_8 (r8_3 G r3_8) (r3_2 G) r2_10 (r10_0 G r0_10))
                                · rcases e23 G with r2_7|b2_7
                                  · exact viaR (ren 0xBA9801453267 0xBA9801453267 (by decide)) G (chainR6 _ (r7_2 G r2_7) (r6_4 G r4_6) (r5_1 G r1_5) r3_8 r0_10)
                                  · rcases e45 G with r5_9|b5_9
                                    · rcases e4 G with r0_6|b0_6
                                      · exact Or.inl (fast9 0x95602437801 0 6 4 5 9 8 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_4 G r4_6) (r4_5 G) r5_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) r2_10 (r10_0 G r0_10))
                                      · exact Or.inr (fast10 0x67893A005421 0 1 7 2 3 11 10 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_2 G b2_7) (b2_3 G) b3_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_6 G b6_8) (b6_0 G b0_6))
                                    · exact Or.inr (fast10 0xA98534760021 0 1 7 6 8 4 5 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_8 (b8_4 G b4_8) (b4_5 G) b5_9 b9_10 (b10_11 G) (b11_0 G b0_11))
                              · exact (viaB (ren 0x54238976BA10 0x326754BA8910 (by decide)) G.swap (chainB6 _ b0_10 b1_7 b6_9 (b11_3 G b3_11) (b8_4 G b4_8))).symm
                          · exact Or.inr (fast10 0x34A789562100 2 3 11 10 5 4 8 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_8 (b8_7 G b7_8) (b7_6 G) b6_9 (b9_2 G b2_9))
                  · rcases e12 G with r1_4|b1_4
                    · rcases e10 G with r1_2|b1_2
                      · rcases e17 G with r1_9|b1_9
                        · rcases e3 G with r0_5|b0_5
                          · exact viaR (ren 0xBA7623984510 0xBA5498236710 (by decide)) G (chainR6 _ r0_5 r1_9 (r8_3 G r3_8) r4_6 r2_10)
                          · rcases e41 G with r4_11|b4_11
                            · exact Or.inl (fast9 0x459800237610 1 5 4 11 10 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_11 (r11_10 G) (r10_2 G r2_10) (r2_3 G) r3_8 (r8_9 G) (r9_1 G r1_9))
                            · exact (viaB (ren 0x2310679854AB 0x1546732AB98 (by decide)) G.swap (chainB6 _ (b11_4 G b4_11) (b10_9 G b9_10) (b8_7 G b7_8) (b5_0 G b0_5) (b6_3 G b3_6))).symm
                        · rcases e46 G with r5_10|b5_10
                          · rcases e44 G with r5_8|b5_8
                            · rcases e40 G with r4_10|b4_10
                              · rcases e41 G with r4_11|b4_11
                                · exact Or.inl (fast9 0x450700638921 0 1 4 11 10 5 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_11 (r11_10 G) (r10_5 G r5_10) r5_8 (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                                · rcases e8 G with r0_10|b0_10
                                  · rcases e29 G with r3_5|b3_5
                                    · rcases e25 G with r2_9|b2_9
                                      · exact Or.inl (fast9 0x94500786321 0 1 2 9 8 3 5 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_9 (r9_8 G) (r8_3 G r3_8) r3_5 (r5_4 G) r4_10 (r10_0 G r0_10))
                                      · rcases e14 G with r1_6|b1_6
                                        · exact Or.inl (fast9 0x90603547821 0 1 6 4 5 8 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) r5_8 (r8_3 G r3_8) (r3_2 G) r2_10 (r10_0 G r0_10))
                                        · exact Or.inr (fast10 0xA96783004521 0 1 6 3 2 9 8 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_3 G b3_6) (b3_2 G) b2_9 (b9_8 G) (b8_7 G b7_8) b7_10 (b10_11 G) (b11_0 G b0_11))
                                    · exact Or.inr (fast10 0xA03456897021 0 1 9 8 7 6 3 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_3 G b3_6) b3_5 (b5_4 G) b4_11 (b11_0 G b0_11))
                                  · exact (viaB (ren 0x5423BA106798 0x761023BA8954 (by decide)) G.swap (chainB6 _ (b8_7 G b7_8) (b9_1 G b1_9) b0_10 (b6_3 G b3_6) (b11_4 G b4_11))).symm
                              · exact (viaB (ren 0x5423AB106798 0x671023BA8954 (by decide)) G.swap (chainB6 _ (b8_7 G b7_8) (b9_1 G b1_9) b0_11 (b6_3 G b3_6) (b10_4 G b4_10))).symm
                            · exact (viaB (ren 0x4523890167BA 0x106723AB8945 (by decide)) G.swap (chainB6 _ (b10_7 G b7_10) (b11_0 G b0_11) b1_9 (b6_3 G b3_6) (b8_5 G b5_8))).symm
                          · exact (viaB (ren 0x4523AB106798 0x671023AB8954 (by decide)) G.swap (chainB6 _ (b8_7 G b7_8) (b9_1 G b1_9) b0_11 (b6_3 G b3_6) (b10_5 G b5_10))).symm
                      · exact Or.inr (fast10 0xA98765004321 0 1 2 3 6 7 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_6 (b6_7 G) b7_8 (b8_9 G) b9_10 (b10_11 G) (b11_0 G b0_11))
                    · exact (viaB (ren 0x542310AB6798 0x451023BA8976 (by decide)) G.swap (chainB6 _ (b8_7 G b7_8) b9_10 (b11_0 G b0_11) (b6_3 G b3_6) b1_4)).symm
              · rcases e42 G with r5_6|b5_6
                · rcases e39 G with r4_9|b4_9
                  · exact Or.inl (fast9 0x6704358921 0 1 5 6 4 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_6 (r6_4 G r4_6) r4_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                  · rcases e38 G with r4_8|b4_8
                    · rcases e43 G with r5_7|b5_7
                      · exact Or.inl (fast9 0x745368921 0 1 5 7 6 4 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_7 (r7_6 G) (r6_4 G r4_6) r4_8 (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                      · rcases e15 G with r1_7|b1_7
                        · exact Or.inl (fast9 0x734568921 0 1 7 6 5 4 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_5 G r5_6) (r5_4 G) r4_8 (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                        · rcases e33 G with r3_9|b3_9
                          · exact Or.inl (fast9 0x7604358921 0 1 5 6 4 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_6 (r6_4 G r4_6) r4_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
                          · rcases e9 G with r0_11|b0_11
                            · rcases e18 G with r1_10|b1_10
                              · exact Or.inl (fast9 0x980400653271 0 2 3 8 4 5 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 (r8_4 G r4_8) (r4_5 G) (r5_1 G r1_5) r1_10 (r10_11 G) (r11_0 G r0_11))
                              · rcases e37 G with r4_7|b4_7
                                · exact Or.inl (fast9 0x754368921 0 1 5 6 7 4 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_6 (r6_7 G) (r7_4 G r4_7) r4_8 (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                                · rcases e4 G with r0_6|b0_6
                                  · rcases e27 G with r2_11|b2_11
                                    · rcases e48 G with r6_8|b6_8
                                      · exact Or.inl (fast9 0x900605347821 0 1 5 4 6 8 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 r6_8 (r8_3 G r3_8) (r3_2 G) r2_11 (r11_0 G r0_11))
                                      · rcases e19 G with r1_11|b1_11
                                        · exact Or.inl (fast9 0x300609875421 0 1 11 2 3 8 4 5 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_2 G r2_11) (r2_3 G) r3_8 (r8_4 G r4_8) (r4_5 G) r5_6 (r6_0 G r0_6))
                                        · exact (viaB (ren 0x54017698BA32 0x325476BA1089 (by decide)) G.swap (chainB6 _ b2_10 b3_9 (b8_6 G b6_8) (b11_1 G b1_11) (b7_4 G b4_7))).symm
                                    · rcases e5 G with r0_7|b0_7
                                      · rcases e14 G with r1_6|b1_6
                                        · exact Or.inl (fast9 0x498653271 0 2 3 8 4 5 1 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 (r8_4 G r4_8) (r4_5 G) (r5_1 G r1_5) r1_6 (r6_7 G) (r7_0 G r0_7))
                                        · exact Or.inr (fast10 0x9A6032457810 1 6 7 5 4 9 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_9 (b9_3 G b3_9) (b3_2 G) b2_11 (b11_10 G) (b10_1 G b1_10))
                                      · exact Or.inr (fast10 0x4370A0986521 0 1 10 11 2 3 9 4 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_9 (b9_4 G b4_9) (b4_5 G) b5_7 (b7_0 G b0_7))
                                  · exact Or.inr (fast10 0x3609A875421 0 1 10 2 3 9 4 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_2 G b2_10) (b2_3 G) b3_9 (b9_4 G b4_9) (b4_5 G) b5_7 (b7_6 G) (b6_0 G b0_6))
                            · exact Or.inr (fast10 0xA96030457821 0 1 7 5 4 9 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_5 G b5_7) (b5_4 G) b4_9 (b9_3 G b3_9) (b3_2 G) b2_10 (b10_11 G) (b11_0 G b0_11))
                    · rcases e29 G with r3_5|b3_5
                      · rcases e11 G with r1_3|b1_3
                        · rcases e19 G with r1_11|b1_11
                          · rcases e46 G with r5_10|b5_10
                            · exact viaR (ren 0x9876321045BA 0x10BA98237654 (by decide)) G (chainR6 _ (r10_5 G r5_10) (r11_1 G r1_11) r0_2 r4_6 r3_8)
                            · rcases e35 G with r3_11|b3_11
                              · rcases e5 G with r0_7|b0_7
                                · exact Or.inl (fast9 0x400098673251 0 2 3 11 1 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_1 G r1_11) r1_5 (r5_4 G) r4_6 (r6_7 G) (r7_0 G r0_7))
                                · rcases e27 G with r2_11|b2_11
                                  · rcases e16 G with r1_8|b1_8
                                    · rcases e47 G with r5_11|b5_11
                                      · rcases e4 G with r0_6|b0_6
                                        · exact Or.inl (fast9 0x600309784521 0 1 8 3 2 11 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_3 G r3_8) (r3_2 G) r2_11 (r11_5 G r5_11) (r5_4 G) r4_6 (r6_0 G r0_6))
                                        · rcases e15 G with r1_7|b1_7
                                          · exact Or.inl (fast9 0x800034657921 0 1 7 6 4 5 3 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_3 G r3_5) r3_11 (r11_2 G r2_11) (r2_0 G r0_2))
                                          · exact Or.inr (fast10 0x45983A670021 0 1 7 11 10 5 4 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_8 (b8_9 G) (b9_6 G b6_9) (b6_0 G b0_6))
                                      · exact (viaB (ren 0x3210AB457689 0x67013245BA98 (by decide)) G.swap (chainB6 _ (b9_6 G b6_9) (b8_4 G b4_8) b5_11 (b7_0 G b0_7) (b10_2 G b2_10))).symm
                                    · exact Or.inr (fast10 0x7683A9540021 0 1 8 4 5 10 11 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_4 G b4_8) (b4_5 G) b5_10 (b10_11 G) (b11_9 G b9_11) (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
                                  · exact (viaB (ren 0x3210BA457689 0x76013245BA98 (by decide)) G.swap (chainB6 _ (b9_6 G b6_9) (b8_4 G b4_8) b5_10 (b7_0 G b0_7) (b11_2 G b2_11))).symm
                              · exact Or.inr (fast10 0x3A6745982100 2 3 11 7 6 9 8 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_7 G b7_11) (b7_6 G) b6_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_10 (b10_2 G b2_10))
                          · rcases e5 G with r0_7|b0_7
                            · rcases e7 G with r0_9|b0_9
                              · exact Or.inl (fast9 0x9823547061 0 7 6 4 5 1 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_1 G r1_5) r1_3 r3_8 (r8_9 G) (r9_0 G r0_9))
                              · rcases e46 G with r5_10|b5_10
                                · rcases e22 G with r2_6|b2_6
                                  · rcases e10 G with r1_2|b1_2
                                    · exact viaR (ren 0xBA9854763201 0xBA9854763201 (by decide)) G (chainR6 _ r1_2 r0_7 (r6_4 G r4_6) r3_8 r5_10)
                                    · rcases e9 G with r0_11|b0_11
                                      · exact Or.inl (fast9 0x980005763421 0 1 3 2 6 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_6 (r6_4 G r4_6) (r4_5 G) r5_10 (r10_11 G) (r11_0 G r0_11))
                                      · exact (viaB (ren 0x5432897610AB 0x16754BA9832 (by decide)) G.swap (chainB6 _ (b11_0 G b0_11) (b10_7 G b7_10) b6_9 b1_2 (b8_4 G b4_8))).symm
                                  · exact (viaB (ren 0x5432891067BA 0x106723BA9854 (by decide)) G.swap (chainB6 _ (b10_7 G b7_10) (b11_1 G b1_11) b0_9 (b6_2 G b2_6) (b8_4 G b4_8))).symm
                                · exact Or.inr (fast10 0x34A789560021 0 1 11 10 5 4 8 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_8 (b8_7 G b7_8) (b7_6 G) b6_9 (b9_0 G b0_9))
                            · exact (viaB (ren 0x54328976AB01 0x236754BA9801 (by decide)) G.swap (chainB6 _ b1_11 b0_7 b6_9 (b10_2 G b2_10) (b8_4 G b4_8))).symm
                        · exact (viaB (ren 0x5401897632BA 0x106754BA3289 (by decide)) G.swap (chainB6 _ (b10_2 G b2_10) (b11_7 G b7_11) b6_9 (b3_1 G b1_3) (b8_4 G b4_8))).symm
                      · exact Or.inr (fast10 0x9A8567342100 2 3 5 4 8 7 6 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 (b5_4 G) b4_8 (b8_7 G b7_8) (b7_6 G) b6_9 b9_11 (b11_10 G) (b10_2 G b2_10))
                · rcases e11 G with r1_3|b1_3
                  · rcases e7 G with r0_9|b0_9
                    · rcases e31 G with r3_7|b3_7
                      · exact Or.inl (fast9 0x9865347021 0 1 5 4 6 7 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_7 G) (r7_3 G r3_7) r3_8 (r8_9 G) (r9_0 G r0_9))
                      · rcases e41 G with r4_11|b4_11
                        · rcases e16 G with r1_8|b1_8
                          · rcases e8 G with r0_10|b0_10
                            · exact Or.inl (fast9 0x890400673251 0 2 3 8 1 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 (r8_1 G r1_8) r1_5 (r5_4 G) r4_11 (r11_10 G) (r10_0 G r0_10))
                            · rcases e57 G with r8_11|b8_11
                              · exact Or.inl (fast9 0x709800563241 0 2 3 1 5 4 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) (r3_1 G r1_3) r1_5 (r5_4 G) r4_11 (r11_8 G r8_11) (r8_9 G) (r9_0 G r0_9))
                              · rcases e19 G with r1_11|b1_11
                                · rcases e21 G with r2_5|b2_5
                                  · exact Or.inl (fast9 0x309800547621 0 1 11 4 5 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_4 G r4_11) (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_8 (r8_9 G) (r9_0 G r0_9))
                                  · exact (viaB (ren 0x45102367AB98 0x231045AB6798 (by decide)) G.swap (chainB6 _ b8_11 (b9_6 G b6_9) (b7_3 G b3_7) (b10_0 G b0_10) b2_5)).symm
                                · exact Or.inr (fast10 0x3A5476008921 0 1 11 8 9 6 7 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_8 G b8_11) (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_10 (b10_0 G b0_10))
                          · exact (viaB (ren 0x4501672389AB 0x12367AB4589 (by decide)) G.swap (chainB6 _ (b11_9 G b9_11) (b10_2 G b2_10) b3_7 (b8_1 G b1_8) (b6_5 G b5_6))).symm
                        · exact Or.inr (fast10 0x9A5436782100 2 3 7 8 9 6 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 b7_8 (b8_9 G) (b9_6 G b6_9) (b6_5 G b5_6) (b5_4 G) b4_11 (b11_10 G) (b10_2 G b2_10))
                    · rcases e19 G with r1_11|b1_11
                      · rcases e38 G with r4_8|b4_8
                        · rcases e41 G with r4_11|b4_11
                          · rcases e8 G with r0_10|b0_10
                            · exact Or.inl (fast9 0x890400653271 0 2 3 8 4 5 1 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 (r8_4 G r4_8) (r4_5 G) (r5_1 G r1_5) r1_11 (r11_10 G) (r10_0 G r0_10))
                            · rcases e20 G with r2_4|b2_4
                              · rcases e31 G with r3_7|b3_7
                                · rcases e24 G with r2_8|b2_8
                                  · exact Or.inl (fast9 0x865347921 0 1 5 4 6 7 3 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_7 G) (r7_3 G r3_7) r3_8 (r8_2 G r2_8) (r2_0 G r0_2))
                                  · rcases e17 G with r1_9|b1_9
                                    · exact Or.inl (fast9 0x3467085921 0 1 9 8 3 7 6 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_3 G r3_8) r3_7 (r7_6 G) (r6_4 G r4_6) (r4_2 G r2_4) (r2_0 G r0_2))
                                    · exact (viaB (ren 0x453267AB8901 0x452367AB9801 (by decide)) G.swap (chainB6 _ b1_9 b0_10 (b11_7 G b7_11) (b8_2 G b2_8) (b6_5 G b5_6))).symm
                                · rcases e57 G with r8_11|b8_11
                                  · rcases e40 G with r4_10|b4_10
                                    · exact Or.inl (fast9 0x650700348921 0 1 5 4 10 11 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_11 G) (r11_8 G r8_11) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                                    · rcases e15 G with r1_7|b1_7
                                      · exact Or.inl (fast9 0x600734058921 0 1 7 6 4 11 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) r4_11 (r11_8 G r8_11) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                                      · rcases e33 G with r3_9|b3_9
                                        · exact Or.inl (fast9 0x507600348921 0 1 5 4 11 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_8 G r8_11) (r8_9 G) (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
                                        · exact Or.inr (fast10 0x7A034569821 0 1 7 6 5 4 10 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_10 (b10_2 G b2_10) (b2_3 G) b3_9 (b9_0 G b0_9))
                                  · exact (viaB (ren 0x4510672398AB 0x13267AB4598 (by decide)) G.swap (chainB6 _ (b11_8 G b8_11) (b10_2 G b2_10) b3_7 (b9_0 G b0_9) (b6_5 G b5_6))).symm
                              · exact (viaB (ren 0x32104576AB89 0x23015467BA98 (by decide)) G.swap (chainB6 _ b9_11 (b8_7 G b7_8) (b6_5 G b5_6) (b10_0 G b0_10) (b4_2 G b2_4))).symm
                          · exact (viaB (ren 0x3210AB549867 0x67320154BA98 (by decide)) G.swap (chainB6 _ b7_8 (b6_5 G b5_6) b4_11 (b9_0 G b0_9) (b10_2 G b2_10))).symm
                        · exact (viaB (ren 0x3210AB679854 0x67324510BA98 (by decide)) G.swap (chainB6 _ b4_8 b5_6 b7_11 (b9_0 G b0_9) (b10_2 G b2_10))).symm
                      · exact (viaB (ren 0x45326798AB01 0x235467AB9801 (by decide)) G.swap (chainB6 _ b1_11 b0_9 (b8_7 G b7_8) (b10_2 G b2_10) (b6_5 G b5_6))).symm
                  · exact (viaB (ren 0x4501679832BA 0x105467AB3289 (by decide)) G.swap (chainB6 _ (b10_2 G b2_10) (b11_9 G b9_11) (b8_7 G b7_8) (b3_1 G b1_3) (b6_5 G b5_6))).symm

private theorem chainB5 (r0_2 : G.red 0 2) (r1_5 : G.red 1 5) (r4_6 : G.red 4 6) (r3_8 : G.red 3 8) : DoneB G := by
  rcases e54 G with r7_10|b7_10
  · exact viaB (ren 0xBA9876543210 0xBA9876543210 (by decide)) G (chainB6 _ r0_2 r1_5 r4_6 r3_8 r7_10)
  · rcases e59 G with r9_11|b9_11
    · exact viaB (ren 0xAB7698234501 0xAB7698234501 (by decide)) G (chainB6 _ r1_5 r0_2 r3_8 r4_6 r9_11)
    · rcases e53 G with r7_9|b7_9
      · exact Or.inl (fast10 0x7865349A21 0 1 5 4 6 7 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_7 G) r7_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
      · rcases e55 G with r7_11|b7_11
        · exact viaB (ren 0xAB9876543210 0xAB9876543210 (by decide)) G (chainB6 _ r0_2 r1_5 r4_6 r3_8 r7_11)
        · rcases e58 G with r9_10|b9_10
          · exact viaB (ren 0xBA7698234501 0xBA7698234501 (by decide)) G (chainB6 _ r1_5 r0_2 r3_8 r4_6 r9_10)
          · rcases e26 G with r2_10|b2_10
            · rcases e9 G with r0_11|b0_11
              · exact viaB (ren 0x987632BA4501 0x54BA98237601 (by decide)) G (chainB6 _ r1_5 r0_11 (r10_2 G r2_10) r4_6 r3_8)
              · rcases e7 G with r0_9|b0_9
                · exact viaB (ren 0xBA7623984501 0xBA5498236701 (by decide)) G (chainB6 _ r1_5 r0_9 (r8_3 G r3_8) r4_6 r2_10)
                · rcases e52 G with r7_8|b7_8
                  · rcases e19 G with r1_11|b1_11
                    · exact Or.inl (fast10 0xA90654237810 1 5 4 6 7 8 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_6 (r6_7 G) r7_8 (r8_3 G r3_8) (r3_2 G) r2_10 (r10_11 G) (r11_1 G r1_11))
                    · rcases e1 G with r0_3|b0_3
                      · exact viaB (ren 0xBA9823107654 0xBA9832106754 (by decide)) G (chainB6 _ r4_6 (r5_1 G r1_5) r0_3 r7_8 r2_10)
                      · rcases e57 G with r8_11|b8_11
                        · exact Or.inl (fast10 0x890765340A21 0 1 5 4 6 7 8 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_7 G) r7_8 r8_11 (r11_10 G) (r10_2 G r2_10) (r2_0 G r0_2))
                        · rcases e33 G with r3_9|b3_9
                          · exact Or.inl (fast10 0x8765349A21 0 1 5 4 6 7 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_7 G) r7_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
                          · rcases e8 G with r0_10|b0_10
                            · exact Or.inl (fast10 0xA0765348921 0 1 5 4 6 7 8 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_7 G) r7_8 (r8_3 G r3_8) (r3_2 G) r2_10 (r10_0 G r0_10))
                            · rcases e17 G with r1_9|b1_9
                              · rcases e41 G with r4_11|b4_11
                                · exact Or.inl (fast10 0x893456070A21 0 1 9 8 7 6 4 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_4 G r4_6) r4_11 (r11_10 G) (r10_2 G r2_10) (r2_0 G r0_2))
                                · rcases e29 G with r3_5|b3_5
                                  · exact Or.inl (fast10 0x3456879A21 0 1 9 8 7 6 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
                                  · rcases e51 G with r6_11|b6_11
                                    · exact Or.inl (fast10 0x56A904238710 1 5 4 6 11 10 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_6 r6_11 (r11_10 G) (r10_2 G r2_10) (r2_3 G) r3_8 (r8_9 G) (r9_1 G r1_9))
                                    · rcases e45 G with r5_9|b5_9
                                      · exact Or.inl (fast10 0x3876459A21 0 1 9 5 4 6 7 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_5 G r5_9) (r5_4 G) r4_6 (r6_7 G) r7_8 (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                                      · rcases e40 G with r4_10|b4_10
                                        · rcases e4 G with r0_6|b0_6
                                          · exact Or.inl (fast10 0x5089A347621 0 1 5 4 10 2 3 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_2 G r2_10) (r2_3 G) r3_8 (r8_7 G r7_8) (r7_6 G) (r6_0 G r0_6))
                                          · exact Or.inr (fast9 0x307089546021 0 1 11 4 5 3 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_4 G b4_11) (b4_5 G) (b5_3 G b3_5) b3_9 (b9_7 G b7_9) (b7_6 G) (b6_0 G b0_6))
                                        · exact Or.inr (fast9 0x396054780021 0 1 11 6 7 9 5 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_6 G b6_11) (b6_7 G) b7_9 (b9_5 G b5_9) (b5_4 G) b4_10 (b10_0 G b0_10))
                              · exact (viaR (ren 0x542367BA0189 0x540167BA8923 (by decide)) G.swap (chainR5 _ (b9_1 G b1_9) b8_11 (b10_7 G b7_10) b0_3)).symm
                  · rcases e12 G with r1_4|b1_4
                    · rcases e42 G with r5_6|b5_6
                      · rcases e11 G with r1_3|b1_3
                        · rcases e10 G with r1_2|b1_2
                          · rcases e41 G with r4_11|b4_11
                            · rcases e4 G with r0_6|b0_6
                              · exact viaB (ren 0x987632BA0145 0x54BA98017623 (by decide)) G (chainB6 _ (r5_1 G r1_5) r4_11 (r10_2 G r2_10) r0_6 r3_8)
                              · rcases e18 G with r1_10|b1_10
                                · exact viaB (ren 0x9876321054AB 0x1BA98327654 (by decide)) G (chainB6 _ (r11_4 G r4_11) (r10_1 G r1_10) r0_2 r5_6 r3_8)
                                · rcases e31 G with r3_7|b3_7
                                  · exact Or.inl (fast10 0x890045673A21 0 1 3 7 6 5 4 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_7 (r7_6 G) (r6_5 G r5_6) (r5_4 G) r4_11 (r11_10 G) (r10_2 G r2_10) (r2_0 G r0_2))
                                  · exact (viaR (ren 0x542389AB7610 0x456732BA8910 (by decide)) G.swap (chainR5 _ b0_6 b1_10 (b11_9 G b9_11) (b7_3 G b3_7))).symm
                            · rcases e50 G with r6_10|b6_10
                              · rcases e43 G with r5_7|b5_7
                                · exact viaB (ren 0xBA9867453210 0xBA9867453210 (by decide)) G (chainB6 _ r0_2 r1_4 r5_7 r3_8 r6_10)
                                · rcases e6 G with r0_8|b0_8
                                  · rcases e56 G with r8_10|b8_10
                                    · rcases e38 G with r4_8|b4_8
                                      · rcases e29 G with r3_5|b3_5
                                        · rcases e44 G with r5_8|b5_8
                                          · rcases e48 G with r6_8|b6_8
                                            · rcases e19 G with r1_11|b1_11
                                              · exact Or.inl (fast10 0x340A09786521 0 1 11 10 2 3 5 4 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_2 G r2_10) (r2_3 G) r3_5 (r5_4 G) r4_6 r6_8 (r8_0 G r0_8))
                                              · rcases e8 G with r0_10|b0_10
                                                · rcases e31 G with r3_7|b3_7
                                                  · exact Or.inl (fast10 0xA0956874321 0 1 2 3 7 6 4 5 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_8 r8_10 (r10_0 G r0_10))
                                                  · rcases e25 G with r2_9|b2_9
                                                    · exact Or.inl (fast10 0xA5609873421 0 1 3 2 9 8 4 5 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) r5_6 r6_10 (r10_0 G r0_10))
                                                    · exact Or.inr (fast9 0x309060547821 0 1 11 4 5 7 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_4 G b4_11) (b4_5 G) b5_7 (b7_3 G b3_7) (b3_2 G) b2_9 (b9_0 G b0_9))
                                                · exact Or.inr (fast9 0x398760540021 0 1 11 4 5 7 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_4 G b4_11) (b4_5 G) b5_7 b7_8 (b8_9 G) b9_10 (b10_0 G b0_10))
                                            · exact (viaR (ren 0x3210AB549876 0x67321054BA98 (by decide)) G.swap (chainR5 _ b6_8 (b7_5 G b5_7) b4_11 (b9_0 G b0_9))).symm
                                          · exact (viaR (ren 0x321067BA9845 0x54326701BA98 (by decide)) G.swap (chainR5 _ b5_8 b4_11 (b10_7 G b7_10) (b9_0 G b0_9))).symm
                                        · exact (viaR (ren 0x1023679854AB 0x154673289BA (by decide)) G.swap (chainR5 _ (b11_4 G b4_11) (b10_9 G b9_10) (b8_7 G b7_8) (b5_3 G b3_5))).symm
                                      · exact (viaR (ren 0x32106745BA89 0x32016745BA98 (by decide)) G.swap (chainR5 _ b9_10 (b8_4 G b4_8) b5_7 (b11_0 G b0_11))).symm
                                    · exact (viaR (ren 0x3210674598BA 0x10326745BA98 (by decide)) G.swap (chainR5 _ (b10_8 G b8_10) (b11_4 G b4_11) b5_7 (b9_0 G b0_9))).symm
                                  · exact (viaR (ren 0x3210674589BA 0x10236745BA98 (by decide)) G.swap (chainR5 _ (b10_9 G b9_10) (b11_4 G b4_11) b5_7 (b8_0 G b0_8))).symm
                              · exact (viaR (ren 0x321054AB9867 0x45320176BA98 (by decide)) G.swap (chainR5 _ b7_8 b6_10 (b11_4 G b4_11) (b9_0 G b0_9))).symm
                          · exact (viaR (ren 0x5432679810AB 0x15467BA9832 (by decide)) G.swap (chainR5 _ (b11_0 G b0_11) (b10_9 G b9_10) (b8_7 G b7_8) b1_2)).symm
                        · exact (viaR (ren 0x5423679810AB 0x15467BA8932 (by decide)) G.swap (chainR5 _ (b11_0 G b0_11) (b10_9 G b9_10) (b8_7 G b7_8) b1_3)).symm
                      · exact (viaR (ren 0x32104576BA89 0x32015467BA98 (by decide)) G.swap (chainR5 _ b9_10 (b8_7 G b7_8) (b6_5 G b5_6) (b11_0 G b0_11))).symm
                    · exact (viaR (ren 0x3254679810AB 0x1546798BA32 (by decide)) G.swap (chainR5 _ (b11_0 G b0_11) (b10_9 G b9_10) (b8_7 G b7_8) b1_4)).symm
            · rcases e51 G with r6_11|b6_11
              · rcases e37 G with r4_7|b4_7
                · exact viaB (ren 0xAB9867543210 0xAB9867543210 (by decide)) G (chainB6 _ r0_2 r1_5 r4_7 r3_8 r6_11)
                · rcases e56 G with r8_10|b8_10
                  · exact Or.inl (fast10 0x670805349A21 0 1 5 4 6 11 10 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 r6_11 (r11_10 G) (r10_8 G r8_10) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                  · rcases e44 G with r5_8|b5_8
                    · rcases e18 G with r1_10|b1_10
                      · exact Or.inl (fast10 0x430805769A21 0 1 10 11 6 4 5 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_6 G r6_11) (r6_4 G r4_6) (r4_5 G) r5_8 (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                      · rcases e48 G with r6_8|b6_8
                        · rcases e33 G with r3_9|b3_9
                          · rcases e57 G with r8_11|b8_11
                            · exact Or.inl (fast10 0x608705349A21 0 1 5 4 6 11 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 r6_11 (r11_8 G r8_11) (r8_9 G) (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
                            · rcases e46 G with r5_10|b5_10
                              · exact Or.inl (fast10 0x548706309A21 0 1 5 10 11 6 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_10 (r10_11 G) (r11_6 G r6_11) r6_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
                              · rcases e19 G with r1_11|b1_11
                                · exact Or.inl (fast10 0x308704659A21 0 1 11 6 4 5 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_6 G r6_11) (r6_4 G r4_6) (r4_5 G) r5_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
                                · rcases e8 G with r0_10|b0_10
                                  · exact Or.inl (fast10 0x9A4508673201 0 2 3 9 8 5 4 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) r4_6 r6_11 (r11_10 G) (r10_0 G r0_10))
                                  · exact Or.inr (fast9 0x395460870021 0 1 11 8 9 7 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_8 G b8_11) (b8_9 G) (b9_7 G b7_9) (b7_4 G b4_7) (b4_5 G) b5_10 (b10_0 G b0_10))
                          · rcases e20 G with r2_4|b2_4
                            · rcases e5 G with r0_7|b0_7
                              · exact viaB (ren 0xAB9867103254 0xAB9867103254 (by decide)) G (chainB6 _ (r4_2 G r2_4) (r5_1 G r1_5) r0_7 r3_8 r6_11)
                              · rcases e19 G with r1_11|b1_11
                                · rcases e45 G with r5_9|b5_9
                                  · exact Or.inl (fast10 0x307804659A21 0 1 11 6 4 5 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_6 G r6_11) (r6_4 G r4_6) (r4_5 G) r5_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                                  · exact Or.inr (fast9 0x36090785421 0 1 10 2 3 9 5 4 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_2 G b2_10) (b2_3 G) b3_9 (b9_5 G b5_9) (b5_4 G) b4_7 (b7_0 G b0_7))
                                · exact (viaR (ren 0x5423671098BA 0x103267BA8954 (by decide)) G.swap (chainR5 _ (b10_8 G b8_10) (b11_1 G b1_11) b0_7 (b9_3 G b3_9))).symm
                            · exact (viaR (ren 0x105467AB2389 0x4501679823BA (by decide)) G.swap (chainR5 _ (b9_3 G b3_9) b8_10 (b11_7 G b7_11) b2_4)).symm
                        · exact (viaR (ren 0x32015467AB89 0x23014576BA89 (by decide)) G.swap (chainR5 _ b9_11 (b8_6 G b6_8) (b7_4 G b4_7) (b10_1 G b1_10))).symm
                    · exact (viaR (ren 0x10326754AB89 0x2301675498BA (by decide)) G.swap (chainR5 _ b9_11 (b8_5 G b5_8) b4_7 (b10_2 G b2_10))).symm
              · rcases e44 G with r5_8|b5_8
                · rcases e29 G with r3_5|b3_5
                  · rcases e38 G with r4_8|b4_8
                    · rcases e28 G with r3_4|b3_4
                      · rcases e15 G with r1_7|b1_7
                        · rcases e33 G with r3_9|b3_9
                          · exact Or.inl (fast10 0x8734659A21 0 1 7 6 4 5 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
                          · rcases e37 G with r4_7|b4_7
                            · rcases e14 G with r1_6|b1_6
                              · rcases e43 G with r5_7|b5_7
                                · rcases e46 G with r5_10|b5_10
                                  · exact viaB (ren 0xBA9854673210 0xBA9845763210 (by decide)) G (chainB6 _ r0_2 r1_6 (r7_4 G r4_7) r3_8 r5_10)
                                  · rcases e41 G with r4_11|b4_11
                                    · exact viaB (ren 0xAB9845673210 0xAB9845673210 (by decide)) G (chainB6 _ r0_2 r1_6 (r7_5 G r5_7) r3_8 r4_11)
                                    · exact Or.inr (fast9 0x693045872100 2 3 9 7 6 11 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_9 (b9_7 G b7_9) (b7_6 G) b6_11 (b11_4 G b4_11) (b4_5 G) b5_10 (b10_2 G b2_10))
                                · exact (viaR (ren 0x1045892376AB 0x167328945BA (by decide)) G.swap (chainR5 _ (b11_6 G b6_11) (b10_2 G b2_10) b3_9 (b7_5 G b5_7))).symm
                              · exact (viaR (ren 0x5401892367AB 0x16723BA4589 (by decide)) G.swap (chainR5 _ (b11_7 G b7_11) (b10_2 G b2_10) b3_9 (b6_1 G b1_6))).symm
                            · exact (viaR (ren 0x1054892376AB 0x167329845BA (by decide)) G.swap (chainR5 _ (b11_6 G b6_11) (b10_2 G b2_10) b3_9 (b7_4 G b4_7))).symm
                        · rcases e7 G with r0_9|b0_9
                          · rcases e33 G with r3_9|b3_9
                            · rcases e24 G with r2_8|b2_8
                              · rcases e34 G with r3_10|b3_10
                                · exact viaB (ren 0xBA7632984501 0xBA5498237601 (by decide)) G (chainB6 _ r1_5 r0_9 (r8_2 G r2_8) r4_6 r3_10)
                                · rcases e22 G with r2_6|b2_6
                                  · rcases e10 G with r1_2|b1_2
                                    · rcases e52 G with r7_8|b7_8
                                      · exact Or.inl (fast10 0xA987564321 0 1 2 3 5 4 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 (r5_4 G) r4_6 (r6_7 G) r7_8 (r8_9 G) (r9_0 G r0_9))
                                      · rcases e17 G with r1_9|b1_9
                                        · rcases e4 G with r0_6|b0_6
                                          · rcases e9 G with r0_11|b0_11
                                            · exact viaB (ren 0xAB7601892354 0xAB4598102367 (by decide)) G (chainB6 _ (r4_3 G r3_4) r5_8 (r9_1 G r1_9) r2_6 r0_11)
                                            · rcases e27 G with r2_11|b2_11
                                              · exact viaB (ren 0xAB7623890145 0xAB4598016723 (by decide)) G (chainB6 _ (r5_1 G r1_5) r4_8 (r9_3 G r3_9) r0_6 r2_11)
                                              · exact Or.inr (fast9 0x965430007821 0 1 7 8 9 10 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_8 (b8_9 G) b9_10 (b10_3 G b3_10) (b3_2 G) b2_11 (b11_0 G b0_11))
                                          · exact (viaR (ren 0x541032BA6798 0x541023BA7698 (by decide)) G.swap (chainR5 _ (b8_7 G b7_8) b9_11 (b10_2 G b2_10) (b6_0 G b0_6))).symm
                                        · exact (viaR (ren 0x540132BA9867 0x543201BA7689 (by decide)) G.swap (chainR5 _ b7_8 b6_11 (b10_2 G b2_10) (b9_1 G b1_9))).symm
                                    · exact (viaR (ren 0x5401896723BA 0x106745BA2389 (by decide)) G.swap (chainR5 _ (b10_3 G b3_10) (b11_6 G b6_11) b7_9 (b2_1 G b1_2))).symm
                                  · exact (viaR (ren 0x540189AB7632 0x456732BA1089 (by decide)) G.swap (chainR5 _ b2_6 b3_10 (b11_9 G b9_11) (b7_1 G b1_7))).symm
                              · exact (viaR (ren 0x5401329876AB 0x15432BA7689 (by decide)) G.swap (chainR5 _ (b11_6 G b6_11) (b10_9 G b9_10) (b8_2 G b2_8) (b7_1 G b1_7))).symm
                            · exact (viaR (ren 0x5401892376AB 0x16732BA4589 (by decide)) G.swap (chainR5 _ (b11_6 G b6_11) (b10_2 G b2_10) b3_9 (b7_1 G b1_7))).symm
                          · exact (viaR (ren 0x54328910AB76 0x236710BA9854 (by decide)) G.swap (chainR5 _ b6_11 (b7_1 G b1_7) b0_9 (b10_2 G b2_10))).symm
                      · exact (viaR (ren 0x1054896732BA 0x1067459832BA (by decide)) G.swap (chainR5 _ (b10_2 G b2_10) (b11_6 G b6_11) b7_9 b3_4)).symm
                    · exact (viaR (ren 0x10325498AB76 0x2354107698BA (by decide)) G.swap (chainR5 _ b6_11 b7_9 (b8_4 G b4_8) (b10_2 G b2_10))).symm
                  · exact (viaR (ren 0x1045896732BA 0x1067458932BA (by decide)) G.swap (chainR5 _ (b10_2 G b2_10) (b11_6 G b6_11) b7_9 b3_5)).symm
                · exact (viaR (ren 0x10324598AB76 0x2354106798BA (by decide)) G.swap (chainR5 _ b6_11 b7_9 (b8_5 G b5_8) (b10_2 G b2_10))).symm

theorem seed910 : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  obtain ⟨u, h|h⟩ := Five.fivePairs G
  · exact viaR u G (chainR5 _ h.1 h.2.1 h.2.2.1 h.2.2.2)
  · exact (viaB u G.swap (chainB5 _ h.1 h.2.1 h.2.2.1 h.2.2.2)).symm

end WildCycles.Offset
