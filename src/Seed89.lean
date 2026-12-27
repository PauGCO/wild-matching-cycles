import NineRules
import OffsetPerm
import WMSmall
set_option autoImplicit false
set_option maxHeartbeats 80000000
set_option maxRecDepth 8192
namespace WildCycles.Nine
open WildCycles.Offset (PairMap renFor)
variable (G : Game 11)

/- In path8_k we seek a red 8-cycle or blue 9-cycle given a red path on k
   matched pairs. In path9_k the target lengths are exchanged. The normal
   form is 0,1,...,2k-1, with each wild edge implicit. For middle9_5 insert
   the unmatched vertex 10 between 3 and 4, splitting the path into two and
   three pairs. This extra case allows the reduction from path9_5.
   Every relabeling fixes 10. Its hexadecimal certificates encode the map
   and its inverse, with vertex 0 in the least significant digit. -/
private def Done8 (G : Game 11) := Has 11 8 G.red ∨ Has 11 9 G.blue
private def Done9 (G : Game 11) := Has 11 9 G.red ∨ Has 11 8 G.blue

private theorem via8 (u : PairMap 11) (G : Game 11) (h : Done8 (u.game G)) : Done8 G :=
  u.pull G h
private theorem via9 (u : PairMap 11) (G : Game 11) (h : Done9 (u.game G)) : Done9 G :=
  u.pull G h

private theorem middle9_5 (r1_2 : G.red 1 2) (r3_10 : G.red 3 10) (r4_10 : G.red 4 10) (r5_6 : G.red 5 6) (r7_8 : G.red 7 8) : Done9 G := by
  rcases e5 G with r0_7|b0_7
  · exact Or.inl (cyc9 0 1 2 3 10 4 5 6 7 rfl (r0_1 G) r1_2 (r2_3 G) r3_10 (r10_4 G r4_10) (r4_5 G) r5_6 (r6_7 G) (r7_0 G r0_7))
  · rcases e15 G with r1_8|b1_8
    · exact Or.inl (cyc9 1 2 3 10 4 5 6 7 8 rfl r1_2 (r2_3 G) r3_10 (r10_4 G r4_10) (r4_5 G) r5_6 (r6_7 G) r7_8 (r8_1 G r1_8))
    · rcases e23 G with r2_9|b2_9
      · exact Or.inl (cyc9 2 3 10 4 5 6 7 8 9 rfl (r2_3 G) r3_10 (r10_4 G r4_10) (r4_5 G) r5_6 (r6_7 G) r7_8 (r8_9 G) (r9_2 G r2_9))
      · rcases e27 G with r3_6|b3_6
        · rcases e3 G with r0_5|b0_5
          · rcases e40 G with r5_9|b5_9
            · exact Or.inl (cyc9 0 1 2 3 6 7 8 9 5 rfl (r0_1 G) r1_2 (r2_3 G) r3_6 (r6_7 G) r7_8 (r8_9 G) (r9_5 G r5_9) (r5_0 G r0_5))
            · rcases e21 G with r2_7|b2_7
              · exact Or.inl (cyc9 0 1 2 7 6 3 10 4 5 rfl (r0_1 G) r1_2 r2_7 (r7_6 G) (r6_3 G r3_6) r3_10 (r10_4 G r4_10) (r4_5 G) (r5_0 G r0_5))
              · rcases e34 G with r4_8|b4_8
                · exact Or.inl (cyc9 0 1 2 3 6 7 8 4 5 rfl (r0_1 G) r1_2 (r2_3 G) r3_6 (r6_7 G) r7_8 (r8_4 G r4_8) (r4_5 G) (r5_0 G r0_5))
                · exact Or.inr (cyc8 0 1 8 4 5 9 2 7 rfl (b0_1 G) b1_8 (b8_4 G b4_8) (b4_5 G) b5_9 (b9_2 G b2_9) b2_7 (b7_0 G b0_7))
          · rcases e13 G with r1_6|b1_6
            · rcases e35 G with r4_9|b4_9
              · exact Or.inl (cyc9 1 2 3 10 4 9 8 7 6 rfl r1_2 (r2_3 G) r3_10 (r10_4 G r4_10) r4_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_1 G r1_6))
              · rcases e39 G with r5_8|b5_8
                · exact Or.inl (cyc9 1 2 3 10 4 5 8 7 6 rfl r1_2 (r2_3 G) r3_10 (r10_4 G r4_10) (r4_5 G) r5_8 (r8_7 G r7_8) (r7_6 G) (r6_1 G r1_6))
                · rcases e43 G with r6_9|b6_9
                  · rcases e21 G with r2_7|b2_7
                    · exact Or.inl (cyc9 2 3 10 4 5 6 9 8 7 rfl (r2_3 G) r3_10 (r10_4 G r4_10) (r4_5 G) r5_6 r6_9 (r9_8 G) (r8_7 G r7_8) (r7_2 G r2_7))
                    · exact Or.inr (cyc8 0 1 8 5 4 9 2 7 rfl (b0_1 G) b1_8 (b8_5 G b5_8) (b5_4 G) b4_9 (b9_2 G b2_9) b2_7 (b7_0 G b0_7))
                  · exact Or.inr (cyc8 0 1 8 5 4 9 6 7 rfl (b0_1 G) b1_8 (b8_5 G b5_8) (b5_4 G) b4_9 (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
            · rcases e35 G with r4_9|b4_9
              · rcases e19 G with r2_5|b2_5
                · exact Or.inl (cyc9 2 3 10 4 9 8 7 6 5 rfl (r2_3 G) r3_10 (r10_4 G r4_10) r4_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_5 G r5_6) (r5_2 G r2_5))
                · exact Or.inr (cyc8 0 5 2 9 8 1 6 7 rfl b0_5 (b5_2 G b2_5) b2_9 (b9_8 G) (b8_1 G b1_8) b1_6 (b6_7 G) (b7_0 G b0_7))
              · exact Or.inr (cyc8 0 5 4 9 8 1 6 7 rfl b0_5 (b5_4 G) b4_9 (b9_8 G) (b8_1 G b1_8) b1_6 (b6_7 G) (b7_0 G b0_7))
        · exact Or.inr (cyc8 0 1 8 9 2 3 6 7 rfl (b0_1 G) b1_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_6 (b6_7 G) (b7_0 G b0_7))

private theorem path9_5 (r1_2 : G.red 1 2) (r3_4 : G.red 3 4) (r5_6 : G.red 5 6) (r7_8 : G.red 7 8) : Done9 G := by
  rcases e16 G with r1_9|b1_9
  · exact Or.inl (cyc9 1 2 3 4 5 6 7 8 9 rfl r1_2 (r2_3 G) r3_4 (r4_5 G) r5_6 (r6_7 G) r7_8 (r8_9 G) (r9_1 G r1_9))
  · rcases e6 G with r0_8|b0_8
    · exact Or.inl (cyc9 0 1 2 3 4 5 6 7 8 rfl (r0_1 G) r1_2 (r2_3 G) r3_4 (r4_5 G) r5_6 (r6_7 G) r7_8 (r8_0 G r0_8))
    · rcases e49 G with r9_10|b9_10
      · rcases e24 G with r2_10|b2_10
        · exact Or.inl (cyc9 2 3 4 5 6 7 8 9 10 rfl (r2_3 G) r3_4 (r4_5 G) r5_6 (r6_7 G) r7_8 (r8_9 G) r9_10 (r10_2 G r2_10))
        · rcases e41 G with r5_10|b5_10
          · exact via9 (renFor 11 0xA0123459876 0xA3210456789 (by decide)) G (middle9_5 _ r7_8 r9_10 r5_10 (r4_3 G r3_4) (r2_1 G r1_2))
          · rcases e8 G with r0_10|b0_10
            · exact via9 (renFor 11 0xA4567890123 0xA4567890123 (by decide)) G (middle9_5 _ (r2_1 G r1_2) r0_10 r9_10 (r8_7 G r7_8) (r6_5 G r5_6))
            · rcases e31 G with r3_10|b3_10
              · exact via9 (renFor 11 0xA4567893210 0xA4567893210 (by decide)) G (middle9_5 _ r1_2 r3_10 r9_10 (r8_7 G r7_8) (r6_5 G r5_6))
              · rcases e29 G with r3_8|b3_8
                · rcases e2 G with r0_4|b0_4
                  · exact Or.inl (cyc9 0 1 2 3 8 7 6 5 4 rfl (r0_1 G) r1_2 (r2_3 G) r3_8 (r8_7 G r7_8) (r7_6 G) (r6_5 G r5_6) (r5_4 G) (r4_0 G r0_4))
                  · rcases e23 G with r2_9|b2_9
                    · rcases e10 G with r1_3|b1_3
                      · exact Or.inl (cyc9 1 2 9 8 7 6 5 4 3 rfl r1_2 r2_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_5 G r5_6) (r5_4 G) (r4_3 G r3_4) (r3_1 G r1_3))
                      · exact Or.inr (cyc8 0 4 5 10 3 1 9 8 rfl b0_4 (b4_5 G) b5_10 (b10_3 G b3_10) (b3_1 G b1_3) b1_9 (b9_8 G) (b8_0 G b0_8))
                    · exact Or.inr (cyc8 0 1 9 2 3 10 5 4 rfl (b0_1 G) b1_9 (b9_2 G b2_9) (b2_3 G) b3_10 (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
                · rcases e3 G with r0_5|b0_5
                  · rcases e30 G with r3_9|b3_9
                    · exact Or.inl (cyc9 0 1 2 3 9 8 7 6 5 rfl (r0_1 G) r1_2 (r2_3 G) r3_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_5 G r5_6) (r5_0 G r0_5))
                    · rcases e34 G with r4_8|b4_8
                      · exact Or.inl (cyc9 0 1 2 3 4 8 7 6 5 rfl (r0_1 G) r1_2 (r2_3 G) r3_4 r4_8 (r8_7 G r7_8) (r7_6 G) (r6_5 G r5_6) (r5_0 G r0_5))
                      · exact Or.inr (cyc8 0 1 9 3 8 4 5 10 rfl (b0_1 G) b1_9 (b9_3 G b3_9) b3_8 (b8_4 G b4_8) (b4_5 G) b5_10 (b10_0 G b0_10))
                  · exact Or.inr (cyc8 0 1 9 8 3 2 10 5 rfl (b0_1 G) b1_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_10 (b10_5 G b5_10) (b5_0 G b0_5))
      · rcases e44 G with r6_10|b6_10
        · rcases e41 G with r5_10|b5_10
          · exact via9 (renFor 11 0xA0123456789 0xA0123456789 (by decide)) G (middle9_5 _ (r8_7 G r7_8) r6_10 r5_10 (r4_3 G r3_4) (r2_1 G r1_2))
          · rcases e31 G with r3_10|b3_10
            · rcases e35 G with r4_9|b4_9
              · exact via9 (renFor 11 0xA5498763210 0xA7654983210 (by decide)) G (middle9_5 _ r1_2 r3_10 r6_10 r7_8 (r9_4 G r4_9))
              · rcases e36 G with r4_10|b4_10
                · exact via9 (renFor 11 0xA9876543210 0xA9876543210 (by decide)) G (middle9_5 _ r1_2 r3_10 r4_10 r5_6 r7_8)
                · rcases e24 G with r2_10|b2_10
                  · rcases e5 G with r0_7|b0_7
                    · exact Or.inl (cyc9 0 1 2 10 3 4 5 6 7 rfl (r0_1 G) r1_2 r2_10 (r10_3 G r3_10) r3_4 (r4_5 G) r5_6 (r6_7 G) (r7_0 G r0_7))
                    · rcases e23 G with r2_9|b2_9
                      · exact Or.inl (cyc9 2 9 8 7 6 5 4 3 10 rfl r2_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_5 G r5_6) (r5_4 G) (r4_3 G r3_4) r3_10 (r10_2 G r2_10))
                      · rcases e12 G with r1_5|b1_5
                        · exact via9 (renFor 11 0xA0154326789 0xA0123765489 (by decide)) G (middle9_5 _ (r8_7 G r7_8) r6_10 r2_10 r3_4 (r5_1 G r1_5))
                        · rcases e1 G with r0_3|b0_3
                          · rcases e47 G with r7_10|b7_10
                            · exact Or.inl (cyc9 0 1 2 10 7 6 5 4 3 rfl (r0_1 G) r1_2 r2_10 (r10_7 G r7_10) (r7_6 G) (r6_5 G r5_6) (r5_4 G) (r4_3 G r3_4) (r3_0 G r0_3))
                            · exact Or.inr (cyc8 0 7 10 4 5 1 9 8 rfl b0_7 b7_10 (b10_4 G b4_10) (b4_5 G) (b5_1 G b1_5) b1_9 (b9_8 G) (b8_0 G b0_8))
                          · exact Or.inr (cyc8 0 1 5 4 10 9 2 3 rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_9 G b9_10) (b9_2 G b2_9) (b2_3 G) (b3_0 G b0_3))
                  · rcases e1 G with r0_3|b0_3
                    · rcases e22 G with r2_8|b2_8
                      · exact Or.inl (cyc9 0 1 2 8 7 6 5 4 3 rfl (r0_1 G) r1_2 r2_8 (r8_7 G r7_8) (r7_6 G) (r6_5 G r5_6) (r5_4 G) (r4_3 G r3_4) (r3_0 G r0_3))
                      · exact Or.inr (cyc8 0 1 9 4 5 10 2 8 rfl (b0_1 G) b1_9 (b9_4 G b4_9) (b4_5 G) b5_10 (b10_2 G b2_10) b2_8 (b8_0 G b0_8))
                    · exact Or.inr (cyc8 0 1 9 4 5 10 2 3 rfl (b0_1 G) b1_9 (b9_4 G b4_9) (b4_5 G) b5_10 (b10_2 G b2_10) (b2_3 G) (b3_0 G b0_3))
            · rcases e2 G with r0_4|b0_4
              · rcases e29 G with r3_8|b3_8
                · exact Or.inl (cyc9 0 1 2 3 8 7 6 5 4 rfl (r0_1 G) r1_2 (r2_3 G) r3_8 (r8_7 G r7_8) (r7_6 G) (r6_5 G r5_6) (r5_4 G) (r4_0 G r0_4))
                · rcases e23 G with r2_9|b2_9
                  · exact Or.inl (cyc9 0 1 2 9 8 7 6 5 4 rfl (r0_1 G) r1_2 r2_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_5 G r5_6) (r5_4 G) (r4_0 G r0_4))
                  · rcases e35 G with r4_9|b4_9
                    · rcases e12 G with r1_5|b1_5
                      · exact Or.inl (cyc9 1 2 3 4 9 8 7 6 5 rfl r1_2 (r2_3 G) r3_4 r4_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_5 G r5_6) (r5_1 G r1_5))
                      · exact Or.inr (cyc8 0 1 5 10 3 2 9 8 rfl (b0_1 G) b1_5 b5_10 (b10_3 G b3_10) (b3_2 G) b2_9 (b9_8 G) (b8_0 G b0_8))
                    · exact Or.inr (cyc8 0 1 9 4 5 10 3 8 rfl (b0_1 G) b1_9 (b9_4 G b4_9) (b4_5 G) b5_10 (b10_3 G b3_10) b3_8 (b8_0 G b0_8))
              · rcases e23 G with r2_9|b2_9
                · rcases e10 G with r1_3|b1_3
                  · exact Or.inl (cyc9 1 2 9 8 7 6 5 4 3 rfl r1_2 r2_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_5 G r5_6) (r5_4 G) (r4_3 G r3_4) (r3_1 G r1_3))
                  · exact Or.inr (cyc8 0 4 5 10 3 1 9 8 rfl b0_4 (b4_5 G) b5_10 (b10_3 G b3_10) (b3_1 G b1_3) b1_9 (b9_8 G) (b8_0 G b0_8))
                · exact Or.inr (cyc8 0 1 9 2 3 10 5 4 rfl (b0_1 G) b1_9 (b9_2 G b2_9) (b2_3 G) b3_10 (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
        · rcases e2 G with r0_4|b0_4
          · rcases e29 G with r3_8|b3_8
            · exact Or.inl (cyc9 0 1 2 3 8 7 6 5 4 rfl (r0_1 G) r1_2 (r2_3 G) r3_8 (r8_7 G r7_8) (r7_6 G) (r6_5 G r5_6) (r5_4 G) (r4_0 G r0_4))
            · rcases e23 G with r2_9|b2_9
              · exact Or.inl (cyc9 0 1 2 9 8 7 6 5 4 rfl (r0_1 G) r1_2 r2_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_5 G r5_6) (r5_4 G) (r4_0 G r0_4))
              · rcases e5 G with r0_7|b0_7
                · rcases e42 G with r6_8|b6_8
                  · exact Or.inl (cyc9 0 1 2 3 4 5 6 8 7 rfl (r0_1 G) r1_2 (r2_3 G) r3_4 (r4_5 G) r5_6 r6_8 (r8_7 G r7_8) (r7_0 G r0_7))
                  · rcases e40 G with r5_9|b5_9
                    · exact Or.inl (cyc9 0 1 2 3 4 5 9 8 7 rfl (r0_1 G) r1_2 (r2_3 G) r3_4 (r4_5 G) r5_9 (r9_8 G) (r8_7 G r7_8) (r7_0 G r0_7))
                    · rcases e31 G with r3_10|b3_10
                      · rcases e36 G with r4_10|b4_10
                        · exact Or.inl (cyc9 0 1 2 3 10 4 5 6 7 rfl (r0_1 G) r1_2 (r2_3 G) r3_10 (r10_4 G r4_10) (r4_5 G) r5_6 (r6_7 G) (r7_0 G r0_7))
                        · exact Or.inr (cyc8 0 1 9 5 4 10 6 8 rfl (b0_1 G) b1_9 (b9_5 G b5_9) (b5_4 G) b4_10 (b10_6 G b6_10) b6_8 (b8_0 G b0_8))
                      · exact Or.inr (cyc8 0 1 9 2 3 10 6 8 rfl (b0_1 G) b1_9 (b9_2 G b2_9) (b2_3 G) b3_10 (b10_6 G b6_10) b6_8 (b8_0 G b0_8))
                · exact Or.inr (cyc8 0 7 6 10 9 2 3 8 rfl b0_7 (b7_6 G) b6_10 (b10_9 G b9_10) (b9_2 G b2_9) (b2_3 G) b3_8 (b8_0 G b0_8))
          · rcases e5 G with r0_7|b0_7
            · rcases e42 G with r6_8|b6_8
              · exact Or.inl (cyc9 0 1 2 3 4 5 6 8 7 rfl (r0_1 G) r1_2 (r2_3 G) r3_4 (r4_5 G) r5_6 r6_8 (r8_7 G r7_8) (r7_0 G r0_7))
              · rcases e40 G with r5_9|b5_9
                · exact Or.inl (cyc9 0 1 2 3 4 5 9 8 7 rfl (r0_1 G) r1_2 (r2_3 G) r3_4 (r4_5 G) r5_9 (r9_8 G) (r8_7 G r7_8) (r7_0 G r0_7))
                · rcases e15 G with r1_8|b1_8
                  · rcases e22 G with r2_8|b2_8
                    · exact Or.inl (cyc9 0 1 8 2 3 4 5 6 7 rfl (r0_1 G) r1_8 (r8_2 G r2_8) (r2_3 G) r3_4 (r4_5 G) r5_6 (r6_7 G) (r7_0 G r0_7))
                    · rcases e0 G with r0_2|b0_2
                      · exact Or.inl (cyc9 0 1 8 7 6 5 4 3 2 rfl (r0_1 G) r1_8 (r8_7 G r7_8) (r7_6 G) (r6_5 G r5_6) (r5_4 G) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
                      · rcases e46 G with r7_9|b7_9
                        · exact Or.inl (cyc9 1 2 3 4 5 6 7 9 8 rfl r1_2 (r2_3 G) r3_4 (r4_5 G) r5_6 (r6_7 G) r7_9 (r9_8 G) (r8_1 G r1_8))
                        · exact Or.inr (cyc8 0 2 8 6 7 9 5 4 rfl b0_2 b2_8 (b8_6 G b6_8) (b6_7 G) b7_9 (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))
                  · exact Or.inr (cyc8 0 1 8 6 10 9 5 4 rfl (b0_1 G) b1_8 (b8_6 G b6_8) b6_10 (b10_9 G b9_10) (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))
            · rcases e12 G with r1_5|b1_5
              · rcases e35 G with r4_9|b4_9
                · exact Or.inl (cyc9 1 2 3 4 9 8 7 6 5 rfl r1_2 (r2_3 G) r3_4 r4_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_5 G r5_6) (r5_1 G r1_5))
                · rcases e41 G with r5_10|b5_10
                  · rcases e23 G with r2_9|b2_9
                    · rcases e10 G with r1_3|b1_3
                      · exact Or.inl (cyc9 1 2 9 8 7 6 5 4 3 rfl r1_2 r2_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_5 G r5_6) (r5_4 G) (r4_3 G r3_4) (r3_1 G r1_3))
                      · rcases e27 G with r3_6|b3_6
                        · exact Or.inl (cyc9 1 2 9 8 7 6 3 4 5 rfl r1_2 r2_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_3 G r3_6) r3_4 (r4_5 G) (r5_1 G r1_5))
                        · rcases e11 G with r1_4|b1_4
                          · exact Or.inl (cyc9 1 4 3 2 9 8 7 6 5 rfl r1_4 (r4_3 G r3_4) (r3_2 G) r2_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_5 G r5_6) (r5_1 G r1_5))
                          · exact Or.inr (cyc8 0 7 6 3 1 4 9 8 rfl b0_7 (b7_6 G) (b6_3 G b3_6) (b3_1 G b1_3) b1_4 b4_9 (b9_8 G) (b8_0 G b0_8))
                    · rcases e31 G with r3_10|b3_10
                      · rcases e36 G with r4_10|b4_10
                        · exact via9 (renFor 11 0xA9876543210 0xA9876543210 (by decide)) G (middle9_5 _ r1_2 r3_10 r4_10 r5_6 r7_8)
                        · rcases e32 G with r4_6|b4_6
                          · exact via9 (renFor 11 0xA9876453210 0xA9876453210 (by decide)) G (middle9_5 _ r1_2 r3_10 r5_10 r4_6 r7_8)
                          · rcases e48 G with r8_10|b8_10
                            · rcases e17 G with r1_10|b1_10
                              · exact Or.inl (cyc9 1 2 3 4 5 6 7 8 10 rfl r1_2 (r2_3 G) r3_4 (r4_5 G) r5_6 (r6_7 G) r7_8 r8_10 (r10_1 G r1_10))
                              · exact Or.inr (cyc8 0 7 6 4 10 1 9 8 rfl b0_7 (b7_6 G) (b6_4 G b4_6) b4_10 (b10_1 G b1_10) b1_9 (b9_8 G) (b8_0 G b0_8))
                            · exact Or.inr (cyc8 0 1 9 8 10 4 6 7 rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_4 G b4_10) b4_6 (b6_7 G) (b7_0 G b0_7))
                      · exact Or.inr (cyc8 0 1 9 2 3 10 6 7 rfl (b0_1 G) b1_9 (b9_2 G b2_9) (b2_3 G) b3_10 (b10_6 G b6_10) (b6_7 G) (b7_0 G b0_7))
                  · exact Or.inr (cyc8 0 1 9 4 5 10 6 7 rfl (b0_1 G) b1_9 (b9_4 G b4_9) (b4_5 G) b5_10 (b10_6 G b6_10) (b6_7 G) (b7_0 G b0_7))
              · exact Or.inr (cyc8 0 4 5 1 9 10 6 7 rfl b0_4 (b4_5 G) (b5_1 G b1_5) b1_9 b9_10 (b10_6 G b6_10) (b6_7 G) (b7_0 G b0_7))

private theorem path8_5 (r1_2 : G.red 1 2) (r3_4 : G.red 3 4) (r5_6 : G.red 5 6) (r7_8 : G.red 7 8) : Done8 G := by
  rcases e15 G with r1_8|b1_8
  · exact Or.inl (cyc8 1 2 3 4 5 6 7 8 rfl r1_2 (r2_3 G) r3_4 (r4_5 G) r5_6 (r6_7 G) r7_8 (r8_1 G r1_8))
  · rcases e5 G with r0_7|b0_7
    · exact Or.inl (cyc8 0 1 2 3 4 5 6 7 rfl (r0_1 G) r1_2 (r2_3 G) r3_4 (r4_5 G) r5_6 (r6_7 G) (r7_0 G r0_7))
    · rcases e23 G with r2_9|b2_9
      · exact Or.inl (cyc8 2 3 4 5 6 7 8 9 rfl (r2_3 G) r3_4 (r4_5 G) r5_6 (r6_7 G) r7_8 (r8_9 G) (r9_2 G r2_9))
      · rcases e26 G with r3_5|b3_5
        · rcases e32 G with r4_6|b4_6
          · rcases e16 G with r1_9|b1_9
            · exact Or.inl (cyc8 1 2 3 4 6 7 8 9 rfl r1_2 (r2_3 G) r3_4 r4_6 (r6_7 G) r7_8 (r8_9 G) (r9_1 G r1_9))
            · rcases e6 G with r0_8|b0_8
              · exact Or.inl (cyc8 0 1 2 3 4 6 7 8 rfl (r0_1 G) r1_2 (r2_3 G) r3_4 r4_6 (r6_7 G) r7_8 (r8_0 G r0_8))
              · rcases e11 G with r1_4|b1_4
                · rcases e34 G with r4_8|b4_8
                  · exact Or.inl (cyc8 1 2 3 5 6 7 8 4 rfl r1_2 (r2_3 G) r3_5 r5_6 (r6_7 G) r7_8 (r8_4 G r4_8) (r4_1 G r1_4))
                  · rcases e12 G with r1_5|b1_5
                    · rcases e27 G with r3_6|b3_6
                      · rcases e29 G with r3_8|b3_8
                        · exact Or.inl (cyc8 1 2 3 8 7 6 4 5 rfl r1_2 (r2_3 G) r3_8 (r8_7 G r7_8) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_1 G r1_5))
                        · rcases e38 G with r5_7|b5_7
                          · rcases e3 G with r0_5|b0_5
                            · exact Or.inl (cyc8 0 1 2 3 4 6 7 5 rfl (r0_1 G) r1_2 (r2_3 G) r3_4 r4_6 (r6_7 G) (r7_5 G r5_7) (r5_0 G r0_5))
                            · rcases e43 G with r6_9|b6_9
                              · exact Or.inl (cyc8 1 2 3 6 9 8 7 5 rfl r1_2 (r2_3 G) r3_6 r6_9 (r9_8 G) (r8_7 G r7_8) (r7_5 G r5_7) (r5_1 G r1_5))
                              · exact Or.inr (cyc9 0 5 4 8 3 2 9 6 7 rfl b0_5 (b5_4 G) b4_8 (b8_3 G b3_8) (b3_2 G) b2_9 (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
                          · exact Or.inr (cyc9 0 1 9 2 3 8 4 5 7 rfl (b0_1 G) b1_9 (b9_2 G b2_9) (b2_3 G) b3_8 (b8_4 G b4_8) (b4_5 G) b5_7 (b7_0 G b0_7))
                      · exact (via9 (renFor 11 0xA5489236701 0xA6723984501 (by decide)) G.swap (path9_5 _ b0_7 (b6_3 G b3_6) b2_9 (b8_4 G b4_8))).symm
                    · exact (via9 (renFor 11 0xA6701548923 0xA2389540167 (by decide)) G.swap (path9_5 _ b2_9 (b8_4 G b4_8) (b5_1 G b1_5) b0_7)).symm
                · rcases e39 G with r5_8|b5_8
                  · rcases e38 G with r5_7|b5_7
                    · rcases e3 G with r0_5|b0_5
                      · exact Or.inl (cyc8 0 1 2 3 4 6 7 5 rfl (r0_1 G) r1_2 (r2_3 G) r3_4 r4_6 (r6_7 G) (r7_5 G r5_7) (r5_0 G r0_5))
                      · rcases e20 G with r2_6|b2_6
                        · rcases e43 G with r6_9|b6_9
                          · exact Or.inl (cyc8 2 3 4 5 7 8 9 6 rfl (r2_3 G) r3_4 (r4_5 G) r5_7 r7_8 (r8_9 G) (r9_6 G r6_9) (r6_2 G r2_6))
                          · rcases e10 G with r1_3|b1_3
                            · exact Or.inl (cyc8 1 2 6 7 8 5 4 3 rfl r1_2 r2_6 (r6_7 G) r7_8 (r8_5 G r5_8) (r5_4 G) (r4_3 G r3_4) (r3_1 G r1_3))
                            · exact Or.inr (cyc9 0 5 4 1 3 2 9 6 7 rfl b0_5 (b5_4 G) (b4_1 G b1_4) b1_3 (b3_2 G) b2_9 (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
                        · exact Or.inr (cyc9 0 5 4 1 8 9 2 6 7 rfl b0_5 (b5_4 G) (b4_1 G b1_4) b1_8 (b8_9 G) (b9_2 G b2_9) b2_6 (b6_7 G) (b7_0 G b0_7))
                    · exact (via9 (renFor 11 0xA6754108923 0xA2389760154 (by decide)) G.swap (path9_5 _ b2_9 (b8_0 G b0_8) b1_4 b5_7)).symm
                  · exact (via9 (renFor 11 0xA6701458923 0xA2389450167 (by decide)) G.swap (path9_5 _ b2_9 (b8_5 G b5_8) (b4_1 G b1_4) b0_7)).symm
          · exact (via9 (renFor 11 0xA5467018923 0xA2367980145 (by decide)) G.swap (path9_5 _ b2_9 (b8_1 G b1_8) b0_7 (b6_4 G b4_6))).symm
        · exact (via9 (renFor 11 0xA6701892354 0xA4589102367 (by decide)) G.swap (path9_5 _ (b5_3 G b3_5) b2_9 (b8_1 G b1_8) b0_7)).symm

private theorem path8_4 (r1_2 : G.red 1 2) (r3_4 : G.red 3 4) (r5_6 : G.red 5 6) : Done8 G := by
  rcases e46 G with r7_9|b7_9
  · exact via8 (renFor 11 0xA8976543210 0xA8976543210 (by decide)) G (path8_5 _ r1_2 r3_4 r5_6 r7_9)
  · rcases e6 G with r0_8|b0_8
    · exact via8 (renFor 11 0xA9801234567 0xA9801234567 (by decide)) G (path8_5 _ (r6_5 G r5_6) (r4_3 G r3_4) (r2_1 G r1_2) r0_8)
    · rcases e45 G with r7_8|b7_8
      · exact via8 (renFor 11 0xA9876543210 0xA9876543210 (by decide)) G (path8_5 _ r1_2 r3_4 r5_6 r7_8)
      · rcases e7 G with r0_9|b0_9
        · exact via8 (renFor 11 0xA8901234567 0xA8901234567 (by decide)) G (path8_5 _ (r6_5 G r5_6) (r4_3 G r3_4) (r2_1 G r1_2) r0_9)
        · rcases e5 G with r0_7|b0_7
          · exact Or.inl (cyc8 0 1 2 3 4 5 6 7 rfl (r0_1 G) r1_2 (r2_3 G) r3_4 (r4_5 G) r5_6 (r6_7 G) (r7_0 G r0_7))
          · rcases e29 G with r3_8|b3_8
            · rcases e35 G with r4_9|b4_9
              · exact via8 (renFor 11 0xA7654983210 0xA5498763210 (by decide)) G (path8_5 _ r1_2 r3_8 (r9_4 G r4_9) r5_6)
              · rcases e2 G with r0_4|b0_4
                · exact via8 (renFor 11 0xA9832104567 0xA9801237654 (by decide)) G (path8_5 _ (r6_5 G r5_6) (r4_0 G r0_4) r1_2 r3_8)
                · rcases e14 G with r1_7|b1_7
                  · rcases e18 G with r2_4|b2_4
                    · exact via8 (renFor 11 0xA9832456710 0xA9823457610 (by decide)) G (path8_5 _ r1_7 (r6_5 G r5_6) (r4_2 G r2_4) r3_8)
                    · rcases e40 G with r5_9|b5_9
                      · exact Or.inl (cyc8 1 2 3 8 9 5 6 7 rfl r1_2 (r2_3 G) r3_8 (r8_9 G) (r9_5 G r5_9) r5_6 (r6_7 G) (r7_1 G r1_7))
                      · rcases e22 G with r2_8|b2_8
                        · exact Or.inl (cyc8 1 2 8 3 4 5 6 7 rfl r1_2 r2_8 (r8_3 G r3_8) r3_4 (r4_5 G) r5_6 (r6_7 G) (r7_1 G r1_7))
                        · rcases e16 G with r1_9|b1_9
                          · exact Or.inl (cyc8 1 7 6 5 4 3 8 9 rfl r1_7 (r7_6 G) (r6_5 G r5_6) (r5_4 G) (r4_3 G r3_4) r3_8 (r8_9 G) (r9_1 G r1_9))
                          · rcases e3 G with r0_5|b0_5
                            · rcases e4 G with r0_6|b0_6
                              · exact Or.inl (cyc8 0 5 4 3 2 1 7 6 rfl r0_5 (r5_4 G) (r4_3 G r3_4) (r3_2 G) (r2_1 G r1_2) r1_7 (r7_6 G) (r6_0 G r0_6))
                              · exact Or.inr (cyc9 0 1 9 5 4 2 8 7 6 rfl (b0_1 G) b1_9 (b9_5 G b5_9) (b5_4 G) (b4_2 G b2_4) b2_8 (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
                            · exact (via9 (renFor 11 0xA6789105423 0xA6789320154 (by decide)) G.swap (path9_5 _ b2_4 (b5_0 G b0_5) b1_9 (b8_7 G b7_8))).symm
                  · rcases e27 G with r3_6|b3_6
                    · rcases e23 G with r2_9|b2_9
                      · rcases e13 G with r1_6|b1_6
                        · exact Or.inl (cyc8 1 2 9 8 3 4 5 6 rfl r1_2 r2_9 (r9_8 G) (r8_3 G r3_8) r3_4 (r4_5 G) r5_6 (r6_1 G r1_6))
                        · rcases e21 G with r2_7|b2_7
                          · exact Or.inl (cyc8 2 7 6 5 4 3 8 9 rfl r2_7 (r7_6 G) (r6_5 G r5_6) (r5_4 G) (r4_3 G r3_4) r3_8 (r8_9 G) (r9_2 G r2_9))
                          · exact (via9 (renFor 11 0xA5498016723 0xA7623980145 (by decide)) G.swap (path9_5 _ b2_7 (b6_1 G b1_6) b0_8 (b9_4 G b4_9))).symm
                      · rcases e42 G with r6_8|b6_8
                        · rcases e39 G with r5_8|b5_8
                          · rcases e13 G with r1_6|b1_6
                            · rcases e32 G with r4_6|b4_6
                              · rcases e10 G with r1_3|b1_3
                                · rcases e28 G with r3_7|b3_7
                                  · exact via8 (renFor 11 0xA9854673210 0xA9845763210 (by decide)) G (path8_5 _ r1_2 r3_7 (r6_4 G r4_6) r5_8)
                                  · rcases e15 G with r1_8|b1_8
                                    · rcases e3 G with r0_5|b0_5
                                      · exact Or.inl (cyc8 0 1 2 3 4 6 8 5 rfl (r0_1 G) r1_2 (r2_3 G) r3_4 r4_6 r6_8 (r8_5 G r5_8) (r5_0 G r0_5))
                                      · rcases e34 G with r4_8|b4_8
                                        · rcases e30 G with r3_9|b3_9
                                          · exact Or.inl (cyc8 1 2 3 9 8 4 5 6 rfl r1_2 (r2_3 G) r3_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) r5_6 (r6_1 G r1_6))
                                          · rcases e21 G with r2_7|b2_7
                                            · exact Or.inl (cyc8 1 2 7 6 3 4 5 8 rfl r1_2 r2_7 (r7_6 G) (r6_3 G r3_6) r3_4 (r4_5 G) r5_8 (r8_1 G r1_8))
                                            · rcases e40 G with r5_9|b5_9
                                              · exact Or.inl (cyc8 1 2 3 4 5 9 8 6 rfl r1_2 (r2_3 G) r3_4 (r4_5 G) r5_9 (r9_8 G) (r8_6 G r6_8) (r6_1 G r1_6))
                                              · rcases e33 G with r4_7|b4_7
                                                · exact Or.inl (cyc8 1 2 3 4 7 6 5 8 rfl r1_2 (r2_3 G) r3_4 r4_7 (r7_6 G) (r6_5 G r5_6) r5_8 (r8_1 G r1_8))
                                                · rcases e36 G with r4_10|b4_10
                                                  · rcases e17 G with r1_10|b1_10
                                                    · exact Or.inl (cyc8 1 2 3 6 8 5 4 10 rfl r1_2 (r2_3 G) r3_6 r6_8 (r8_5 G r5_8) (r5_4 G) r4_10 (r10_1 G r1_10))
                                                    · rcases e24 G with r2_10|b2_10
                                                      · exact Or.inl (cyc8 1 3 2 10 4 5 6 8 rfl r1_3 (r3_2 G) r2_10 (r10_4 G r4_10) (r4_5 G) r5_6 r6_8 (r8_1 G r1_8))
                                                      · exact Or.inr (cyc9 0 1 10 2 3 7 4 5 9 rfl (b0_1 G) b1_10 (b10_2 G b2_10) (b2_3 G) b3_7 (b7_4 G b4_7) (b4_5 G) b5_9 (b9_0 G b0_9))
                                                  · rcases e8 G with r0_10|b0_10
                                                    · rcases e48 G with r8_10|b8_10
                                                      · exact Or.inl (cyc8 0 1 2 3 4 5 8 10 rfl (r0_1 G) r1_2 (r2_3 G) r3_4 (r4_5 G) r5_8 r8_10 (r10_0 G r0_10))
                                                      · exact Or.inr (cyc9 0 1 7 2 3 9 8 10 4 rfl (b0_1 G) b1_7 (b7_2 G b2_7) (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_4 G b4_10) (b4_0 G b0_4))
                                                    · exact Or.inr (cyc9 0 1 7 2 3 9 5 4 10 rfl (b0_1 G) b1_7 (b7_2 G b2_7) (b2_3 G) b3_9 (b9_5 G b5_9) (b5_4 G) b4_10 (b10_0 G b0_10))
                                        · exact Or.inr (cyc9 0 1 7 3 2 9 8 4 5 rfl (b0_1 G) b1_7 (b7_3 G b3_7) (b3_2 G) b2_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_0 G b0_5))
                                    · exact (via9 (renFor 11 0xA6732981045 0xA5489017632 (by decide)) G.swap (path9_5 _ (b4_0 G b0_4) b1_8 (b9_2 G b2_9) b3_7)).symm
                                · exact (via9 (renFor 11 0xA6789231045 0xA6789014532 (by decide)) G.swap (path9_5 _ (b4_0 G b0_4) b1_3 b2_9 (b8_7 G b7_8))).symm
                              · exact (via9 (renFor 11 0xA5467108923 0xA2367980154 (by decide)) G.swap (path9_5 _ b2_9 (b8_0 G b0_8) b1_7 (b6_4 G b4_6))).symm
                            · exact (via9 (renFor 11 0xA5401678923 0xA2345980167 (by decide)) G.swap (path9_5 _ b2_9 (b8_7 G b7_8) (b6_1 G b1_6) b0_4)).symm
                          · exact (via9 (renFor 11 0xA6710458923 0xA2389450176 (by decide)) G.swap (path9_5 _ b2_9 (b8_5 G b5_8) (b4_0 G b0_4) b1_7)).symm
                        · exact (via9 (renFor 11 0xA5401768923 0xA2354980167 (by decide)) G.swap (path9_5 _ b2_9 (b8_6 G b6_8) (b7_1 G b1_7) b0_4)).symm
                    · exact (via9 (renFor 11 0xA5498017632 0xA7632981045 (by decide)) G.swap (path9_5 _ b3_6 (b7_1 G b1_7) b0_8 (b9_4 G b4_9))).symm
            · rcases e43 G with r6_9|b6_9
              · rcases e38 G with r5_7|b5_7
                · exact via8 (renFor 11 0xA8967543210 0xA8967543210 (by decide)) G (path8_5 _ r1_2 r3_4 r5_7 r6_9)
                · rcases e15 G with r1_8|b1_8
                  · exact Or.inl (cyc8 1 2 3 4 5 6 9 8 rfl r1_2 (r2_3 G) r3_4 (r4_5 G) r5_6 r6_9 (r9_8 G) (r8_1 G r1_8))
                  · rcases e39 G with r5_8|b5_8
                    · exact via8 (renFor 11 0xA7698543210 0xA7698543210 (by decide)) G (path8_5 _ r1_2 r3_4 r5_8 (r9_6 G r6_9))
                    · rcases e13 G with r1_6|b1_6
                      · rcases e23 G with r2_9|b2_9
                        · rcases e1 G with r0_3|b0_3
                          · exact Or.inl (cyc8 0 1 2 9 6 5 4 3 rfl (r0_1 G) r1_2 r2_9 (r9_6 G r6_9) (r6_5 G r5_6) (r5_4 G) (r4_3 G r3_4) (r3_0 G r0_3))
                          · rcases e35 G with r4_9|b4_9
                            · rcases e14 G with r1_7|b1_7
                              · exact via8 (renFor 11 0xA8923456710 0xA8923456710 (by decide)) G (path8_5 _ r1_7 (r6_5 G r5_6) (r4_3 G r3_4) r2_9)
                              · rcases e27 G with r3_6|b3_6
                                · rcases e28 G with r3_7|b3_7
                                  · exact via8 (renFor 11 0xA8945673210 0xA8945673210 (by decide)) G (path8_5 _ r1_2 r3_7 (r6_5 G r5_6) r4_9)
                                  · rcases e3 G with r0_5|b0_5
                                    · exact Or.inl (cyc8 0 1 2 3 4 9 6 5 rfl (r0_1 G) r1_2 (r2_3 G) r3_4 r4_9 (r9_6 G r6_9) (r6_5 G r5_6) (r5_0 G r0_5))
                                    · rcases e36 G with r4_10|b4_10
                                      · rcases e48 G with r8_10|b8_10
                                        · exact Or.inl (cyc8 1 2 3 4 10 8 9 6 rfl r1_2 (r2_3 G) r3_4 r4_10 (r10_8 G r8_10) (r8_9 G) (r9_6 G r6_9) (r6_1 G r1_6))
                                        · rcases e34 G with r4_8|b4_8
                                          · rcases e40 G with r5_9|b5_9
                                            · exact Or.inl (cyc8 1 2 3 4 8 9 5 6 rfl r1_2 (r2_3 G) r3_4 r4_8 (r8_9 G) (r9_5 G r5_9) r5_6 (r6_1 G r1_6))
                                            · rcases e2 G with r0_4|b0_4
                                              · exact Or.inl (cyc8 0 1 2 3 6 9 8 4 rfl (r0_1 G) r1_2 (r2_3 G) r3_6 r6_9 (r9_8 G) (r8_4 G r4_8) (r4_0 G r0_4))
                                              · exact (via9 (renFor 11 0xA6710459832 0xA3289451076 (by decide)) G.swap (path9_5 _ b3_8 (b9_5 G b5_9) (b4_0 G b0_4) b1_7)).symm
                                          · rcases e12 G with r1_5|b1_5
                                            · rcases e30 G with r3_9|b3_9
                                              · rcases e24 G with r2_10|b2_10
                                                · exact Or.inl (cyc8 1 5 4 10 2 3 9 6 rfl r1_5 (r5_4 G) r4_10 (r10_2 G r2_10) (r2_3 G) r3_9 (r9_6 G r6_9) (r6_1 G r1_6))
                                                · exact Or.inr (cyc9 0 1 7 3 2 10 8 4 5 rfl (b0_1 G) b1_7 (b7_3 G b3_7) (b3_2 G) b2_10 (b10_8 G b8_10) (b8_4 G b4_8) (b4_5 G) (b5_0 G b0_5))
                                              · exact (via9 (renFor 11 0xA6710548932 0xA2389541076 (by decide)) G.swap (path9_5 _ b3_9 (b8_4 G b4_8) (b5_0 G b0_5) b1_7)).symm
                                            · exact (via9 (renFor 11 0xA6798451032 0xA7689451032 (by decide)) G.swap (path9_5 _ (b3_0 G b0_3) b1_5 b4_8 (b9_7 G b7_9))).symm
                                      · rcases e17 G with r1_10|b1_10
                                        · rcases e49 G with r9_10|b9_10
                                          · exact Or.inl (cyc8 1 2 3 4 5 6 9 10 rfl r1_2 (r2_3 G) r3_4 (r4_5 G) r5_6 r6_9 r9_10 (r10_1 G r1_10))
                                          · exact Or.inr (cyc9 0 1 7 3 8 9 10 4 5 rfl (b0_1 G) b1_7 (b7_3 G b3_7) b3_8 (b8_9 G) b9_10 (b10_4 G b4_10) (b4_5 G) (b5_0 G b0_5))
                                        · exact Or.inr (cyc9 0 1 10 4 5 7 3 8 9 rfl (b0_1 G) b1_10 (b10_4 G b4_10) (b4_5 G) b5_7 (b7_3 G b3_7) b3_8 (b8_9 G) (b9_0 G b0_9))
                                · exact (via9 (renFor 11 0xA4589017632 0xA6732891045 (by decide)) G.swap (path9_5 _ b3_6 (b7_1 G b1_7) b0_9 (b8_5 G b5_8))).symm
                            · exact (via9 (renFor 11 0xA6754981032 0xA5489761032 (by decide)) G.swap (path9_5 _ (b3_0 G b0_3) b1_8 (b9_4 G b4_9) b5_7)).symm
                        · rcases e26 G with r3_5|b3_5
                          · rcases e35 G with r4_9|b4_9
                            · rcases e4 G with r0_6|b0_6
                              · exact Or.inl (cyc8 0 1 2 3 5 4 9 6 rfl (r0_1 G) r1_2 (r2_3 G) r3_5 (r5_4 G) r4_9 (r9_6 G r6_9) (r6_0 G r0_6))
                              · exact (via9 (renFor 11 0xA4576018923 0xA2376890145 (by decide)) G.swap (path9_5 _ b2_9 (b8_1 G b1_8) b0_6 (b7_5 G b5_7))).symm
                            · exact Or.inr (cyc9 0 1 8 3 2 9 4 5 7 rfl (b0_1 G) b1_8 (b8_3 G b3_8) (b3_2 G) b2_9 (b9_4 G b4_9) (b4_5 G) b5_7 (b7_0 G b0_7))
                          · exact (via9 (renFor 11 0xA6701892354 0xA4589102367 (by decide)) G.swap (path9_5 _ (b5_3 G b3_5) b2_9 (b8_1 G b1_8) b0_7)).symm
                      · exact (via9 (renFor 11 0xA4576109832 0xA3276891054 (by decide)) G.swap (path9_5 _ b3_8 (b9_0 G b0_9) b1_6 (b7_5 G b5_7))).symm
              · rcases e12 G with r1_5|b1_5
                · rcases e0 G with r0_2|b0_2
                  · rcases e33 G with r4_7|b4_7
                    · exact Or.inl (cyc8 0 1 5 6 7 4 3 2 rfl (r0_1 G) r1_5 r5_6 (r6_7 G) (r7_4 G r4_7) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
                    · rcases e3 G with r0_5|b0_5
                      · rcases e13 G with r1_6|b1_6
                        · rcases e20 G with r2_6|b2_6
                          · rcases e40 G with r5_9|b5_9
                            · exact via8 (renFor 11 0xA8954320167 0xA8901765423 (by decide)) G (path8_5 _ (r6_1 G r1_6) r0_2 r3_4 r5_9)
                            · rcases e27 G with r3_6|b3_6
                              · rcases e15 G with r1_8|b1_8
                                · exact via8 (renFor 11 0xA9810543267 0xA9801543276 (by decide)) G (path8_5 _ (r6_2 G r2_6) r3_4 (r5_0 G r0_5) r1_8)
                                · rcases e21 G with r2_7|b2_7
                                  · exact Or.inl (cyc8 0 1 2 7 6 3 4 5 rfl (r0_1 G) r1_2 r2_7 (r7_6 G) (r6_3 G r3_6) r3_4 (r4_5 G) (r5_0 G r0_5))
                                  · exact Or.inr (cyc9 0 1 8 3 2 7 4 5 9 rfl (b0_1 G) b1_8 (b8_3 G b3_8) (b3_2 G) b2_7 (b7_4 G b4_7) (b4_5 G) b5_9 (b9_0 G b0_9))
                              · exact (via9 (renFor 11 0xA2367459801 0xA3267458901 (by decide)) G.swap (path9_5 _ b0_8 (b9_5 G b5_9) b4_7 (b6_3 G b3_6))).symm
                          · exact (via9 (renFor 11 0xA5476238901 0xA2376984501 (by decide)) G.swap (path9_5 _ b0_9 (b8_3 G b3_8) b2_6 (b7_4 G b4_7))).symm
                        · exact (via9 (renFor 11 0xA5476109832 0xA3276981054 (by decide)) G.swap (path9_5 _ b3_8 (b9_0 G b0_9) b1_6 (b7_4 G b4_7))).symm
                      · exact (via9 (renFor 11 0xA2389674501 0xA6745238901 (by decide)) G.swap (path9_5 _ b0_5 b4_7 b6_9 (b8_3 G b3_8))).symm
                  · rcases e33 G with r4_7|b4_7
                    · rcases e3 G with r0_5|b0_5
                      · exact Or.inl (cyc8 0 1 2 3 4 7 6 5 rfl (r0_1 G) r1_2 (r2_3 G) r3_4 r4_7 (r7_6 G) (r6_5 G r5_6) (r5_0 G r0_5))
                      · rcases e35 G with r4_9|b4_9
                        · rcases e38 G with r5_7|b5_7
                          · rcases e13 G with r1_6|b1_6
                            · rcases e27 G with r3_6|b3_6
                              · exact via8 (renFor 11 0xA8945763210 0xA8954673210 (by decide)) G (path8_5 _ r1_2 r3_6 (r7_5 G r5_7) r4_9)
                              · rcases e39 G with r5_8|b5_8
                                · exact Or.inl (cyc8 1 2 3 4 9 8 5 6 rfl r1_2 (r2_3 G) r3_4 r4_9 (r9_8 G) (r8_5 G r5_8) r5_6 (r6_1 G r1_6))
                                · exact (via9 (renFor 11 0xA4589763201 0xA6754893201 (by decide)) G.swap (path9_5 _ b0_2 b3_6 b7_9 (b8_5 G b5_8))).symm
                            · exact (via9 (renFor 11 0xA4501679832 0xA3245891067 (by decide)) G.swap (path9_5 _ b3_8 (b9_7 G b7_9) (b6_1 G b1_6) b0_5)).symm
                          · exact (via9 (renFor 11 0xA4576983201 0xA5476893201 (by decide)) G.swap (path9_5 _ b0_2 b3_8 (b9_6 G b6_9) (b7_5 G b5_7))).symm
                        · exact Or.inr (cyc9 0 2 3 8 7 6 9 4 5 rfl b0_2 (b2_3 G) b3_8 (b8_7 G b7_8) (b7_6 G) b6_9 (b9_4 G b4_9) (b4_5 G) (b5_0 G b0_5))
                    · exact (via9 (renFor 11 0xA5476983201 0xA5476983201 (by decide)) G.swap (path9_5 _ b0_2 b3_8 (b9_6 G b6_9) (b7_4 G b4_7))).symm
                · exact (via9 (renFor 11 0xA4510769832 0xA3254891076 (by decide)) G.swap (path9_5 _ b3_8 (b9_6 G b6_9) (b7_0 G b0_7) b1_5)).symm

private theorem path9_4 (r1_2 : G.red 1 2) (r3_4 : G.red 3 4) (r5_6 : G.red 5 6) : Done9 G := by
  rcases e6 G with r0_8|b0_8
  · exact via9 (renFor 11 0xA9801234567 0xA9801234567 (by decide)) G (path9_5 _ (r6_5 G r5_6) (r4_3 G r3_4) (r2_1 G r1_2) r0_8)
  · rcases e46 G with r7_9|b7_9
    · exact via9 (renFor 11 0xA8976543210 0xA8976543210 (by decide)) G (path9_5 _ r1_2 r3_4 r5_6 r7_9)
    · rcases e45 G with r7_8|b7_8
      · exact via9 (renFor 11 0xA9876543210 0xA9876543210 (by decide)) G (path9_5 _ r1_2 r3_4 r5_6 r7_8)
      · rcases e7 G with r0_9|b0_9
        · exact via9 (renFor 11 0xA8901234567 0xA8901234567 (by decide)) G (path9_5 _ (r6_5 G r5_6) (r4_3 G r3_4) (r2_1 G r1_2) r0_9)
        · rcases e20 G with r2_6|b2_6
          · rcases e27 G with r3_6|b3_6
            · rcases e10 G with r1_3|b1_3
              · rcases e35 G with r4_9|b4_9
                · rcases e29 G with r3_8|b3_8
                  · exact via9 (renFor 11 0xA7654983210 0xA5498763210 (by decide)) G (path9_5 _ r1_2 r3_8 (r9_4 G r4_9) r5_6)
                  · rcases e21 G with r2_7|b2_7
                    · exact via9 (renFor 11 0xA8945672310 0xA8945672310 (by decide)) G (path9_5 _ r1_3 r2_7 (r6_5 G r5_6) r4_9)
                    · exact (via8 (renFor 11 0xA5467238901 0xA2367984501 (by decide)) G.swap (path8_4 _ b0_9 (b8_3 G b3_8) b2_7)).symm
                · rcases e14 G with r1_7|b1_7
                  · rcases e38 G with r5_7|b5_7
                    · rcases e4 G with r0_6|b0_6
                      · rcases e39 G with r5_8|b5_8
                        · exact via9 (renFor 11 0xA9854326710 0xA9823765410 (by decide)) G (path9_5 _ r1_7 (r6_2 G r2_6) r3_4 r5_8)
                        · rcases e16 G with r1_9|b1_9
                          · exact via9 (renFor 11 0xA8910675432 0xA8945321076 (by decide)) G (path9_5 _ r3_4 r5_7 (r6_0 G r0_6) r1_9)
                          · rcases e5 G with r0_7|b0_7
                            · rcases e43 G with r6_9|b6_9
                              · exact via9 (renFor 11 0xA8967543210 0xA8967543210 (by decide)) G (path9_5 _ r1_2 r3_4 r5_7 r6_9)
                              · rcases e34 G with r4_8|b4_8
                                · exact via9 (renFor 11 0xA9845763210 0xA9854673210 (by decide)) G (path9_5 _ r1_2 r3_6 (r7_5 G r5_7) r4_8)
                                · rcases e15 G with r1_8|b1_8
                                  · exact via9 (renFor 11 0xA9810765432 0xA9854321076 (by decide)) G (path9_5 _ r3_4 r5_6 (r7_0 G r0_7) r1_8)
                                  · rcases e41 G with r5_10|b5_10
                                    · rcases e36 G with r4_10|b4_10
                                      · exact Or.inl (cyc9 0 1 2 3 4 10 5 6 7 rfl (r0_1 G) r1_2 (r2_3 G) r3_4 r4_10 (r10_5 G r5_10) r5_6 (r6_7 G) (r7_0 G r0_7))
                                      · rcases e47 G with r7_10|b7_10
                                        · exact Or.inl (cyc9 0 1 2 3 4 5 10 7 6 rfl (r0_1 G) r1_2 (r2_3 G) r3_4 (r4_5 G) r5_10 (r10_7 G r7_10) (r7_6 G) (r6_0 G r0_6))
                                        · exact Or.inr (cyc8 0 1 8 4 10 7 6 9 rfl (b0_1 G) b1_8 (b8_4 G b4_8) b4_10 (b10_7 G b7_10) (b7_6 G) b6_9 (b9_0 G b0_9))
                                    · rcases e47 G with r7_10|b7_10
                                      · rcases e44 G with r6_10|b6_10
                                        · exact Or.inl (cyc9 0 1 2 3 4 5 6 10 7 rfl (r0_1 G) r1_2 (r2_3 G) r3_4 (r4_5 G) r5_6 r6_10 (r10_7 G r7_10) (r7_0 G r0_7))
                                        · exact Or.inr (cyc8 0 1 8 4 5 10 6 9 rfl (b0_1 G) b1_8 (b8_4 G b4_8) (b4_5 G) b5_10 (b10_6 G b6_10) b6_9 (b9_0 G b0_9))
                                      · exact Or.inr (cyc8 0 1 8 4 5 10 7 9 rfl (b0_1 G) b1_8 (b8_4 G b4_8) (b4_5 G) b5_10 (b10_7 G b7_10) b7_9 (b9_0 G b0_9))
                            · exact (via8 (renFor 11 0xA3267019854 0xA3267109845 (by decide)) G.swap (path8_4 _ b5_8 (b9_1 G b1_9) b0_7)).symm
                      · exact (via8 (renFor 11 0xA3254987601 0xA5432769801 (by decide)) G.swap (path8_4 _ b0_6 b7_8 (b9_4 G b4_9))).symm
                    · exact (via8 (renFor 11 0xA3267549801 0xA3267549801 (by decide)) G.swap (path8_4 _ b0_8 (b9_4 G b4_9) b5_7)).symm
                  · exact (via8 (renFor 11 0xA3267108945 0xA2367019854 (by decide)) G.swap (path8_4 _ b4_9 (b8_0 G b0_8) b1_7)).symm
              · exact (via8 (renFor 11 0xA5467980132 0xA5467981023 (by decide)) G.swap (path8_4 _ (b3_1 G b1_3) b0_8 (b9_7 G b7_9))).symm
            · exact (via8 (renFor 11 0xA5423679801 0xA3245986701 (by decide)) G.swap (path8_4 _ b0_8 (b9_7 G b7_9) (b6_3 G b3_6))).symm
          · exact (via8 (renFor 11 0xA5432679801 0xA3245987601 (by decide)) G.swap (path8_4 _ b0_8 (b9_7 G b7_9) (b6_2 G b2_6))).symm

private theorem path8_3 (r1_2 : G.red 1 2) (r3_4 : G.red 3 4) : Done8 G := by
  rcases e4 G with r0_6|b0_6
  · exact via8 (renFor 11 0xA9876012345 0xA9876012345 (by decide)) G (path8_4 _ (r4_3 G r3_4) (r2_1 G r1_2) r0_6)
  · rcases e38 G with r5_7|b5_7
    · exact via8 (renFor 11 0xA9867543210 0xA9867543210 (by decide)) G (path8_4 _ r1_2 r3_4 r5_7)
    · rcases e15 G with r1_8|b1_8
      · rcases e23 G with r2_9|b2_9
        · exact via8 (renFor 11 0xA7654329810 0xA3298765410 (by decide)) G (path8_4 _ r1_8 (r9_2 G r2_9) r3_4)
        · rcases e27 G with r3_6|b3_6
          · rcases e45 G with r7_8|b7_8
            · exact via8 (renFor 11 0xA5498763210 0xA7654983210 (by decide)) G (path8_4 _ r1_2 r3_6 r7_8)
            · exact (via9 (renFor 11 0xA5432987601 0xA5432987601 (by decide)) G.swap (path9_4 _ b0_6 b7_8 (b9_2 G b2_9))).symm
          · exact (via9 (renFor 11 0xA1089236754 0xA6723104598 (by decide)) G.swap (path9_4 _ b5_7 (b6_3 G b3_6) b2_9)).symm
      · exact (via9 (renFor 11 0xA3298106754 0xA7623109854 (by decide)) G.swap (path9_4 _ b5_7 (b6_0 G b0_6) b1_8)).symm

private theorem path9_3 (r1_2 : G.red 1 2) (r3_4 : G.red 3 4) : Done9 G := by
  rcases e4 G with r0_6|b0_6
  · exact via9 (renFor 11 0xA9876012345 0xA9876012345 (by decide)) G (path9_4 _ (r4_3 G r3_4) (r2_1 G r1_2) r0_6)
  · rcases e38 G with r5_7|b5_7
    · exact via9 (renFor 11 0xA9867543210 0xA9867543210 (by decide)) G (path9_4 _ r1_2 r3_4 r5_7)
    · rcases e6 G with r0_8|b0_8
      · exact via9 (renFor 11 0xA7698012345 0xA7698012345 (by decide)) G (path9_4 _ (r4_3 G r3_4) (r2_1 G r1_2) r0_8)
      · rcases e43 G with r6_9|b6_9
        · rcases e21 G with r2_7|b2_7
          · exact via9 (renFor 11 0xA1089672345 0xA6745012398 (by decide)) G (path9_4 _ (r4_3 G r3_4) r2_7 r6_9)
          · rcases e29 G with r3_8|b3_8
            · exact via9 (renFor 11 0xA5476983210 0xA5476983210 (by decide)) G (path9_4 _ r1_2 r3_8 (r9_6 G r6_9))
            · exact (via8 (renFor 11 0xA5498327601 0xA7632985401 (by decide)) G.swap (path8_4 _ b0_6 (b7_2 G b2_7) b3_8)).symm
        · exact (via8 (renFor 11 0xA3245769801 0xA3254679801 (by decide)) G.swap (path8_4 _ b0_8 (b9_6 G b6_9) (b7_5 G b5_7))).symm

private theorem path8_2 (r1_2 : G.red 1 2) : Done8 G := by
  rcases e2 G with r0_4|b0_4
  · exact via8 (renFor 11 0xA9876540123 0xA9876540123 (by decide)) G (path8_3 _ (r2_1 G r1_2) r0_4)
  · rcases e26 G with r3_5|b3_5
    · exact via8 (renFor 11 0xA9876453210 0xA9876453210 (by decide)) G (path8_3 _ r1_2 r3_5)
    · exact (via9 (renFor 11 0xA9876235401 0xA9876324501 (by decide)) G.swap (path9_3 _ b0_4 (b5_3 G b3_5))).symm

private theorem path9_2 (r1_2 : G.red 1 2) : Done9 G := by
  rcases e2 G with r0_4|b0_4
  · exact via9 (renFor 11 0xA9876540123 0xA9876540123 (by decide)) G (path9_3 _ (r2_1 G r1_2) r0_4)
  · rcases e26 G with r3_5|b3_5
    · exact via9 (renFor 11 0xA9876453210 0xA9876453210 (by decide)) G (path9_3 _ r1_2 r3_5)
    · exact (via8 (renFor 11 0xA9876235401 0xA9876324501 (by decide)) G.swap (path8_3 _ b0_4 (b5_3 G b3_5))).symm

theorem seed89 : Has 11 8 G.red ∨ Has 11 9 G.blue := by
  rcases e9 G with h|h
  · exact path8_2 G h
  · exact (path9_2 G.swap h).symm

end WildCycles.Nine
