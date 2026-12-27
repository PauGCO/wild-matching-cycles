import OffsetPerm
import WMSmall
set_option autoImplicit false
set_option maxHeartbeats 80000000
set_option maxRecDepth 8192
namespace WildCycles
namespace Small88
open WildCycles.Offset (PairMap renFor)

/- A chain of k matched pairs has k-1 red links alternating with wild edges.
   For each k we fix a single representative of this chain. Within the case
   split each leaf gives a cycle or moves to a longer chain by relabeling.
   For equal cycle sizes either color can supply the longer chain. -/
variable (G : Game 10)
private def Goal (G : Game 10) := Has 10 8 G.red ∨ Has 10 8 G.blue

private theorem back (u : PairMap 10) (G : Game 10) (h : Goal (u.game G)) : Goal G :=
  u.pull G h

private theorem matched (i j : Nat) (h : i < 10 ∧ j < 10 ∧ i / 2 = j / 2 ∧ i ≠ j) :
    G.red i j ∧ G.blue i j := G.pair h.1 h.2.1 h.2.2

private theorem covers (i j : Nat) (h : i < 10 ∧ j < 10 ∧ i ≠ j) :
    G.red i j ∨ G.blue i j := G.cover i j h.1 h.2.1 h.2.2

private theorem chain5 (r0_2 : G.red 0 2) (r1_5 : G.red 1 5) (r4_6 : G.red 4 6) (r3_8 : G.red 3 8) : Goal G := by
  rcases covers G 6 8 (by decide) with r6_8|b6_8
  · exact Or.inl (cyc8 0 1 5 4 6 8 3 2 (by decide) (matched G 0 1 (by decide)).1 r1_5 (matched G 5 4 (by decide)).1 r4_6 r6_8 (G.rsymm _ _ r3_8) (matched G 3 2 (by decide)).1 (G.rsymm _ _ r0_2))
  · rcases covers G 3 7 (by decide) with r3_7|b3_7
    · exact Or.inl (cyc8 0 1 5 4 6 7 3 2 (by decide) (matched G 0 1 (by decide)).1 r1_5 (matched G 5 4 (by decide)).1 r4_6 (matched G 6 7 (by decide)).1 (G.rsymm _ _ r3_7) (matched G 3 2 (by decide)).1 (G.rsymm _ _ r0_2))
    · rcases covers G 4 9 (by decide) with r4_9|b4_9
      · exact Or.inl (cyc8 0 1 5 4 9 8 3 2 (by decide) (matched G 0 1 (by decide)).1 r1_5 (matched G 5 4 (by decide)).1 r4_9 (matched G 9 8 (by decide)).1 (G.rsymm _ _ r3_8) (matched G 3 2 (by decide)).1 (G.rsymm _ _ r0_2))
      · rcases covers G 2 5 (by decide) with r2_5|b2_5
        · rcases covers G 7 9 (by decide) with r7_9|b7_9
          · exact Or.inl (cyc8 2 3 8 9 7 6 4 5 (by decide) (matched G 2 3 (by decide)).1 r3_8 (matched G 8 9 (by decide)).1 (G.rsymm _ _ r7_9) (matched G 7 6 (by decide)).1 (G.rsymm _ _ r4_6) (matched G 4 5 (by decide)).1 (G.rsymm _ _ r2_5))
          · rcases covers G 0 6 (by decide) with r0_6|b0_6
            · rcases covers G 1 8 (by decide) with r1_8|b1_8
              · exact Or.inl (cyc8 0 1 8 3 2 5 4 6 (by decide) (matched G 0 1 (by decide)).1 r1_8 (G.rsymm _ _ r3_8) (matched G 3 2 (by decide)).1 r2_5 (matched G 5 4 (by decide)).1 r4_6 (G.rsymm _ _ r0_6))
              · rcases covers G 0 9 (by decide) with r0_9|b0_9
                · exact Or.inl (cyc8 0 6 4 5 2 3 8 9 (by decide) r0_6 (G.rsymm _ _ r4_6) (matched G 4 5 (by decide)).1 (G.rsymm _ _ r2_5) (matched G 2 3 (by decide)).1 r3_8 (matched G 8 9 (by decide)).1 (G.rsymm _ _ r0_9))
                · rcases covers G 3 4 (by decide) with r3_4|b3_4
                  · rcases covers G 2 9 (by decide) with r2_9|b2_9
                    · exact Or.inl (cyc8 0 1 5 4 3 8 9 2 (by decide) (matched G 0 1 (by decide)).1 r1_5 (matched G 5 4 (by decide)).1 (G.rsymm _ _ r3_4) r3_8 (matched G 8 9 (by decide)).1 (G.rsymm _ _ r2_9) (G.rsymm _ _ r0_2))
                    · exact Or.inr (cyc8 0 1 8 6 7 3 2 9 (by decide) (matched G 0 1 (by decide)).2 b1_8 (G.bsymm _ _ b6_8) (matched G 6 7 (by decide)).2 (G.bsymm _ _ b3_7) (matched G 3 2 (by decide)).2 b2_9 (G.bsymm _ _ b0_9))
                  · exact Or.inr (cyc8 0 1 8 6 7 3 4 9 (by decide) (matched G 0 1 (by decide)).2 b1_8 (G.bsymm _ _ b6_8) (matched G 6 7 (by decide)).2 (G.bsymm _ _ b3_7) b3_4 b4_9 (G.bsymm _ _ b0_9))
            · rcases covers G 1 2 (by decide) with r1_2|b1_2
              · rcases covers G 7 8 (by decide) with r7_8|b7_8
                · exact Or.inl (cyc8 1 2 3 8 7 6 4 5 (by decide) r1_2 (matched G 2 3 (by decide)).1 r3_8 (G.rsymm _ _ r7_8) (matched G 7 6 (by decide)).1 (G.rsymm _ _ r4_6) (matched G 4 5 (by decide)).1 (G.rsymm _ _ r1_5))
                · rcases covers G 1 7 (by decide) with r1_7|b1_7
                  · rcases covers G 3 5 (by decide) with r3_5|b3_5
                    · exact Or.inl (cyc8 0 1 7 6 4 5 3 2 (by decide) (matched G 0 1 (by decide)).1 r1_7 (matched G 7 6 (by decide)).1 (G.rsymm _ _ r4_6) (matched G 4 5 (by decide)).1 (G.rsymm _ _ r3_5) (matched G 3 2 (by decide)).1 (G.rsymm _ _ r0_2))
                    · rcases covers G 0 3 (by decide) with r0_3|b0_3
                      · exact Or.inl (cyc8 0 1 7 6 4 5 2 3 (by decide) (matched G 0 1 (by decide)).1 r1_7 (matched G 7 6 (by decide)).1 (G.rsymm _ _ r4_6) (matched G 4 5 (by decide)).1 (G.rsymm _ _ r2_5) (matched G 2 3 (by decide)).1 (G.rsymm _ _ r0_3))
                      · exact Or.inr (cyc8 0 3 5 4 9 8 7 6 (by decide) b0_3 b3_5 (matched G 5 4 (by decide)).2 b4_9 (matched G 9 8 (by decide)).2 (G.bsymm _ _ b7_8) (matched G 7 6 (by decide)).2 (G.bsymm _ _ b0_6))
                  · rcases covers G 3 4 (by decide) with r3_4|b3_4
                    · rcases covers G 2 9 (by decide) with r2_9|b2_9
                      · exact Or.inl (cyc8 0 1 5 4 3 8 9 2 (by decide) (matched G 0 1 (by decide)).1 r1_5 (matched G 5 4 (by decide)).1 (G.rsymm _ _ r3_4) r3_8 (matched G 8 9 (by decide)).1 (G.rsymm _ _ r2_9) (G.rsymm _ _ r0_2))
                      · exact Or.inr (cyc8 0 1 7 3 2 9 8 6 (by decide) (matched G 0 1 (by decide)).2 b1_7 (G.bsymm _ _ b3_7) (matched G 3 2 (by decide)).2 b2_9 (matched G 9 8 (by decide)).2 (G.bsymm _ _ b6_8) (G.bsymm _ _ b0_6))
                    · exact Or.inr (cyc8 0 1 7 3 4 9 8 6 (by decide) (matched G 0 1 (by decide)).2 b1_7 (G.bsymm _ _ b3_7) b3_4 b4_9 (matched G 9 8 (by decide)).2 (G.bsymm _ _ b6_8) (G.bsymm _ _ b0_6))
              · exact Or.inr (cyc8 0 1 2 3 7 9 8 6 (by decide) (matched G 0 1 (by decide)).2 b1_2 (matched G 2 3 (by decide)).2 b3_7 b7_9 (matched G 9 8 (by decide)).2 (G.bsymm _ _ b6_8) (G.bsymm _ _ b0_6))
        · exact Or.inr (cyc8 2 3 7 6 8 9 4 5 (by decide) (matched G 2 3 (by decide)).2 b3_7 (matched G 7 6 (by decide)).2 b6_8 (matched G 8 9 (by decide)).2 (G.bsymm _ _ b4_9) (matched G 4 5 (by decide)).2 (G.bsymm _ _ b2_5))

private theorem chain4 (r0_2 : G.red 0 2) (r1_5 : G.red 1 5) (r4_6 : G.red 4 6) : Goal G := by
  rcases covers G 3 7 (by decide) with r3_7|b3_7
  · exact Or.inl (cyc8 0 1 5 4 6 7 3 2 (by decide) (matched G 0 1 (by decide)).1 r1_5 (matched G 5 4 (by decide)).1 r4_6 (matched G 6 7 (by decide)).1 (G.rsymm _ _ r3_7) (matched G 3 2 (by decide)).1 (G.rsymm _ _ r0_2))
  · rcases covers G 3 8 (by decide) with r3_8|b3_8
    · exact back (renFor 10 0x7698234501 0x7698234501 (by decide)) G (chain5 _ r1_5 r0_2 r3_8 r4_6)
    · rcases covers G 7 9 (by decide) with r7_9|b7_9
      · exact back (renFor 10 0x3289670145 0x6745019823 (by decide)) G (chain5 _ (G.rsymm _ _ r1_5) r4_6 r7_9 r0_2)
      · rcases covers G 3 9 (by decide) with r3_9|b3_9
        · exact back (renFor 10 0x7689234501 0x6798234501 (by decide)) G (chain5 _ r1_5 r0_2 r3_9 r4_6)
        · rcases covers G 7 8 (by decide) with r7_8|b7_8
          · exact back (renFor 10 0x3298670145 0x7645019823 (by decide)) G (chain5 _ (G.rsymm _ _ r1_5) r4_6 r7_8 r0_2)
          · rcases covers G 1 8 (by decide) with r1_8|b1_8
            · rcases covers G 5 9 (by decide) with r5_9|b5_9
              · exact back (renFor 10 0x3276540198 0x1076549823 (by decide)) G (chain5 _ (G.rsymm _ _ r1_8) (G.rsymm _ _ r5_9) r4_6 r0_2)
              · rcases covers G 3 5 (by decide) with r3_5|b3_5
                · exact back (renFor 10 0x7698014523 0x7698230145 (by decide)) G (chain5 _ r3_5 (G.rsymm _ _ r0_2) r1_8 r4_6)
                · rcases covers G 0 7 (by decide) with r0_7|b0_7
                  · rcases covers G 0 9 (by decide) with r0_9|b0_9
                    · exact Or.inl (cyc8 0 7 6 4 5 1 8 9 (by decide) r0_7 (matched G 7 6 (by decide)).1 (G.rsymm _ _ r4_6) (matched G 4 5 (by decide)).1 (G.rsymm _ _ r1_5) r1_8 (matched G 8 9 (by decide)).1 (G.rsymm _ _ r0_9))
                    · rcases covers G 2 5 (by decide) with r2_5|b2_5
                      · exact back (renFor 10 0x3298015476 0x7610329845 (by decide)) G (chain5 _ (G.rsymm _ _ r4_6) (G.rsymm _ _ r0_7) r1_8 (G.rsymm _ _ r2_5))
                      · rcases covers G 1 3 (by decide) with r1_3|b1_3
                        · exact Or.inl (cyc8 0 2 3 1 5 4 6 7 (by decide) r0_2 (matched G 2 3 (by decide)).1 (G.rsymm _ _ r1_3) r1_5 (matched G 5 4 (by decide)).1 r4_6 (matched G 6 7 (by decide)).1 (G.rsymm _ _ r0_7))
                        · exact (back (renFor 10 0x4567982301 0x5467892301 (by decide)) G.swap (chain5 _ b1_3 b0_9 (G.bsymm _ _ b7_8) b2_5)).symm
                  · rcases covers G 2 6 (by decide) with r2_6|b2_6
                    · rcases covers G 0 9 (by decide) with r0_9|b0_9
                      · exact Or.inl (cyc8 0 2 6 4 5 1 8 9 (by decide) r0_2 r2_6 (G.rsymm _ _ r4_6) (matched G 4 5 (by decide)).1 (G.rsymm _ _ r1_5) r1_8 (matched G 8 9 (by decide)).1 (G.rsymm _ _ r0_9))
                      · rcases covers G 2 4 (by decide) with r2_4|b2_4
                        · rcases covers G 0 8 (by decide) with r0_8|b0_8
                          · rcases covers G 1 9 (by decide) with r1_9|b1_9
                            · exact Or.inl (cyc8 0 2 6 4 5 1 9 8 (by decide) r0_2 r2_6 (G.rsymm _ _ r4_6) (matched G 4 5 (by decide)).1 (G.rsymm _ _ r1_5) r1_9 (matched G 9 8 (by decide)).1 (G.rsymm _ _ r0_8))
                            · rcases covers G 3 4 (by decide) with r3_4|b3_4
                              · exact back (renFor 10 0x7698102354 0x7698102354 (by decide)) G (chain5 _ (G.rsymm _ _ r3_4) (G.rsymm _ _ r1_5) r0_8 r2_6)
                              · exact Or.inr (cyc8 0 1 9 5 4 3 8 7 (by decide) (matched G 0 1 (by decide)).2 b1_9 (G.bsymm _ _ b5_9) (matched G 5 4 (by decide)).2 (G.bsymm _ _ b3_4) b3_8 (G.bsymm _ _ b7_8) (G.bsymm _ _ b0_7))
                          · rcases covers G 6 9 (by decide) with r6_9|b6_9
                            · rcases covers G 0 4 (by decide) with r0_4|b0_4
                              · exact Or.inl (cyc8 0 2 6 9 8 1 5 4 (by decide) r0_2 r2_6 r6_9 (matched G 9 8 (by decide)).1 (G.rsymm _ _ r1_8) r1_5 (matched G 5 4 (by decide)).1 (G.rsymm _ _ r0_4))
                              · rcases covers G 0 6 (by decide) with r0_6|b0_6
                                · exact Or.inl (cyc8 0 2 4 5 1 8 9 6 (by decide) r0_2 r2_4 (matched G 4 5 (by decide)).1 (G.rsymm _ _ r1_5) r1_8 (matched G 8 9 (by decide)).1 (G.rsymm _ _ r6_9) (G.rsymm _ _ r0_6))
                                · exact Or.inr (cyc8 0 4 5 3 8 9 7 6 (by decide) b0_4 (matched G 4 5 (by decide)).2 (G.bsymm _ _ b3_5) b3_8 (matched G 8 9 (by decide)).2 (G.bsymm _ _ b7_9) (matched G 7 6 (by decide)).2 (G.bsymm _ _ b0_6))
                            · rcases covers G 4 9 (by decide) with r4_9|b4_9
                              · rcases covers G 2 7 (by decide) with r2_7|b2_7
                                · exact Or.inl (cyc8 0 1 8 9 4 6 7 2 (by decide) (matched G 0 1 (by decide)).1 r1_8 (matched G 8 9 (by decide)).1 (G.rsymm _ _ r4_9) r4_6 (matched G 6 7 (by decide)).1 (G.rsymm _ _ r2_7) (G.rsymm _ _ r0_2))
                                · exact (back (renFor 10 0x1045238976 0x2310674598 (by decide)) G.swap (chain5 _ b6_9 (G.bsymm _ _ b2_7) b3_5 (G.bsymm _ _ b0_8))).symm
                              · exact Or.inr (cyc8 0 7 6 9 4 5 3 8 (by decide) b0_7 (matched G 7 6 (by decide)).2 b6_9 (G.bsymm _ _ b4_9) (matched G 4 5 (by decide)).2 (G.bsymm _ _ b3_5) b3_8 (G.bsymm _ _ b0_8))
                        · exact Or.inr (cyc8 0 7 8 3 2 4 5 9 (by decide) b0_7 b7_8 (G.bsymm _ _ b3_8) (matched G 3 2 (by decide)).2 b2_4 (matched G 4 5 (by decide)).2 b5_9 (G.bsymm _ _ b0_9))
                    · exact (back (renFor 10 0x1045897632 0x4532671098 (by decide)) G.swap (chain5 _ b2_6 b3_8 (G.bsymm _ _ b5_9) (G.bsymm _ _ b0_7))).symm
            · rcases covers G 4 9 (by decide) with r4_9|b4_9
              · rcases covers G 3 6 (by decide) with r3_6|b3_6
                · exact back (renFor 10 0x7689543210 0x6798543210 (by decide)) G (chain5 _ r0_2 r1_5 r4_9 r3_6)
                · rcases covers G 6 8 (by decide) with r6_8|b6_8
                  · exact back (renFor 10 0x3276980145 0x5476019823 (by decide)) G (chain5 _ (G.rsymm _ _ r1_5) r4_9 (G.rsymm _ _ r6_8) r0_2)
                  · rcases covers G 2 5 (by decide) with r2_5|b2_5
                    · rcases covers G 2 4 (by decide) with r2_4|b2_4
                      · rcases covers G 0 4 (by decide) with r0_4|b0_4
                        · rcases covers G 5 7 (by decide) with r5_7|b5_7
                          · rcases covers G 2 9 (by decide) with r2_9|b2_9
                            · exact Or.inl (cyc8 0 1 5 7 6 4 9 2 (by decide) (matched G 0 1 (by decide)).1 r1_5 r5_7 (matched G 7 6 (by decide)).1 (G.rsymm _ _ r4_6) r4_9 (G.rsymm _ _ r2_9) (G.rsymm _ _ r0_2))
                            · rcases covers G 0 3 (by decide) with r0_3|b0_3
                              · exact Or.inl (cyc8 0 1 5 7 6 4 2 3 (by decide) (matched G 0 1 (by decide)).1 r1_5 r5_7 (matched G 7 6 (by decide)).1 (G.rsymm _ _ r4_6) (G.rsymm _ _ r2_4) (matched G 2 3 (by decide)).1 (G.rsymm _ _ r0_3))
                              · exact Or.inr (cyc8 0 1 8 6 7 9 2 3 (by decide) (matched G 0 1 (by decide)).2 b1_8 (G.bsymm _ _ b6_8) (matched G 6 7 (by decide)).2 b7_9 (G.bsymm _ _ b2_9) (matched G 2 3 (by decide)).2 (G.bsymm _ _ b0_3))
                          · rcases covers G 2 6 (by decide) with r2_6|b2_6
                            · rcases covers G 0 3 (by decide) with r0_3|b0_3
                              · exact back (renFor 10 0x7689542310 0x6798542310 (by decide)) G (chain5 _ r0_3 r1_5 r4_9 r2_6)
                              · rcases covers G 6 9 (by decide) with r6_9|b6_9
                                · rcases covers G 4 8 (by decide) with r4_8|b4_8
                                  · exact Or.inl (cyc8 0 1 5 2 6 9 8 4 (by decide) (matched G 0 1 (by decide)).1 r1_5 (G.rsymm _ _ r2_5) r2_6 r6_9 (matched G 9 8 (by decide)).1 (G.rsymm _ _ r4_8) (G.rsymm _ _ r0_4))
                                  · exact Or.inr (cyc8 0 1 8 4 5 7 6 3 (by decide) (matched G 0 1 (by decide)).2 b1_8 (G.bsymm _ _ b4_8) (matched G 4 5 (by decide)).2 b5_7 (matched G 7 6 (by decide)).2 (G.bsymm _ _ b3_6) (G.bsymm _ _ b0_3))
                                · exact (back (renFor 10 0x2345670198 0x1045678923 (by decide)) G.swap (chain5 _ (G.bsymm _ _ b1_8) (G.bsymm _ _ b6_9) (G.bsymm _ _ b5_7) b0_3)).symm
                            · exact (back (renFor 10 0x145678923 0x2345670189 (by decide)) G.swap (chain5 _ b3_9 b2_6 (G.bsymm _ _ b5_7) (G.bsymm _ _ b1_8))).symm
                        · exact (back (renFor 10 0x2354106789 0x123768954 (by decide)) G.swap (chain5 _ (G.bsymm _ _ b7_9) (G.bsymm _ _ b1_8) b0_4 (G.bsymm _ _ b3_6))).symm
                      · exact (back (renFor 10 0x154328967 0x2301765489 (by decide)) G.swap (chain5 _ b7_9 (G.bsymm _ _ b3_6) b2_4 (G.bsymm _ _ b1_8))).symm
                    · exact (back (renFor 10 0x145328967 0x2301675489 (by decide)) G.swap (chain5 _ b7_9 (G.bsymm _ _ b3_6) b2_5 (G.bsymm _ _ b1_8))).symm
              · rcases covers G 2 5 (by decide) with r2_5|b2_5
                · rcases covers G 5 6 (by decide) with r5_6|b5_6
                  · rcases covers G 4 8 (by decide) with r4_8|b4_8
                    · rcases covers G 3 6 (by decide) with r3_6|b3_6
                      · exact back (renFor 10 0x7698543210 0x7698543210 (by decide)) G (chain5 _ r0_2 r1_5 r4_8 r3_6)
                      · rcases covers G 0 7 (by decide) with r0_7|b0_7
                        · rcases covers G 1 2 (by decide) with r1_2|b1_2
                          · exact back (renFor 10 0x3298541067 0x7601549832 (by decide)) G (chain5 _ (G.rsymm _ _ r0_7) (G.rsymm _ _ r5_6) r4_8 r1_2)
                          · exact (back (renFor 10 0x154892376 0x4510762389 (by decide)) G.swap (chain5 _ (G.bsymm _ _ b3_6) b7_8 (G.bsymm _ _ b4_9) (G.bsymm _ _ b1_2))).symm
                        · exact (back (renFor 10 0x2354896710 0x4523768910 (by decide)) G.swap (chain5 _ b0_7 b1_8 (G.bsymm _ _ b4_9) (G.bsymm _ _ b3_6))).symm
                    · rcases covers G 1 9 (by decide) with r1_9|b1_9
                      · rcases covers G 3 5 (by decide) with r3_5|b3_5
                        · exact back (renFor 10 0x7689014523 0x6798230145 (by decide)) G (chain5 _ r3_5 (G.rsymm _ _ r0_2) r1_9 r4_6)
                        · rcases covers G 0 3 (by decide) with r0_3|b0_3
                          · exact back (renFor 10 0x7689014532 0x6798231045 (by decide)) G (chain5 _ r2_5 (G.rsymm _ _ r0_3) r1_9 r4_6)
                          · exact Or.inr (cyc8 0 1 8 7 9 4 5 3 (by decide) (matched G 0 1 (by decide)).2 b1_8 (G.bsymm _ _ b7_8) b7_9 (G.bsymm _ _ b4_9) (matched G 4 5 (by decide)).2 (G.bsymm _ _ b3_5) (G.bsymm _ _ b0_3))
                      · rcases covers G 3 4 (by decide) with r3_4|b3_4
                        · rcases covers G 5 7 (by decide) with r5_7|b5_7
                          · exact Or.inl (cyc8 0 1 5 7 6 4 3 2 (by decide) (matched G 0 1 (by decide)).1 r1_5 r5_7 (matched G 7 6 (by decide)).1 (G.rsymm _ _ r4_6) (G.rsymm _ _ r3_4) (matched G 3 2 (by decide)).1 (G.rsymm _ _ r0_2))
                          · rcases covers G 0 7 (by decide) with r0_7|b0_7
                            · exact Or.inl (cyc8 0 1 5 2 3 4 6 7 (by decide) (matched G 0 1 (by decide)).1 r1_5 (G.rsymm _ _ r2_5) (matched G 2 3 (by decide)).1 r3_4 r4_6 (matched G 6 7 (by decide)).1 (G.rsymm _ _ r0_7))
                            · exact Or.inr (cyc8 0 1 8 3 9 4 5 7 (by decide) (matched G 0 1 (by decide)).2 b1_8 (G.bsymm _ _ b3_8) b3_9 (G.bsymm _ _ b4_9) (matched G 4 5 (by decide)).2 b5_7 (G.bsymm _ _ b0_7))
                        · rcases covers G 2 6 (by decide) with r2_6|b2_6
                          · rcases covers G 0 8 (by decide) with r0_8|b0_8
                            · rcases covers G 2 7 (by decide) with r2_7|b2_7
                              · exact back (renFor 10 0x3298107654 0x7632109854 (by decide)) G (chain5 _ r4_6 (G.rsymm _ _ r1_5) r0_8 (G.rsymm _ _ r2_7))
                              · rcases covers G 2 9 (by decide) with r2_9|b2_9
                                · exact Or.inl (cyc8 0 1 5 4 6 2 9 8 (by decide) (matched G 0 1 (by decide)).1 r1_5 (matched G 5 4 (by decide)).1 r4_6 (G.rsymm _ _ r2_6) r2_9 (matched G 9 8 (by decide)).1 (G.rsymm _ _ r0_8))
                                · rcases covers G 1 7 (by decide) with r1_7|b1_7
                                  · exact back (renFor 10 0x3298105476 0x7610329854 (by decide)) G (chain5 _ (G.rsymm _ _ r4_6) (G.rsymm _ _ r1_7) r0_8 (G.rsymm _ _ r2_5))
                                  · rcases covers G 1 3 (by decide) with r1_3|b1_3
                                    · exact back (renFor 10 0x7698104532 0x7698231054 (by decide)) G (chain5 _ r2_5 (G.rsymm _ _ r1_3) r0_8 r4_6)
                                    · rcases covers G 6 9 (by decide) with r6_9|b6_9
                                      · rcases covers G 0 3 (by decide) with r0_3|b0_3
                                        · exact Or.inl (cyc8 0 3 2 5 4 6 9 8 (by decide) r0_3 (matched G 3 2 (by decide)).1 r2_5 (matched G 5 4 (by decide)).1 r4_6 r6_9 (matched G 9 8 (by decide)).1 (G.rsymm _ _ r0_8))
                                        · exact Or.inr (cyc8 0 1 7 2 9 8 4 3 (by decide) (matched G 0 1 (by decide)).2 b1_7 (G.bsymm _ _ b2_7) b2_9 (matched G 9 8 (by decide)).2 (G.bsymm _ _ b4_8) (G.bsymm _ _ b3_4) (G.bsymm _ _ b0_3))
                                      · exact Or.inr (cyc8 1 3 2 7 6 9 4 8 (by decide) b1_3 (matched G 3 2 (by decide)).2 b2_7 (matched G 7 6 (by decide)).2 b6_9 (G.bsymm _ _ b4_9) b4_8 (G.bsymm _ _ b1_8))
                            · rcases covers G 6 8 (by decide) with r6_8|b6_8
                              · rcases covers G 2 9 (by decide) with r2_9|b2_9
                                · exact Or.inl (cyc8 0 1 5 4 6 8 9 2 (by decide) (matched G 0 1 (by decide)).1 r1_5 (matched G 5 4 (by decide)).1 r4_6 r6_8 (matched G 8 9 (by decide)).1 (G.rsymm _ _ r2_9) (G.rsymm _ _ r0_2))
                                · rcases covers G 4 7 (by decide) with r4_7|b4_7
                                  · exact back (renFor 10 0x3298760145 0x7654019823 (by decide)) G (chain5 _ (G.rsymm _ _ r1_5) r4_7 r6_8 r0_2)
                                  · exact Or.inr (cyc8 0 1 9 2 3 4 7 8 (by decide) (matched G 0 1 (by decide)).2 b1_9 (G.bsymm _ _ b2_9) (matched G 2 3 (by decide)).2 b3_4 b4_7 b7_8 (G.bsymm _ _ b0_8))
                              · exact Or.inr (cyc8 0 1 9 4 3 7 6 8 (by decide) (matched G 0 1 (by decide)).2 b1_9 (G.bsymm _ _ b4_9) (G.bsymm _ _ b3_4) b3_7 (matched G 7 6 (by decide)).2 b6_8 (G.bsymm _ _ b0_8))
                          · exact Or.inr (cyc8 1 8 4 3 2 6 7 9 (by decide) b1_8 (G.bsymm _ _ b4_8) (G.bsymm _ _ b3_4) (matched G 3 2 (by decide)).2 b2_6 (matched G 6 7 (by decide)).2 b7_9 (G.bsymm _ _ b1_9))
                  · exact (back (renFor 10 0x123678954 0x2345106789 (by decide)) G.swap (chain5 _ b4_9 b5_6 (G.bsymm _ _ b3_7) (G.bsymm _ _ b1_8))).symm
                · exact (back (renFor 10 0x167238954 0x2367104589 (by decide)) G.swap (chain5 _ b4_9 (G.bsymm _ _ b2_5) b3_7 (G.bsymm _ _ b1_8))).symm

private theorem chain3 (r0_2 : G.red 0 2) (r1_5 : G.red 1 5) : Goal G := by
  rcases covers G 3 6 (by decide) with r3_6|b3_6
  · exact back (renFor 10 0x9876234501 0x9876234501 (by decide)) G (chain4 _ r1_5 r0_2 r3_6)
  · rcases covers G 4 7 (by decide) with r4_7|b4_7
    · exact back (renFor 10 0x9867543210 0x9867543210 (by decide)) G (chain4 _ r0_2 r1_5 r4_7)
    · rcases covers G 2 8 (by decide) with r2_8|b2_8
      · rcases covers G 5 9 (by decide) with r5_9|b5_9
        · rcases covers G 0 9 (by decide) with r0_9|b0_9
          · exact back (renFor 10 0x7645013298 0x1098673245 (by decide)) G (chain4 _ (G.rsymm _ _ r2_8) (G.rsymm _ _ r0_9) r1_5)
          · rcases covers G 1 6 (by decide) with r1_6|b1_6
            · rcases covers G 7 8 (by decide) with r7_8|b7_8
              · exact back (renFor 10 0x3245890176 0x4510679823 (by decide)) G (chain4 _ (G.rsymm _ _ r1_6) r7_8 (G.rsymm _ _ r5_9))
              · exact (back (renFor 10 0x5423761089 0x154986732 (by decide)) G.swap (chain4 _ (G.bsymm _ _ b0_9) (G.bsymm _ _ b7_8) (G.bsymm _ _ b3_6))).symm
            · exact (back (renFor 10 0x3289105467 0x6701329854 (by decide)) G.swap (chain4 _ (G.bsymm _ _ b4_7) (G.bsymm _ _ b1_6) b0_9)).symm
        · exact (back (renFor 10 0x1089452376 0x6710452398 (by decide)) G.swap (chain4 _ (G.bsymm _ _ b3_6) (G.bsymm _ _ b4_7) b5_9)).symm
      · exact (back (renFor 10 0x1098325467 0x7601325498 (by decide)) G.swap (chain4 _ (G.bsymm _ _ b4_7) (G.bsymm _ _ b3_6) b2_8)).symm

private theorem chain2 (r0_2 : G.red 0 2) : Goal G := by
  rcases covers G 1 4 (by decide) with r1_4|b1_4
  · exact back (renFor 10 0x9876453210 0x9876453210 (by decide)) G (chain3 _ r0_2 r1_4)
  · rcases covers G 3 5 (by decide) with r3_5|b3_5
    · exact back (renFor 10 0x9876541032 0x9876541032 (by decide)) G (chain3 _ (G.rsymm _ _ r0_2) r3_5)
    · exact (back (renFor 10 0x9876320154 0x9876105423 (by decide)) G.swap (chain3 _ (G.bsymm _ _ b1_4) (G.bsymm _ _ b3_5))).symm

end Small88

theorem eight_eight : Exact 8 8 10 := by
  apply exact_of_upper (by decide) (by decide)
  intro G
  rcases G.cover 0 2 (by decide) (by decide) (by decide) with red|blue
  · exact Small88.chain2 G red
  · exact (Small88.chain2 G.swap blue).symm
end WildCycles
