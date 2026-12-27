import OffsetPerm
set_option autoImplicit false
set_option maxHeartbeats 80000000
set_option maxRecDepth 8192
namespace WildCycles
namespace Small77
open WildCycles.Offset (PairMap renFor)

/- A chain of k matched pairs has k-1 red links alternating with wild edges.
   For each k we fix a single representative of this chain. Within the case
   split each leaf gives a cycle or moves to a longer chain by relabeling.
   For equal cycle sizes either color can supply the longer chain. -/
variable (G : Game 9)
private def Goal (G : Game 9) := Has 9 7 G.red ∨ Has 9 7 G.blue

private theorem back (u : PairMap 9) (G : Game 9) (h : Goal (u.game G)) : Goal G :=
  u.pull G h

private theorem matched (i j : Nat) (h : i < 9 ∧ j < 9 ∧ i / 2 = j / 2 ∧ i ≠ j) :
    G.red i j ∧ G.blue i j := G.pair h.1 h.2.1 h.2.2

private theorem covers (i j : Nat) (h : i < 9 ∧ j < 9 ∧ i ≠ j) :
    G.red i j ∨ G.blue i j := G.cover i j h.1 h.2.1 h.2.2

private theorem chain4 (r0_2 : G.red 0 2) (r1_5 : G.red 1 5) (r4_6 : G.red 4 6) : Goal G := by
  rcases covers G 2 7 (by decide) with r2_7|b2_7
  · exact Or.inl (cyc7 0 1 5 4 6 7 2 (by decide) (matched G 0 1 (by decide)).1 r1_5 (matched G 5 4 (by decide)).1 r4_6 (matched G 6 7 (by decide)).1 (G.rsymm _ _ r2_7) (G.rsymm _ _ r0_2))
  · rcases covers G 3 6 (by decide) with r3_6|b3_6
    · exact Or.inl (cyc7 0 1 5 4 6 3 2 (by decide) (matched G 0 1 (by decide)).1 r1_5 (matched G 5 4 (by decide)).1 r4_6 (G.rsymm _ _ r3_6) (matched G 3 2 (by decide)).1 (G.rsymm _ _ r0_2))
    · rcases covers G 0 8 (by decide) with r0_8|b0_8
      · rcases covers G 7 8 (by decide) with r7_8|b7_8
        · exact Or.inl (cyc7 0 1 5 4 6 7 8 (by decide) (matched G 0 1 (by decide)).1 r1_5 (matched G 5 4 (by decide)).1 r4_6 (matched G 6 7 (by decide)).1 r7_8 (G.rsymm _ _ r0_8))
        · rcases covers G 4 8 (by decide) with r4_8|b4_8
          · rcases covers G 1 3 (by decide) with r1_3|b1_3
            · exact Or.inl (cyc7 0 2 3 1 5 4 8 (by decide) r0_2 (matched G 2 3 (by decide)).1 (G.rsymm _ _ r1_3) r1_5 (matched G 5 4 (by decide)).1 r4_8 (G.rsymm _ _ r0_8))
            · rcases covers G 5 7 (by decide) with r5_7|b5_7
              · exact Or.inl (cyc7 0 1 5 7 6 4 8 (by decide) (matched G 0 1 (by decide)).1 r1_5 r5_7 (matched G 7 6 (by decide)).1 (G.rsymm _ _ r4_6) r4_8 (G.rsymm _ _ r0_8))
              · rcases covers G 3 8 (by decide) with r3_8|b3_8
                · exact Or.inl (cyc7 0 1 5 4 8 3 2 (by decide) (matched G 0 1 (by decide)).1 r1_5 (matched G 5 4 (by decide)).1 r4_8 (G.rsymm _ _ r3_8) (matched G 3 2 (by decide)).1 (G.rsymm _ _ r0_2))
                · rcases covers G 2 6 (by decide) with r2_6|b2_6
                  · rcases covers G 1 8 (by decide) with r1_8|b1_8
                    · exact Or.inl (cyc7 0 2 6 4 5 1 8 (by decide) r0_2 r2_6 (G.rsymm _ _ r4_6) (matched G 4 5 (by decide)).1 (G.rsymm _ _ r1_5) r1_8 (G.rsymm _ _ r0_8))
                    · rcases covers G 5 8 (by decide) with r5_8|b5_8
                      · exact Or.inl (cyc7 0 1 5 8 4 6 2 (by decide) (matched G 0 1 (by decide)).1 r1_5 r5_8 (G.rsymm _ _ r4_8) r4_6 (G.rsymm _ _ r2_6) (G.rsymm _ _ r0_2))
                      · rcases covers G 0 3 (by decide) with r0_3|b0_3
                        · exact Or.inl (cyc7 0 1 5 4 6 2 3 (by decide) (matched G 0 1 (by decide)).1 r1_5 (matched G 5 4 (by decide)).1 r4_6 (G.rsymm _ _ r2_6) (matched G 2 3 (by decide)).1 (G.rsymm _ _ r0_3))
                        · exact Or.inr (cyc7 0 1 8 5 7 2 3 (by decide) (matched G 0 1 (by decide)).2 b1_8 (G.bsymm _ _ b5_8) b5_7 (G.bsymm _ _ b2_7) (matched G 2 3 (by decide)).2 (G.bsymm _ _ b0_3))
                  · rcases covers G 0 6 (by decide) with r0_6|b0_6
                    · rcases covers G 1 7 (by decide) with r1_7|b1_7
                      · exact Or.inl (cyc7 0 6 7 1 5 4 8 (by decide) r0_6 (matched G 6 7 (by decide)).1 (G.rsymm _ _ r1_7) r1_5 (matched G 5 4 (by decide)).1 r4_8 (G.rsymm _ _ r0_8))
                      · rcases covers G 2 4 (by decide) with r2_4|b2_4
                        · rcases covers G 3 5 (by decide) with r3_5|b3_5
                          · exact Or.inl (cyc7 0 1 5 3 2 4 6 (by decide) (matched G 0 1 (by decide)).1 r1_5 (G.rsymm _ _ r3_5) (matched G 3 2 (by decide)).1 r2_4 r4_6 (G.rsymm _ _ r0_6))
                          · rcases covers G 1 8 (by decide) with r1_8|b1_8
                            · rcases covers G 3 4 (by decide) with r3_4|b3_4
                              · exact Or.inl (cyc7 0 2 3 4 5 1 8 (by decide) r0_2 (matched G 2 3 (by decide)).1 r3_4 (matched G 4 5 (by decide)).1 (G.rsymm _ _ r1_5) r1_8 (G.rsymm _ _ r0_8))
                              · rcases covers G 2 8 (by decide) with r2_8|b2_8
                                · exact Or.inl (cyc7 0 2 8 1 5 4 6 (by decide) r0_2 r2_8 (G.rsymm _ _ r1_8) r1_5 (matched G 5 4 (by decide)).1 r4_6 (G.rsymm _ _ r0_6))
                                · exact Or.inr (cyc7 2 6 3 4 5 7 8 (by decide) b2_6 (G.bsymm _ _ b3_6) b3_4 (matched G 4 5 (by decide)).2 b5_7 b7_8 (G.bsymm _ _ b2_8))
                            · rcases covers G 2 8 (by decide) with r2_8|b2_8
                              · rcases covers G 0 3 (by decide) with r0_3|b0_3
                                · exact Or.inl (cyc7 0 1 5 4 8 2 3 (by decide) (matched G 0 1 (by decide)).1 r1_5 (matched G 5 4 (by decide)).1 r4_8 (G.rsymm _ _ r2_8) (matched G 2 3 (by decide)).1 (G.rsymm _ _ r0_3))
                                · exact Or.inr (cyc7 0 1 8 7 2 6 3 (by decide) (matched G 0 1 (by decide)).2 b1_8 (G.bsymm _ _ b7_8) (G.bsymm _ _ b2_7) b2_6 (G.bsymm _ _ b3_6) (G.bsymm _ _ b0_3))
                              · exact Or.inr (cyc7 1 3 5 7 6 2 8 (by decide) b1_3 b3_5 b5_7 (matched G 7 6 (by decide)).2 (G.bsymm _ _ b2_6) b2_8 (G.bsymm _ _ b1_8))
                        · exact Or.inr (cyc7 1 3 6 2 4 5 7 (by decide) b1_3 b3_6 (G.bsymm _ _ b2_6) b2_4 (matched G 4 5 (by decide)).2 b5_7 (G.bsymm _ _ b1_7))
                    · exact Or.inr (cyc7 0 1 3 8 7 2 6 (by decide) (matched G 0 1 (by decide)).2 b1_3 b3_8 (G.bsymm _ _ b7_8) (G.bsymm _ _ b2_7) b2_6 (G.bsymm _ _ b0_6))
          · rcases covers G 2 5 (by decide) with r2_5|b2_5
            · rcases covers G 5 6 (by decide) with r5_6|b5_6
              · rcases covers G 3 4 (by decide) with r3_4|b3_4
                · exact Or.inl (cyc7 0 1 5 6 4 3 2 (by decide) (matched G 0 1 (by decide)).1 r1_5 r5_6 (G.rsymm _ _ r4_6) (G.rsymm _ _ r3_4) (matched G 3 2 (by decide)).1 (G.rsymm _ _ r0_2))
                · rcases covers G 1 7 (by decide) with r1_7|b1_7
                  · exact Or.inl (cyc7 0 1 7 6 4 5 2 (by decide) (matched G 0 1 (by decide)).1 r1_7 (matched G 7 6 (by decide)).1 (G.rsymm _ _ r4_6) (matched G 4 5 (by decide)).1 (G.rsymm _ _ r2_5) (G.rsymm _ _ r0_2))
                  · rcases covers G 0 6 (by decide) with r0_6|b0_6
                    · rcases covers G 1 2 (by decide) with r1_2|b1_2
                      · rcases covers G 6 8 (by decide) with r6_8|b6_8
                        · exact Or.inl (cyc7 0 1 2 5 4 6 8 (by decide) (matched G 0 1 (by decide)).1 r1_2 r2_5 (matched G 5 4 (by decide)).1 r4_6 r6_8 (G.rsymm _ _ r0_8))
                        · rcases covers G 0 3 (by decide) with r0_3|b0_3
                          · exact Or.inl (cyc7 0 3 2 1 5 4 6 (by decide) r0_3 (matched G 3 2 (by decide)).1 (G.rsymm _ _ r1_2) r1_5 (matched G 5 4 (by decide)).1 r4_6 (G.rsymm _ _ r0_6))
                          · exact Or.inr (cyc7 0 1 7 6 8 4 3 (by decide) (matched G 0 1 (by decide)).2 b1_7 (matched G 7 6 (by decide)).2 b6_8 (G.bsymm _ _ b4_8) (G.bsymm _ _ b3_4) (G.bsymm _ _ b0_3))
                      · rcases covers G 2 8 (by decide) with r2_8|b2_8
                        · rcases covers G 0 7 (by decide) with r0_7|b0_7
                          · exact Or.inl (cyc7 0 7 6 4 5 2 8 (by decide) r0_7 (matched G 7 6 (by decide)).1 (G.rsymm _ _ r4_6) (matched G 4 5 (by decide)).1 (G.rsymm _ _ r2_5) r2_8 (G.rsymm _ _ r0_8))
                          · exact Or.inr (cyc7 0 1 2 3 4 8 7 (by decide) (matched G 0 1 (by decide)).2 b1_2 (matched G 2 3 (by decide)).2 b3_4 b4_8 (G.bsymm _ _ b7_8) (G.bsymm _ _ b0_7))
                        · exact Or.inr (cyc7 1 2 8 4 3 6 7 (by decide) b1_2 b2_8 (G.bsymm _ _ b4_8) (G.bsymm _ _ b3_4) b3_6 (matched G 6 7 (by decide)).2 (G.bsymm _ _ b1_7))
                    · exact Or.inr (cyc7 0 1 7 8 4 3 6 (by decide) (matched G 0 1 (by decide)).2 b1_7 b7_8 (G.bsymm _ _ b4_8) (G.bsymm _ _ b3_4) b3_6 (G.bsymm _ _ b0_6))
              · exact Or.inr (cyc7 2 3 6 5 4 8 7 (by decide) (matched G 2 3 (by decide)).2 b3_6 (G.bsymm _ _ b5_6) (matched G 5 4 (by decide)).2 b4_8 (G.bsymm _ _ b7_8) (G.bsymm _ _ b2_7))
            · exact Or.inr (cyc7 2 3 6 7 8 4 5 (by decide) (matched G 2 3 (by decide)).2 b3_6 (matched G 6 7 (by decide)).2 b7_8 (G.bsymm _ _ b4_8) (matched G 4 5 (by decide)).2 (G.bsymm _ _ b2_5))
      · rcases covers G 1 7 (by decide) with r1_7|b1_7
        · rcases covers G 2 5 (by decide) with r2_5|b2_5
          · exact Or.inl (cyc7 0 1 7 6 4 5 2 (by decide) (matched G 0 1 (by decide)).1 r1_7 (matched G 7 6 (by decide)).1 (G.rsymm _ _ r4_6) (matched G 4 5 (by decide)).1 (G.rsymm _ _ r2_5) (G.rsymm _ _ r0_2))
          · rcases covers G 3 4 (by decide) with r3_4|b3_4
            · exact Or.inl (cyc7 0 1 7 6 4 3 2 (by decide) (matched G 0 1 (by decide)).1 r1_7 (matched G 7 6 (by decide)).1 (G.rsymm _ _ r4_6) (G.rsymm _ _ r3_4) (matched G 3 2 (by decide)).1 (G.rsymm _ _ r0_2))
            · rcases covers G 2 8 (by decide) with r2_8|b2_8
              · rcases covers G 4 8 (by decide) with r4_8|b4_8
                · exact Or.inl (cyc7 0 1 7 6 4 8 2 (by decide) (matched G 0 1 (by decide)).1 r1_7 (matched G 7 6 (by decide)).1 (G.rsymm _ _ r4_6) r4_8 (G.rsymm _ _ r2_8) (G.rsymm _ _ r0_2))
                · rcases covers G 6 8 (by decide) with r6_8|b6_8
                  · exact Or.inl (cyc7 0 1 5 4 6 8 2 (by decide) (matched G 0 1 (by decide)).1 r1_5 (matched G 5 4 (by decide)).1 r4_6 r6_8 (G.rsymm _ _ r2_8) (G.rsymm _ _ r0_2))
                  · rcases covers G 3 5 (by decide) with r3_5|b3_5
                    · rcases covers G 0 6 (by decide) with r0_6|b0_6
                      · exact Or.inl (cyc7 0 2 3 5 1 7 6 (by decide) r0_2 (matched G 2 3 (by decide)).1 r3_5 (G.rsymm _ _ r1_5) r1_7 (matched G 7 6 (by decide)).1 (G.rsymm _ _ r0_6))
                      · exact Or.inr (cyc7 0 6 3 2 5 4 8 (by decide) b0_6 (G.bsymm _ _ b3_6) (matched G 3 2 (by decide)).2 b2_5 (matched G 5 4 (by decide)).2 b4_8 (G.bsymm _ _ b0_8))
                    · exact Or.inr (cyc7 2 3 5 4 8 6 7 (by decide) (matched G 2 3 (by decide)).2 b3_5 (matched G 5 4 (by decide)).2 b4_8 (G.bsymm _ _ b6_8) (matched G 6 7 (by decide)).2 (G.bsymm _ _ b2_7))
              · rcases covers G 1 3 (by decide) with r1_3|b1_3
                · rcases covers G 0 4 (by decide) with r0_4|b0_4
                  · exact Or.inl (cyc7 0 2 3 1 7 6 4 (by decide) r0_2 (matched G 2 3 (by decide)).1 (G.rsymm _ _ r1_3) r1_7 (matched G 7 6 (by decide)).1 (G.rsymm _ _ r4_6) (G.rsymm _ _ r0_4))
                  · exact Or.inr (cyc7 0 4 3 6 7 2 8 (by decide) b0_4 (G.bsymm _ _ b3_4) b3_6 (matched G 6 7 (by decide)).2 (G.bsymm _ _ b2_7) b2_8 (G.bsymm _ _ b0_8))
                · exact Or.inr (cyc7 0 1 3 4 5 2 8 (by decide) (matched G 0 1 (by decide)).2 b1_3 b3_4 (matched G 4 5 (by decide)).2 (G.bsymm _ _ b2_5) b2_8 (G.bsymm _ _ b0_8))
        · rcases covers G 2 8 (by decide) with r2_8|b2_8
          · rcases covers G 6 8 (by decide) with r6_8|b6_8
            · exact Or.inl (cyc7 0 1 5 4 6 8 2 (by decide) (matched G 0 1 (by decide)).1 r1_5 (matched G 5 4 (by decide)).1 r4_6 r6_8 (G.rsymm _ _ r2_8) (G.rsymm _ _ r0_2))
            · exact Or.inr (cyc7 0 1 7 2 3 6 8 (by decide) (matched G 0 1 (by decide)).2 b1_7 (G.bsymm _ _ b2_7) (matched G 2 3 (by decide)).2 b3_6 b6_8 (G.bsymm _ _ b0_8))
          · exact Or.inr (cyc7 0 1 7 6 3 2 8 (by decide) (matched G 0 1 (by decide)).2 b1_7 (matched G 7 6 (by decide)).2 (G.bsymm _ _ b3_6) (matched G 3 2 (by decide)).2 b2_8 (G.bsymm _ _ b0_8))

private theorem chain3 (r0_2 : G.red 0 2) (r1_5 : G.red 1 5) : Goal G := by
  rcases covers G 3 6 (by decide) with r3_6|b3_6
  · exact back (renFor 9 0x876234501 0x876234501 (by decide)) G (chain4 _ r1_5 r0_2 r3_6)
  · rcases covers G 4 7 (by decide) with r4_7|b4_7
    · exact back (renFor 9 0x867543210 0x867543210 (by decide)) G (chain4 _ r0_2 r1_5 r4_7)
    · rcases covers G 0 5 (by decide) with r0_5|b0_5
      · rcases covers G 1 2 (by decide) with r1_2|b1_2
        · rcases covers G 3 7 (by decide) with r3_7|b3_7
          · exact back (renFor 9 0x867234510 0x867234510 (by decide)) G (chain4 _ r0_5 r1_2 r3_7)
          · rcases covers G 4 6 (by decide) with r4_6|b4_6
            · exact back (renFor 9 0x876543210 0x876543210 (by decide)) G (chain4 _ r0_2 r1_5 r4_6)
            · rcases covers G 0 6 (by decide) with r0_6|b0_6
              · rcases covers G 2 4 (by decide) with r2_4|b2_4
                · exact back (renFor 9 0x876103254 0x876103254 (by decide)) G (chain4 _ (G.rsymm _ _ r2_4) (G.rsymm _ _ r1_5) r0_6)
                · rcases covers G 1 7 (by decide) with r1_7|b1_7
                  · rcases covers G 0 7 (by decide) with r0_7|b0_7
                    · rcases covers G 1 6 (by decide) with r1_6|b1_6
                      · rcases covers G 5 6 (by decide) with r5_6|b5_6
                        · exact back (renFor 9 0x845763210 0x854673210 (by decide)) G (chain4 _ r0_2 r1_7 (G.rsymm _ _ r5_6))
                        · rcases covers G 1 3 (by decide) with r1_3|b1_3
                          · rcases covers G 1 4 (by decide) with r1_4|b1_4
                            · rcases covers G 2 7 (by decide) with r2_7|b2_7
                              · exact Or.inl (cyc7 0 2 7 6 1 4 5 (by decide) r0_2 r2_7 (matched G 7 6 (by decide)).1 (G.rsymm _ _ r1_6) r1_4 (matched G 4 5 (by decide)).1 (G.rsymm _ _ r0_5))
                              · rcases covers G 3 5 (by decide) with r3_5|b3_5
                                · exact Or.inl (cyc7 0 2 3 5 1 6 7 (by decide) r0_2 (matched G 2 3 (by decide)).1 r3_5 (G.rsymm _ _ r1_5) r1_6 (matched G 6 7 (by decide)).1 (G.rsymm _ _ r0_7))
                                · rcases covers G 2 8 (by decide) with r2_8|b2_8
                                  · rcases covers G 3 8 (by decide) with r3_8|b3_8
                                    · exact Or.inl (cyc7 0 2 8 3 1 4 5 (by decide) r0_2 r2_8 (G.rsymm _ _ r3_8) (G.rsymm _ _ r1_3) r1_4 (matched G 4 5 (by decide)).1 (G.rsymm _ _ r0_5))
                                    · rcases covers G 4 8 (by decide) with r4_8|b4_8
                                      · exact Or.inl (cyc7 0 1 3 2 8 4 5 (by decide) (matched G 0 1 (by decide)).1 r1_3 (matched G 3 2 (by decide)).1 r2_8 (G.rsymm _ _ r4_8) (matched G 4 5 (by decide)).1 (G.rsymm _ _ r0_5))
                                      · exact Or.inr (cyc7 2 3 8 4 5 6 7 (by decide) (matched G 2 3 (by decide)).2 b3_8 (G.bsymm _ _ b4_8) (matched G 4 5 (by decide)).2 b5_6 (matched G 6 7 (by decide)).2 (G.bsymm _ _ b2_7))
                                  · rcases covers G 3 8 (by decide) with r3_8|b3_8
                                    · rcases covers G 4 8 (by decide) with r4_8|b4_8
                                      · exact Or.inl (cyc7 0 1 2 3 8 4 5 (by decide) (matched G 0 1 (by decide)).1 r1_2 (matched G 2 3 (by decide)).1 r3_8 (G.rsymm _ _ r4_8) (matched G 4 5 (by decide)).1 (G.rsymm _ _ r0_5))
                                      · exact Or.inr (cyc7 2 3 5 6 7 4 8 (by decide) (matched G 2 3 (by decide)).2 b3_5 b5_6 (matched G 6 7 (by decide)).2 (G.bsymm _ _ b4_7) b4_8 (G.bsymm _ _ b2_8))
                                    · exact Or.inr (cyc7 2 4 5 6 7 3 8 (by decide) b2_4 (matched G 4 5 (by decide)).2 b5_6 (matched G 6 7 (by decide)).2 (G.bsymm _ _ b3_7) b3_8 (G.bsymm _ _ b2_8))
                            · exact (back (renFor 9 0x823670154 0x845106723 (by decide)) G.swap (chain4 _ (G.bsymm _ _ b1_4) b5_6 (G.bsymm _ _ b3_7))).symm
                          · exact (back (renFor 9 0x876450123 0x876450123 (by decide)) G.swap (chain4 _ (G.bsymm _ _ b1_3) b2_4 b5_6)).symm
                      · exact (back (renFor 9 0x854320176 0x810765423 (by decide)) G.swap (chain4 _ (G.bsymm _ _ b1_6) (G.bsymm _ _ b3_7) b2_4)).symm
                    · exact (back (renFor 9 0x854321067 0x801765432 (by decide)) G.swap (chain4 _ (G.bsymm _ _ b0_7) (G.bsymm _ _ b3_6) b2_4)).symm
                  · exact (back (renFor 9 0x854320167 0x801765423 (by decide)) G.swap (chain4 _ (G.bsymm _ _ b1_7) (G.bsymm _ _ b3_6) b2_4)).symm
              · rcases covers G 2 4 (by decide) with r2_4|b2_4
                · rcases covers G 1 7 (by decide) with r1_7|b1_7
                  · exact back (renFor 9 0x867013254 0x867103245 (by decide)) G (chain4 _ (G.rsymm _ _ r2_4) (G.rsymm _ _ r0_5) r1_7)
                  · rcases covers G 0 7 (by decide) with r0_7|b0_7
                    · exact back (renFor 9 0x867103254 0x867103254 (by decide)) G (chain4 _ (G.rsymm _ _ r2_4) (G.rsymm _ _ r1_5) r0_7)
                    · rcases covers G 1 6 (by decide) with r1_6|b1_6
                      · exact back (renFor 9 0x876013254 0x876103245 (by decide)) G (chain4 _ (G.rsymm _ _ r2_4) (G.rsymm _ _ r0_5) r1_6)
                      · rcases covers G 0 3 (by decide) with r0_3|b0_3
                        · rcases covers G 2 6 (by decide) with r2_6|b2_6
                          · exact back (renFor 9 0x876324501 0x876235401 (by decide)) G (chain4 _ r1_5 r0_3 r2_6)
                          · rcases covers G 2 7 (by decide) with r2_7|b2_7
                            · exact back (renFor 9 0x867324501 0x867235401 (by decide)) G (chain4 _ r1_5 r0_3 r2_7)
                            · rcases covers G 3 4 (by decide) with r3_4|b3_4
                              · rcases covers G 1 3 (by decide) with r1_3|b1_3
                                · rcases covers G 2 5 (by decide) with r2_5|b2_5
                                  · rcases covers G 0 8 (by decide) with r0_8|b0_8
                                    · rcases covers G 1 8 (by decide) with r1_8|b1_8
                                      · exact Or.inl (cyc7 0 2 3 4 5 1 8 (by decide) r0_2 (matched G 2 3 (by decide)).1 r3_4 (matched G 4 5 (by decide)).1 (G.rsymm _ _ r1_5) r1_8 (G.rsymm _ _ r0_8))
                                      · rcases covers G 2 8 (by decide) with r2_8|b2_8
                                        · exact Or.inl (cyc7 0 1 3 4 5 2 8 (by decide) (matched G 0 1 (by decide)).1 r1_3 r3_4 (matched G 4 5 (by decide)).1 (G.rsymm _ _ r2_5) r2_8 (G.rsymm _ _ r0_8))
                                        · exact Or.inr (cyc7 0 1 8 2 3 6 7 (by decide) (matched G 0 1 (by decide)).2 b1_8 (G.bsymm _ _ b2_8) (matched G 2 3 (by decide)).2 b3_6 (matched G 6 7 (by decide)).2 (G.bsymm _ _ b0_7))
                                    · rcases covers G 1 8 (by decide) with r1_8|b1_8
                                      · rcases covers G 2 8 (by decide) with r2_8|b2_8
                                        · exact Or.inl (cyc7 0 1 8 2 3 4 5 (by decide) (matched G 0 1 (by decide)).1 r1_8 (G.rsymm _ _ r2_8) (matched G 2 3 (by decide)).1 r3_4 (matched G 4 5 (by decide)).1 (G.rsymm _ _ r0_5))
                                        · exact Or.inr (cyc7 0 1 6 3 7 2 8 (by decide) (matched G 0 1 (by decide)).2 b1_6 (G.bsymm _ _ b3_6) b3_7 (G.bsymm _ _ b2_7) b2_8 (G.bsymm _ _ b0_8))
                                      · exact Or.inr (cyc7 0 6 2 3 7 1 8 (by decide) b0_6 (G.bsymm _ _ b2_6) (matched G 2 3 (by decide)).2 b3_7 (G.bsymm _ _ b1_7) b1_8 (G.bsymm _ _ b0_8))
                                  · exact Or.inr (cyc7 0 1 6 2 5 4 7 (by decide) (matched G 0 1 (by decide)).2 b1_6 (G.bsymm _ _ b2_6) b2_5 (matched G 5 4 (by decide)).2 b4_7 (G.bsymm _ _ b0_7))
                                · exact Or.inr (cyc7 0 1 3 2 6 4 7 (by decide) (matched G 0 1 (by decide)).2 b1_3 (matched G 3 2 (by decide)).2 b2_6 (G.bsymm _ _ b4_6) b4_7 (G.bsymm _ _ b0_7))
                              · exact Or.inr (cyc7 0 1 6 2 3 4 7 (by decide) (matched G 0 1 (by decide)).2 b1_6 (G.bsymm _ _ b2_6) (matched G 2 3 (by decide)).2 b3_4 b4_7 (G.bsymm _ _ b0_7))
                        · exact (back (renFor 9 0x854672310 0x845762310 (by decide)) G.swap (chain4 _ b0_3 b1_6 (G.bsymm _ _ b4_7))).symm
                · exact (back (renFor 9 0x854321076 0x810765432 (by decide)) G.swap (chain4 _ (G.bsymm _ _ b0_6) (G.bsymm _ _ b3_7) b2_4)).symm
        · exact (back (renFor 9 0x854670132 0x845761023 (by decide)) G.swap (chain4 _ (G.bsymm _ _ b1_2) b3_6 (G.bsymm _ _ b4_7))).symm
      · exact (back (renFor 9 0x823761045 0x854016732 (by decide)) G.swap (chain4 _ (G.bsymm _ _ b0_5) b4_7 (G.bsymm _ _ b3_6))).symm

private theorem chain2 (r0_2 : G.red 0 2) : Goal G := by
  rcases covers G 1 4 (by decide) with r1_4|b1_4
  · exact back (renFor 9 0x876453210 0x876453210 (by decide)) G (chain3 _ r0_2 r1_4)
  · rcases covers G 3 5 (by decide) with r3_5|b3_5
    · exact back (renFor 9 0x876541032 0x876541032 (by decide)) G (chain3 _ (G.rsymm _ _ r0_2) r3_5)
    · exact (back (renFor 9 0x876320154 0x876105423 (by decide)) G.swap (chain3 _ (G.bsymm _ _ b1_4) (G.bsymm _ _ b3_5))).symm

end Small77

theorem seed77 (G : Game 9) : Has 9 7 G.red ∨ Has 9 7 G.blue := by
  rcases G.cover 0 2 (by decide) (by decide) (by decide) with h|h
  · exact Small77.chain2 G h
  · exact (Small77.chain2 G.swap h).symm
end WildCycles
