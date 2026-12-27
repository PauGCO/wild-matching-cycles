import OffsetPerm
import WMSmall
set_option autoImplicit false
set_option maxHeartbeats 80000000
set_option maxRecDepth 8192
namespace WildCycles
namespace Small78
open WildCycles.Offset (PairMap renFor)

/- A chain of k matched pairs has k-1 red links alternating with wild edges.
   For each k we fix a single representative of this chain. Within the case
   split each leaf gives a cycle or moves to a longer chain by relabeling.
   For equal cycle sizes either color can supply the longer chain. -/
variable (G : Game 10)
private def Goal (G : Game 10) := Has 10 7 G.red ∨ Has 10 8 G.blue

private theorem back (u : PairMap 10) (G : Game 10) (h : Goal (u.game G)) : Goal G :=
  u.pull G h

private theorem matched (i j : Nat) (h : i < 10 ∧ j < 10 ∧ i / 2 = j / 2 ∧ i ≠ j) :
    G.red i j ∧ G.blue i j := G.pair h.1 h.2.1 h.2.2

private theorem covers (i j : Nat) (h : i < 10 ∧ j < 10 ∧ i ≠ j) :
    G.red i j ∨ G.blue i j := G.cover i j h.1 h.2.1 h.2.2

private theorem chain4 (r0_2 : G.red 0 2) (r1_5 : G.red 1 5) (r4_6 : G.red 4 6) : Goal G := by
  rcases covers G 3 6 (by decide) with r3_6|b3_6
  · exact Or.inl (cyc7 3 2 0 1 5 4 6 (by decide) (matched G 3 2 (by decide)).1 (G.rsymm _ _ r0_2) (matched G 0 1 (by decide)).1 r1_5 (matched G 5 4 (by decide)).1 r4_6 (G.rsymm _ _ r3_6))
  · rcases covers G 2 7 (by decide) with r2_7|b2_7
    · exact Or.inl (cyc7 5 4 6 7 2 0 1 (by decide) (matched G 5 4 (by decide)).1 r4_6 (matched G 6 7 (by decide)).1 (G.rsymm _ _ r2_7) (G.rsymm _ _ r0_2) (matched G 0 1 (by decide)).1 r1_5)
    · rcases covers G 0 8 (by decide) with r0_8|b0_8
      · rcases covers G 7 8 (by decide) with r7_8|b7_8
        · exact Or.inl (cyc7 5 4 6 7 8 0 1 (by decide) (matched G 5 4 (by decide)).1 r4_6 (matched G 6 7 (by decide)).1 r7_8 (G.rsymm _ _ r0_8) (matched G 0 1 (by decide)).1 r1_5)
        · rcases covers G 6 9 (by decide) with r6_9|b6_9
          · exact Or.inl (cyc7 5 4 6 9 8 0 1 (by decide) (matched G 5 4 (by decide)).1 r4_6 r6_9 (matched G 9 8 (by decide)).1 (G.rsymm _ _ r0_8) (matched G 0 1 (by decide)).1 r1_5)
          · rcases covers G 3 4 (by decide) with r3_4|b3_4
            · rcases covers G 1 7 (by decide) with r1_7|b1_7
              · exact Or.inl (cyc7 3 2 0 1 7 6 4 (by decide) (matched G 3 2 (by decide)).1 (G.rsymm _ _ r0_2) (matched G 0 1 (by decide)).1 r1_7 (matched G 7 6 (by decide)).1 (G.rsymm _ _ r4_6) (G.rsymm _ _ r3_4))
              · rcases covers G 5 9 (by decide) with r5_9|b5_9
                · exact Or.inl (cyc7 5 4 3 2 0 8 9 (by decide) (matched G 5 4 (by decide)).1 (G.rsymm _ _ r3_4) (matched G 3 2 (by decide)).1 (G.rsymm _ _ r0_2) r0_8 (matched G 8 9 (by decide)).1 (G.rsymm _ _ r5_9))
                · rcases covers G 5 6 (by decide) with r5_6|b5_6
                  · exact Or.inl (cyc7 1 0 2 3 4 6 5 (by decide) (matched G 1 0 (by decide)).1 r0_2 (matched G 2 3 (by decide)).1 r3_4 r4_6 (G.rsymm _ _ r5_6) (G.rsymm _ _ r1_5))
                  · rcases covers G 1 8 (by decide) with r1_8|b1_8
                    · exact Or.inl (cyc7 3 2 0 8 1 5 4 (by decide) (matched G 3 2 (by decide)).1 (G.rsymm _ _ r0_2) r0_8 (G.rsymm _ _ r1_8) r1_5 (matched G 5 4 (by decide)).1 (G.rsymm _ _ r3_4))
                    · exact Or.inr (cyc8 1 7 2 3 6 5 9 8 (by decide) b1_7 (G.bsymm _ _ b2_7) (matched G 2 3 (by decide)).2 b3_6 (G.bsymm _ _ b5_6) b5_9 (matched G 9 8 (by decide)).2 (G.bsymm _ _ b1_8))
            · rcases covers G 5 8 (by decide) with r5_8|b5_8
              · rcases covers G 3 9 (by decide) with r3_9|b3_9
                · exact Or.inl (cyc7 3 2 0 1 5 8 9 (by decide) (matched G 3 2 (by decide)).1 (G.rsymm _ _ r0_2) (matched G 0 1 (by decide)).1 r1_5 r5_8 (matched G 8 9 (by decide)).1 (G.rsymm _ _ r3_9))
                · rcases covers G 1 7 (by decide) with r1_7|b1_7
                  · exact Or.inl (cyc7 5 4 6 7 1 0 8 (by decide) (matched G 5 4 (by decide)).1 r4_6 (matched G 6 7 (by decide)).1 (G.rsymm _ _ r1_7) (matched G 1 0 (by decide)).1 r0_8 (G.rsymm _ _ r5_8))
                  · rcases covers G 0 5 (by decide) with r0_5|b0_5
                    · rcases covers G 5 6 (by decide) with r5_6|b5_6
                      · rcases covers G 4 9 (by decide) with r4_9|b4_9
                        · exact Or.inl (cyc7 1 0 8 9 4 6 5 (by decide) (matched G 1 0 (by decide)).1 r0_8 (matched G 8 9 (by decide)).1 (G.rsymm _ _ r4_9) r4_6 (G.rsymm _ _ r5_6) (G.rsymm _ _ r1_5))
                        · rcases covers G 2 6 (by decide) with r2_6|b2_6
                          · rcases covers G 0 3 (by decide) with r0_3|b0_3
                            · exact Or.inl (cyc7 3 2 6 4 5 8 0 (by decide) (matched G 3 2 (by decide)).1 r2_6 (G.rsymm _ _ r4_6) (matched G 4 5 (by decide)).1 r5_8 (G.rsymm _ _ r0_8) r0_3)
                            · rcases covers G 3 8 (by decide) with r3_8|b3_8
                              · exact Or.inl (cyc7 3 2 6 4 5 0 8 (by decide) (matched G 3 2 (by decide)).1 r2_6 (G.rsymm _ _ r4_6) (matched G 4 5 (by decide)).1 (G.rsymm _ _ r0_5) r0_8 (G.rsymm _ _ r3_8))
                              · rcases covers G 1 2 (by decide) with r1_2|b1_2
                                · exact Or.inl (cyc7 1 0 8 5 4 6 2 (by decide) (matched G 1 0 (by decide)).1 r0_8 (G.rsymm _ _ r5_8) (matched G 5 4 (by decide)).1 r4_6 (G.rsymm _ _ r2_6) (G.rsymm _ _ r1_2))
                                · exact Or.inr (cyc8 1 0 3 8 9 6 7 2 (by decide) (matched G 1 0 (by decide)).2 b0_3 b3_8 (matched G 8 9 (by decide)).2 (G.bsymm _ _ b6_9) (matched G 6 7 (by decide)).2 (G.bsymm _ _ b2_7) (G.bsymm _ _ b1_2))
                          · rcases covers G 5 9 (by decide) with r5_9|b5_9
                            · rcases covers G 1 3 (by decide) with r1_3|b1_3
                              · exact Or.inl (cyc7 3 2 0 8 9 5 1 (by decide) (matched G 3 2 (by decide)).1 (G.rsymm _ _ r0_2) r0_8 (matched G 8 9 (by decide)).1 (G.rsymm _ _ r5_9) (G.rsymm _ _ r1_5) r1_3)
                              · rcases covers G 1 6 (by decide) with r1_6|b1_6
                                · exact Or.inl (cyc7 5 4 6 1 0 8 9 (by decide) (matched G 5 4 (by decide)).1 r4_6 (G.rsymm _ _ r1_6) (matched G 1 0 (by decide)).1 r0_8 (matched G 8 9 (by decide)).1 (G.rsymm _ _ r5_9))
                                · exact Or.inr (cyc8 1 3 4 9 8 7 2 6 (by decide) b1_3 b3_4 b4_9 (matched G 9 8 (by decide)).2 (G.bsymm _ _ b7_8) (G.bsymm _ _ b2_7) b2_6 (G.bsymm _ _ b1_6))
                            · exact Or.inr (cyc8 5 4 3 2 6 7 8 9 (by decide) (matched G 5 4 (by decide)).2 (G.bsymm _ _ b3_4) (matched G 3 2 (by decide)).2 b2_6 (matched G 6 7 (by decide)).2 b7_8 (matched G 8 9 (by decide)).2 (G.bsymm _ _ b5_9))
                      · exact Or.inr (cyc8 3 2 7 8 9 6 5 4 (by decide) (matched G 3 2 (by decide)).2 b2_7 b7_8 (matched G 8 9 (by decide)).2 (G.bsymm _ _ b6_9) (G.bsymm _ _ b5_6) (matched G 5 4 (by decide)).2 (G.bsymm _ _ b3_4))
                    · exact Or.inr (cyc8 1 0 5 4 3 9 8 7 (by decide) (matched G 1 0 (by decide)).2 b0_5 (matched G 5 4 (by decide)).2 (G.bsymm _ _ b3_4) b3_9 (matched G 9 8 (by decide)).2 (G.bsymm _ _ b7_8) (G.bsymm _ _ b1_7))
              · exact Or.inr (cyc8 5 4 3 2 7 6 9 8 (by decide) (matched G 5 4 (by decide)).2 (G.bsymm _ _ b3_4) (matched G 3 2 (by decide)).2 b2_7 (matched G 7 6 (by decide)).2 b6_9 (matched G 9 8 (by decide)).2 (G.bsymm _ _ b5_8))
      · rcases covers G 1 7 (by decide) with r1_7|b1_7
        · rcases covers G 3 4 (by decide) with r3_4|b3_4
          · exact Or.inl (cyc7 3 2 0 1 7 6 4 (by decide) (matched G 3 2 (by decide)).1 (G.rsymm _ _ r0_2) (matched G 0 1 (by decide)).1 r1_7 (matched G 7 6 (by decide)).1 (G.rsymm _ _ r4_6) (G.rsymm _ _ r3_4))
          · rcases covers G 2 5 (by decide) with r2_5|b2_5
            · exact Or.inl (cyc7 5 4 6 7 1 0 2 (by decide) (matched G 5 4 (by decide)).1 r4_6 (matched G 6 7 (by decide)).1 (G.rsymm _ _ r1_7) (matched G 1 0 (by decide)).1 r0_2 r2_5)
            · rcases covers G 5 9 (by decide) with r5_9|b5_9
              · rcases covers G 3 8 (by decide) with r3_8|b3_8
                · exact Or.inl (cyc7 3 2 0 1 5 9 8 (by decide) (matched G 3 2 (by decide)).1 (G.rsymm _ _ r0_2) (matched G 0 1 (by decide)).1 r1_5 r5_9 (matched G 9 8 (by decide)).1 (G.rsymm _ _ r3_8))
                · rcases covers G 0 9 (by decide) with r0_9|b0_9
                  · exact Or.inl (cyc7 5 4 6 7 1 0 9 (by decide) (matched G 5 4 (by decide)).1 r4_6 (matched G 6 7 (by decide)).1 (G.rsymm _ _ r1_7) (matched G 1 0 (by decide)).1 r0_9 (G.rsymm _ _ r5_9))
                  · rcases covers G 4 8 (by decide) with r4_8|b4_8
                    · exact Or.inl (cyc7 7 6 4 8 9 5 1 (by decide) (matched G 7 6 (by decide)).1 (G.rsymm _ _ r4_6) r4_8 (matched G 8 9 (by decide)).1 (G.rsymm _ _ r5_9) (G.rsymm _ _ r1_5) r1_7)
                    · rcases covers G 1 4 (by decide) with r1_4|b1_4
                      · rcases covers G 3 9 (by decide) with r3_9|b3_9
                        · exact Or.inl (cyc7 3 2 0 1 4 5 9 (by decide) (matched G 3 2 (by decide)).1 (G.rsymm _ _ r0_2) (matched G 0 1 (by decide)).1 r1_4 (matched G 4 5 (by decide)).1 r5_9 (G.rsymm _ _ r3_9))
                        · exact Or.inr (cyc8 5 4 8 9 3 6 7 2 (by decide) (matched G 5 4 (by decide)).2 b4_8 (matched G 8 9 (by decide)).2 (G.bsymm _ _ b3_9) b3_6 (matched G 6 7 (by decide)).2 (G.bsymm _ _ b2_7) b2_5)
                      · exact Or.inr (cyc8 3 2 5 4 1 0 9 8 (by decide) (matched G 3 2 (by decide)).2 b2_5 (matched G 5 4 (by decide)).2 (G.bsymm _ _ b1_4) (matched G 1 0 (by decide)).2 b0_9 (matched G 9 8 (by decide)).2 (G.bsymm _ _ b3_8))
              · rcases covers G 1 2 (by decide) with r1_2|b1_2
                · rcases covers G 0 7 (by decide) with r0_7|b0_7
                  · exact Or.inl (cyc7 5 4 6 7 0 2 1 (by decide) (matched G 5 4 (by decide)).1 r4_6 (matched G 6 7 (by decide)).1 (G.rsymm _ _ r0_7) r0_2 (G.rsymm _ _ r1_2) r1_5)
                  · exact Or.inr (cyc8 3 2 5 9 8 0 7 6 (by decide) (matched G 3 2 (by decide)).2 b2_5 b5_9 (matched G 9 8 (by decide)).2 (G.bsymm _ _ b0_8) b0_7 (matched G 7 6 (by decide)).2 (G.bsymm _ _ b3_6))
                · exact Or.inr (cyc8 3 2 1 0 8 9 5 4 (by decide) (matched G 3 2 (by decide)).2 (G.bsymm _ _ b1_2) (matched G 1 0 (by decide)).2 b0_8 (matched G 8 9 (by decide)).2 (G.bsymm _ _ b5_9) (matched G 5 4 (by decide)).2 (G.bsymm _ _ b3_4))
        · rcases covers G 2 9 (by decide) with r2_9|b2_9
          · rcases covers G 6 9 (by decide) with r6_9|b6_9
            · exact Or.inl (cyc7 1 0 2 9 6 4 5 (by decide) (matched G 1 0 (by decide)).1 r0_2 r2_9 (G.rsymm _ _ r6_9) (G.rsymm _ _ r4_6) (matched G 4 5 (by decide)).1 (G.rsymm _ _ r1_5))
            · exact Or.inr (cyc8 1 0 8 9 6 3 2 7 (by decide) (matched G 1 0 (by decide)).2 b0_8 (matched G 8 9 (by decide)).2 (G.bsymm _ _ b6_9) (G.bsymm _ _ b3_6) (matched G 3 2 (by decide)).2 b2_7 (G.bsymm _ _ b1_7))
          · exact Or.inr (cyc8 3 2 9 8 0 1 7 6 (by decide) (matched G 3 2 (by decide)).2 b2_9 (matched G 9 8 (by decide)).2 (G.bsymm _ _ b0_8) (matched G 0 1 (by decide)).2 b1_7 (matched G 7 6 (by decide)).2 (G.bsymm _ _ b3_6))

private theorem chain3 (r0_2 : G.red 0 2) (r1_5 : G.red 1 5) : Goal G := by
  rcases covers G 4 8 (by decide) with r4_8|b4_8
  · exact back (renFor 10 0x7698543210 0x7698543210 (by decide)) G (chain4 _ r0_2 r1_5 r4_8)
  · rcases covers G 4 9 (by decide) with r4_9|b4_9
    · exact back (renFor 10 0x7689543210 0x6798543210 (by decide)) G (chain4 _ r0_2 r1_5 r4_9)
    · rcases covers G 3 6 (by decide) with r3_6|b3_6
      · exact back (renFor 10 0x9876234501 0x9876234501 (by decide)) G (chain4 _ r1_5 r0_2 r3_6)
      · rcases covers G 3 7 (by decide) with r3_7|b3_7
        · exact back (renFor 10 0x9867234501 0x9867234501 (by decide)) G (chain4 _ r1_5 r0_2 r3_7)
        · rcases covers G 3 9 (by decide) with r3_9|b3_9
          · exact back (renFor 10 0x7689234501 0x6798234501 (by decide)) G (chain4 _ r1_5 r0_2 r3_9)
          · rcases covers G 5 6 (by decide) with r5_6|b5_6
            · rcases covers G 1 4 (by decide) with r1_4|b1_4
              · exact back (renFor 10 0x9876453210 0x9876453210 (by decide)) G (chain4 _ r0_2 r1_4 r5_6)
              · rcases covers G 1 7 (by decide) with r1_7|b1_7
                · exact back (renFor 10 0x9845763210 0x9854673210 (by decide)) G (chain4 _ r0_2 r1_7 (G.rsymm _ _ r5_6))
                · rcases covers G 2 6 (by decide) with r2_6|b2_6
                  · rcases covers G 0 7 (by decide) with r0_7|b0_7
                    · exact back (renFor 10 0x9845013276 0x9810673245 (by decide)) G (chain4 _ (G.rsymm _ _ r2_6) (G.rsymm _ _ r0_7) r1_5)
                    · exact Or.inr (cyc8 0 1 4 8 9 3 6 7 (by decide) (matched G 0 1 (by decide)).2 b1_4 b4_8 (matched G 8 9 (by decide)).2 (G.bsymm _ _ b3_9) b3_6 (matched G 6 7 (by decide)).2 (G.bsymm _ _ b0_7))
                  · exact Or.inr (cyc8 1 4 8 9 3 2 6 7 (by decide) b1_4 b4_8 (matched G 8 9 (by decide)).2 (G.bsymm _ _ b3_9) (matched G 3 2 (by decide)).2 b2_6 (matched G 6 7 (by decide)).2 (G.bsymm _ _ b1_7))
            · rcases covers G 2 7 (by decide) with r2_7|b2_7
              · rcases covers G 0 3 (by decide) with r0_3|b0_3
                · exact back (renFor 10 0x9867324501 0x9867235401 (by decide)) G (chain4 _ r1_5 r0_3 r2_7)
                · rcases covers G 2 9 (by decide) with r2_9|b2_9
                  · rcases covers G 0 8 (by decide) with r0_8|b0_8
                    · exact back (renFor 10 0x7645013289 0x198673245 (by decide)) G (chain4 _ (G.rsymm _ _ r2_9) (G.rsymm _ _ r0_8) r1_5)
                    · exact Or.inr (cyc8 0 3 7 6 5 4 9 8 (by decide) b0_3 b3_7 (matched G 7 6 (by decide)).2 (G.bsymm _ _ b5_6) (matched G 5 4 (by decide)).2 b4_9 (matched G 9 8 (by decide)).2 (G.bsymm _ _ b0_8))
                  · exact Or.inr (cyc8 3 2 9 8 4 5 6 7 (by decide) (matched G 3 2 (by decide)).2 b2_9 (matched G 9 8 (by decide)).2 (G.bsymm _ _ b4_8) (matched G 4 5 (by decide)).2 b5_6 (matched G 6 7 (by decide)).2 (G.bsymm _ _ b3_7))
              · exact Or.inr (cyc8 3 2 7 6 5 4 8 9 (by decide) (matched G 3 2 (by decide)).2 b2_7 (matched G 7 6 (by decide)).2 (G.bsymm _ _ b5_6) (matched G 5 4 (by decide)).2 b4_8 (matched G 8 9 (by decide)).2 (G.bsymm _ _ b3_9))

private theorem chain2 (r0_2 : G.red 0 2) : Goal G := by
  rcases covers G 1 4 (by decide) with r1_4|b1_4
  · exact back (renFor 10 0x9876453210 0x9876453210 (by decide)) G (chain3 _ r0_2 r1_4)
  · rcases covers G 3 5 (by decide) with r3_5|b3_5
    · exact back (renFor 10 0x9876541032 0x9876541032 (by decide)) G (chain3 _ (G.rsymm _ _ r0_2) r3_5)
    · rcases covers G 1 6 (by decide) with r1_6|b1_6
      · exact back (renFor 10 0x9854673210 0x9845763210 (by decide)) G (chain3 _ r0_2 r1_6)
      · rcases covers G 3 8 (by decide) with r3_8|b3_8
        · exact back (renFor 10 0x7654891032 0x4598761032 (by decide)) G (chain3 _ (G.rsymm _ _ r0_2) r3_8)
        · rcases covers G 7 9 (by decide) with r7_9|b7_9
          · rcases covers G 0 8 (by decide) with r0_8|b0_8
            · exact back (renFor 10 0x5432761098 0x1054987632 (by decide)) G (chain3 _ (G.rsymm _ _ r0_8) (G.rsymm _ _ r7_9))
            · rcases covers G 2 6 (by decide) with r2_6|b2_6
              · exact back (renFor 10 0x5410983276 0x5410983276 (by decide)) G (chain3 _ (G.rsymm _ _ r2_6) r7_9)
              · rcases covers G 4 8 (by decide) with r4_8|b4_8
                · exact back (renFor 10 0x3210765498 0x1054329876 (by decide)) G (chain3 _ (G.rsymm _ _ r4_8) (G.rsymm _ _ r7_9))
                · exact Or.inr (cyc8 0 1 6 2 3 5 4 8 (by decide) (matched G 0 1 (by decide)).2 b1_6 (G.bsymm _ _ b2_6) (matched G 2 3 (by decide)).2 b3_5 (matched G 5 4 (by decide)).2 b4_8 (G.bsymm _ _ b0_8))
          · exact Or.inr (cyc8 1 4 5 3 8 9 7 6 (by decide) b1_4 (matched G 4 5 (by decide)).2 (G.bsymm _ _ b3_5) b3_8 (matched G 8 9 (by decide)).2 (G.bsymm _ _ b7_9) (matched G 7 6 (by decide)).2 (G.bsymm _ _ b1_6))

private theorem chain1 : Goal G := by
  rcases covers G 0 2 (by decide) with r0_2|b0_2
  · exact back (renFor 10 0x9876543210 0x9876543210 (by decide)) G (chain2 _ r0_2)
  · rcases covers G 4 6 (by decide) with r4_6|b4_6
    · exact back (renFor 10 0x9832107654 0x9832107654 (by decide)) G (chain2 _ r4_6)
    · rcases covers G 1 5 (by decide) with r1_5|b1_5
      · exact back (renFor 10 0x9876324501 0x9876235401 (by decide)) G (chain2 _ r1_5)
      · rcases covers G 3 7 (by decide) with r3_7|b3_7
        · exact back (renFor 10 0x9854106723 0x9823760154 (by decide)) G (chain2 _ r3_7)
        · exact Or.inr (cyc8 0 1 5 4 6 7 3 2 (by decide) (matched G 0 1 (by decide)).2 b1_5 (matched G 5 4 (by decide)).2 b4_6 (matched G 6 7 (by decide)).2 (G.bsymm _ _ b3_7) (matched G 3 2 (by decide)).2 (G.bsymm _ _ b0_2))

end Small78

theorem seed78 (G : Game 10) : Has 10 7 G.red ∨ Has 10 8 G.blue := Small78.chain1 G
end WildCycles
