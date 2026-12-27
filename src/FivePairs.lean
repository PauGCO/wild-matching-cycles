import OffsetPerm
import OffsetRules
set_option autoImplicit false
set_option maxHeartbeats 80000000
set_option maxRecDepth 8192
namespace WildCycles.Five
open WildCycles.Offset

/-- The path 9,8,3,2,0,1,5,4,6,7 consists of five wild pairs joined by four
    ordinary edges. Only the colors of the ordinary edges need to be recorded. -/
def Links (E : Adj) := E 0 2 ∧ E 1 5 ∧ E 4 6 ∧ E 3 8

def ContainsFive (G : Game 12) := ∃ u : Ren, Links (u.game G).red ∨ Links (u.game G).blue

private def compose (u v : Ren) : Ren where
  p i := u.p (v.p i)
  bound i hi := u.bound _ (v.bound i hi)
  inj i j hi hj e := v.inj i j hi hj (u.inj _ _ (v.bound i hi) (v.bound j hj) e)
  blocks i j hi hj := (u.blocks _ _ (v.bound i hi) (v.bound j hj)).trans (v.blocks i j hi hj)

private theorem relabel (u : Ren) (G : Game 12) (h : ContainsFive (u.game G)) : ContainsFive G := by
  obtain ⟨v,hv⟩ := h
  exact ⟨compose u v,hv⟩

private theorem swapRun (G : Game 12) (h : ContainsFive G.swap) : ContainsFive G := by
  obtain ⟨v,hv⟩ := h
  exact ⟨v,hv.symm⟩

variable (G : Game 12)

private theorem chain5 (a : G.red 0 2) (b : G.red 1 5) (c : G.red 4 6) (d : G.red 3 8) :
    ContainsFive G := by
  let u : Ren := ⟨id,fun _ h => h,fun _ _ _ _ e => e,fun _ _ _ _ => Iff.rfl⟩
  exact ⟨u,Or.inl ⟨a,b,c,d⟩⟩

private theorem chain4 (r0_2 : G.red 0 2) (r1_5 : G.red 1 5) (r4_6 : G.red 4 6) : ContainsFive G := by
  rcases e53 G with r7_9|b7_9
  · exact relabel (ren 0xBA3289670145 0xBA6745019823 (by decide)) G (chain5 _ (r5_1 G r1_5) r4_6 r7_9 r0_2)
  · rcases e34 G with r3_10|b3_10
    · exact relabel (ren 0x9876BA234501 0x76BA98234501 (by decide)) G (chain5 _ r1_5 r0_2 r3_10 r4_6)
    · rcases e55 G with r7_11|b7_11
      · exact relabel (ren 0x9832AB670145 0x67BA45019823 (by decide)) G (chain5 _ (r5_1 G r1_5) r4_6 r7_11 r0_2)
      · rcases e33 G with r3_9|b3_9
        · exact relabel (ren 0xBA7689234501 0xBA6798234501 (by decide)) G (chain5 _ r1_5 r0_2 r3_9 r4_6)
        · rcases e52 G with r7_8|b7_8
          · exact relabel (ren 0xBA3298670145 0xBA7645019823 (by decide)) G (chain5 _ (r5_1 G r1_5) r4_6 r7_8 r0_2)
          · rcases e35 G with r3_11|b3_11
            · exact relabel (ren 0x9876AB234501 0x67BA98234501 (by decide)) G (chain5 _ r1_5 r0_2 r3_11 r4_6)
            · rcases e54 G with r7_10|b7_10
              · exact relabel (ren 0x9832BA670145 0x76BA45019823 (by decide)) G (chain5 _ (r5_1 G r1_5) r4_6 r7_10 r0_2)
              · rcases e6 G with r0_8|b0_8
                · rcases e25 G with r2_9|b2_9
                  · exact relabel (ren 0xBA3276549810 0xBA3276549810 (by decide)) G (chain5 _ r0_8 r1_5 r4_6 (r9_2 G r2_9))
                  · rcases e58 G with r9_10|b9_10
                    · exact relabel (ren 0x3276BA894501 0x76459823BA01 (by decide)) G (chain5 _ r1_5 r0_8 r9_10 r4_6)
                    · rcases e40 G with r4_10|b4_10
                      · rcases e30 G with r3_6|b3_6
                        · exact relabel (ren 0x9876BA543210 0x76BA98543210 (by decide)) G (chain5 _ r0_2 r1_5 r4_10 r3_6)
                        · rcases e57 G with r8_11|b8_11
                          · exact relabel (ren 0x763298AB0145 0x4576BA019823 (by decide)) G (chain5 _ (r5_1 G r1_5) r4_10 (r11_8 G r8_11) r0_2)
                          · rcases e15 G with r1_7|b1_7
                            · rcases e21 G with r2_5|b2_5
                              · exact relabel (ren 0xBA3298105476 0xBA7610329854 (by decide)) G (chain5 _ (r6_4 G r4_6) (r7_1 G r1_7) r0_8 (r5_2 G r2_5))
                              · exact swapRun G (relabel (ren 0x1045BA892376 0x7645108923BA (by decide)) G.swap (chain5 _ (b6_3 G b3_6) b7_8 b9_10 b2_5))
                            · exact swapRun G (relabel (ren 0x5401AB987623 0x675432BA0189 (by decide)) G.swap (chain5 _ b3_6 b2_9 b8_11 (b7_1 G b1_7)))
                      · exact swapRun G (relabel (ren 0x10546798AB23 0x2354679801BA (by decide)) G.swap (chain5 _ b3_11 b2_9 (b8_7 G b7_8) (b10_4 G b4_10)))
                · rcases e18 G with r1_10|b1_10
                  · rcases e47 G with r5_11|b5_11
                    · exact relabel (ren 0x9832765401BA 0x10BA76549823 (by decide)) G (chain5 _ (r10_1 G r1_10) (r11_5 G r5_11) r4_6 r0_2)
                    · rcases e29 G with r3_5|b3_5
                      · exact relabel (ren 0x9876BA014523 0x76BA98230145 (by decide)) G (chain5 _ r3_5 (r2_0 G r0_2) r1_10 r4_6)
                      · rcases e51 G with r6_11|b6_11
                        · rcases e37 G with r4_7|b4_7
                          · exact relabel (ren 0x9832AB760145 0x67BA54019823 (by decide)) G (chain5 _ (r5_1 G r1_5) r4_7 r6_11 r0_2)
                          · rcases e38 G with r4_8|b4_8
                            · rcases e49 G with r6_9|b6_9
                              · exact relabel (ren 0xBA3276890145 0xBA4576019823 (by decide)) G (chain5 _ (r5_1 G r1_5) r4_8 (r9_6 G r6_9) r0_2)
                              · exact swapRun G (relabel (ren 0xBA1023458976 0xBA2310456798 (by decide)) G.swap (chain5 _ b6_9 (b7_4 G b4_7) (b5_3 G b3_5) (b8_0 G b0_8)))
                            · exact swapRun G (relabel (ren 0x102367BA9854 0x5432671089BA (by decide)) G.swap (chain5 _ b4_8 b5_11 (b10_7 G b7_10) (b9_3 G b3_9)))
                        · exact swapRun G (relabel (ren 0x541023BA8967 0x542301BA6798 (by decide)) G.swap (chain5 _ b7_9 b6_11 (b10_3 G b3_10) (b8_0 G b0_8)))
                  · exact swapRun G (relabel (ren 0x542367AB9810 0x453267BA8910 (by decide)) G.swap (chain5 _ b0_8 b1_10 (b11_7 G b7_11) (b9_3 G b3_9)))

private theorem chain3 (r0_2 : G.red 0 2) (r1_5 : G.red 1 5) : ContainsFive G := by
  rcases e30 G with r3_6|b3_6
  · exact relabel (ren 0xBA9876234501 0xBA9876234501 (by decide)) G (chain4 _ r1_5 r0_2 r3_6)
  · rcases e37 G with r4_7|b4_7
    · exact relabel (ren 0xBA9867543210 0xBA9867543210 (by decide)) G (chain4 _ r0_2 r1_5 r4_7)
    · rcases e24 G with r2_8|b2_8
      · rcases e45 G with r5_9|b5_9
        · rcases e10 G with r1_2|b1_2
          · rcases e6 G with r0_8|b0_8
            · exact relabel (ren 0xBA7645893201 0xBA4598673201 (by decide)) G (chain4 _ r1_2 r0_8 (r9_5 G r5_9))
            · rcases e14 G with r1_6|b1_6
              · rcases e53 G with r7_9|b7_9
                · exact relabel (ren 0xBA5432980176 0xBA5410987623 (by decide)) G (chain4 _ (r6_1 G r1_6) r7_9 (r8_2 G r2_8))
                · exact swapRun G (relabel (ren 0xBA5423761098 0xBA1054986732 (by decide)) G.swap (chain4 _ (b8_0 G b0_8) (b9_7 G b7_9) (b6_3 G b3_6)))
              · exact swapRun G (relabel (ren 0xBA3298105467 0xBA7601329854 (by decide)) G.swap (chain4 _ (b7_4 G b4_7) (b6_1 G b1_6) b0_8))
          · exact swapRun G (relabel (ren 0xBA9854670132 0xBA9845761023 (by decide)) G.swap (chain4 _ (b2_1 G b1_2) b3_6 (b7_4 G b4_7)))
        · exact swapRun G (relabel (ren 0xBA1089452376 0xBA6710452398 (by decide)) G.swap (chain4 _ (b6_3 G b3_6) (b7_4 G b4_7) b5_9))
      · exact swapRun G (relabel (ren 0xBA1098325467 0xBA7601325498 (by decide)) G.swap (chain4 _ (b7_4 G b4_7) (b6_3 G b3_6) b2_8))

private theorem chain2 (r0_2 : G.red 0 2) : ContainsFive G := by
  rcases e12 G with r1_4|b1_4
  · exact relabel (ren 0xBA9876453210 0xBA9876453210 (by decide)) G (chain3 _ r0_2 r1_4)
  · rcases e29 G with r3_5|b3_5
    · exact relabel (ren 0xBA9876541032 0xBA9876541032 (by decide)) G (chain3 _ (r2_0 G r0_2) r3_5)
    · exact swapRun G (relabel (ren 0xBA9876320154 0xBA9876105423 (by decide)) G.swap (chain3 _ (b4_1 G b1_4) (b5_3 G b3_5)))

/-- Every game on six pairs contains a monochromatic alternating path on five
    pairs, up to a matching-preserving relabeling. No cycle hypothesis is used. -/
theorem fivePairs : ∃ u : Ren, Links (u.game G).red ∨ Links (u.game G).blue := by
  rcases e0 G with h|h
  · exact chain2 G h
  · exact swapRun G (chain2 G.swap h)

end WildCycles.Five
