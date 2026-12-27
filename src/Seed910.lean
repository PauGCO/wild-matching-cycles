import OffsetPart00
import OffsetPart01
import OffsetPart02
import OffsetPart03
import OffsetPart04
import OffsetPart05
import OffsetPart06
import OffsetPart07
import OffsetPart08
import OffsetPart09
import OffsetPart10
import OffsetPart11
import OffsetPart12
import OffsetPart13
import OffsetPart14
import OffsetPart15
import OffsetPart16
import OffsetPart17
import OffsetPart18
import OffsetPart19
import OffsetPart20
import OffsetPart21
import OffsetPart22
import OffsetPart23
import OffsetPart24
import OffsetPart25
import OffsetPart26
import OffsetPart27
import OffsetPart28
import OffsetPart29
import OffsetPart30
import OffsetPart31
import OffsetPart32
import OffsetPart33
import OffsetPart34
import OffsetPart35
import OffsetPart36
import OffsetPart37
import OffsetPart38
import OffsetPart39
set_option autoImplicit false
set_option maxHeartbeats 80000000
set_option maxRecDepth 8192
namespace WildCycles.Offset
variable (G : Game 12)

theorem seed910  : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e0 G with r0_2|b0_2
  · rcases e36 G with r4_6|b4_6
    · rcases e13 G with r1_5|b1_5
      · rcases e32 G with r3_8|b3_8
        · rcases e49 G with r6_9|b6_9
          · exact Or.inl (fast9 442468960545 0 1 5 4 6 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 r6_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
          · rcases e52 G with r7_8|b7_8
            · exact Or.inl (fast9 31762712865 0 1 5 4 6 7 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_7 G) r7_8 (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
            · rcases e53 G with r7_9|b7_9
              · exact b910_0 G r0_2 r4_6 r1_5 r3_8 b6_9 b7_8 r7_9
              · rcases e54 G with r7_10|b7_10
                · exact b910_1 G r0_2 r4_6 r1_5 r3_8 b6_9 b7_8 b7_9 r7_10
                · rcases e41 G with r4_11|b4_11
                  · rcases e56 G with r8_10|b8_10
                    · exact Or.inl (fast9 94588068202785 0 1 5 4 11 10 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_10 G) (r10_8 G r8_10) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                    · rcases e59 G with r9_11|b9_11
                      · exact Or.inl (fast9 88403315296545 0 1 5 4 11 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_9 G r9_11) (r9_8 G) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                      · rcases e11 G with r1_3|b1_3
                        · rcases e58 G with r9_10|b9_10
                          · rcases e23 G with r2_7|b2_7
                            · exact Or.inl (fast9 111340987818240 2 3 8 9 10 11 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_9 G) r9_10 (r10_11 G) (r11_4 G r4_11) r4_6 (r6_7 G) (r7_2 G r2_7))
                            · rcases e3 G with r0_5|b0_5
                              · exact Or.inl (fast9 130103159304225 0 1 3 8 9 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_8 (r8_9 G) r9_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) (r5_0 G r0_5))
                              · rcases e20 G with r2_4|b2_4
                                · exact Or.inl (fast9 130103149869345 0 1 3 8 9 10 11 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_8 (r8_9 G) r9_10 (r10_11 G) (r11_4 G r4_11) (r4_2 G r2_4) (r2_0 G r0_2))
                                · rcases e18 G with r1_10|b1_10
                                  · rcases e30 G with r3_6|b3_6
                                    · rcases e19 G with r1_11|b1_11
                                      · exact Or.inl (fast9 167632642986000 1 5 4 6 3 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_6 (r6_3 G r3_6) r3_8 (r8_9 G) r9_10 (r10_11 G) (r11_1 G r1_11))
                                      · exact Or.inr (fast10 57610286467105 0 1 11 10 8 9 7 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_7 G b7_9) (b7_2 G b2_7) b2_4 (b4_5 G) (b5_0 G b0_5))
                                    · rcases e47 G with r5_11|b5_11
                                      · exact Or.inl (fast9 76308687128865 0 1 5 11 10 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                                      · exact Or.inr (fast10 148804571111680 2 3 6 7 9 8 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_6 (b6_7 G) b7_9 (b9_8 G) b8_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_2 G b2_4))
                                  · exact Or.inr (fast10 3661302925345 0 1 10 8 9 6 7 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_2 G b2_7) b2_4 (b4_5 G) (b5_0 G b0_5))
                          · rcases e23 G with r2_7|b2_7
                            · exact b910_2 G r0_2 r4_6 r1_5 r3_8 b6_9 b7_8 b7_9 b7_10 r4_11 b8_10 b9_11 r1_3 b9_10 r2_7
                            · rcases e35 G with r3_11|b3_11
                              · rcases e3 G with r0_5|b0_5
                                · exact b910_3 G r0_2 r4_6 r1_5 r3_8 b6_9 b7_8 b7_9 b7_10 r4_11 b8_10 b9_11 r1_3 b9_10 b2_7 r3_11 r0_5
                                · exact b910_4 G r0_2 r4_6 r1_5 r3_8 b6_9 b7_8 b7_9 b7_10 r4_11 b8_10 b9_11 r1_3 b9_10 b2_7 r3_11 b0_5
                              · exact b910_5 G r0_2 r4_6 r1_5 r3_8 b6_9 b7_8 b7_9 b7_10 r4_11 b8_10 b9_11 r1_3 b9_10 b2_7 b3_11
                        · exact b910_6 G r0_2 r4_6 r1_5 r3_8 b6_9 b7_8 b7_9 b7_10 r4_11 b8_10 b9_11 b1_3
                  · rcases e44 G with r5_8|b5_8
                    · rcases e11 G with r1_3|b1_3
                      · rcases e23 G with r2_7|b2_7
                        · exact Or.inl (fast9 19450444065 0 1 3 8 5 4 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_8 (r8_5 G r5_8) (r5_4 G) r4_6 (r6_7 G) (r7_2 G r2_7) (r2_0 G r0_2))
                        · rcases e16 G with r1_8|b1_8
                          · exact b910_7 G r0_2 r4_6 r1_5 r3_8 b6_9 b7_8 b7_9 b7_10 b4_11 r5_8 r1_3 b2_7 r1_8
                          · exact b910_8 G r0_2 r4_6 r1_5 r3_8 b6_9 b7_8 b7_9 b7_10 b4_11 r5_8 r1_3 b2_7 b1_8
                      · exact b910_9 G r0_2 r4_6 r1_5 r3_8 b6_9 b7_8 b7_9 b7_10 b4_11 r5_8 b1_3
                    · exact b910_10 G r0_2 r4_6 r1_5 r3_8 b6_9 b7_8 b7_9 b7_10 b4_11 b5_8
        · rcases e54 G with r7_10|b7_10
          · rcases e27 G with r2_11|b2_11
            · exact Or.inl (fast9 148435767658785 0 1 5 4 6 7 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_7 G) r7_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
            · rcases e34 G with r3_10|b3_10
              · exact Or.inl (fast9 7698279336225 0 1 5 4 6 7 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_7 G) r7_10 (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
              · rcases e35 G with r3_11|b3_11
                · rcases e37 G with r4_7|b4_7
                  · exact Or.inl (fast9 129743717697825 0 1 5 4 7 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_7 r7_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                  · rcases e3 G with r0_5|b0_5
                    · exact Or.inl (fast9 75868040344065 0 2 3 11 10 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                    · rcases e17 G with r1_9|b1_9
                      · rcases e49 G with r6_9|b6_9
                        · exact Or.inl (fast9 129949939829025 0 1 9 6 7 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) (r6_7 G) r7_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                        · rcases e10 G with r1_2|b1_2
                          · exact Or.inl (fast9 75868040344080 1 2 3 11 10 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_1 G r1_5))
                          · exact Or.inr (fast10 436067713825 0 1 2 3 8 9 6 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_4 G b4_7) (b4_5 G) (b5_0 G b0_5))
                      · rcases e55 G with r7_11|b7_11
                        · exact Or.inl (fast9 123147000252705 0 1 5 4 6 7 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                        · exact Or.inr (fast10 123370799191585 0 1 9 8 3 2 11 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_11 (b11_7 G b7_11) (b7_4 G b4_7) (b4_5 G) (b5_0 G b0_5))
                · rcases e7 G with r0_9|b0_9
                  · rcases e56 G with r8_10|b8_10
                    · exact Or.inl (fast9 8351114330145 0 1 5 4 6 7 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_7 G) r7_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                    · rcases e59 G with r9_11|b9_11
                      · exact Or.inl (fast9 149054242947105 0 1 5 4 6 7 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_7 G) r7_10 (r10_11 G) (r11_9 G r9_11) (r9_0 G r0_9))
                      · rcases e43 G with r5_7|b5_7
                        · rcases e57 G with r8_11|b8_11
                          · rcases e30 G with r3_6|b3_6
                            · exact Or.inl (fast9 130396616405505 0 2 3 6 7 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_6 (r6_7 G) r7_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_0 G r0_9))
                            · rcases e12 G with r1_4|b1_4
                              · exact Or.inl (fast9 130396553674785 0 1 4 5 7 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_7 r7_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_0 G r0_9))
                              · rcases e4 G with r0_6|b0_6
                                · exact Or.inl (fast9 130396587229185 0 6 4 5 7 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_4 G r4_6) (r4_5 G) r5_7 r7_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_0 G r0_9))
                                · rcases e44 G with r5_8|b5_8
                                  · rcases e23 G with r2_7|b2_7
                                    · rcases e45 G with r5_9|b5_9
                                      · exact Or.inl (fast9 113548201036065 0 1 5 9 8 11 10 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_8 G) r8_11 (r11_10 G) (r10_7 G r7_10) (r7_2 G r2_7) (r2_0 G r0_2))
                                      · exact Or.inr (fast10 148803609137185 0 1 4 5 9 8 10 11 3 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_3 G b3_11) b3_6 (b6_0 G b0_6))
                                    · rcases e17 G with r1_9|b1_9
                                      · exact Or.inl (fast9 130396618686480 1 5 4 6 7 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_6 (r6_7 G) r7_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_1 G r1_9))
                                      · exact Or.inr (fast10 129968294090785 0 1 9 8 3 10 11 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_3 G b3_8) b3_10 (b10_11 G) (b11_2 G b2_11) b2_7 (b7_6 G) (b6_0 G b0_6))
                                  · exact Or.inr (fast10 123579266209825 0 1 4 5 8 9 11 2 3 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 (b8_9 G) b9_11 (b11_2 G b2_11) (b2_3 G) b3_6 (b6_0 G b0_6))
                          · rcases e30 G with r3_6|b3_6
                            · exact b910_11 G r0_2 r4_6 r1_5 b3_8 r7_10 b2_11 b3_10 b3_11 r0_9 b8_10 b9_11 r5_7 b8_11 r3_6
                            · rcases e53 G with r7_9|b7_9
                              · rcases e12 G with r1_4|b1_4
                                · exact b910_12 G r0_2 r4_6 r1_5 b3_8 r7_10 b2_11 b3_10 b3_11 r0_9 b8_10 b9_11 r5_7 b8_11 b3_6 r7_9 r1_4
                                · exact b910_13 G r0_2 r4_6 r1_5 b3_8 r7_10 b2_11 b3_10 b3_11 r0_9 b8_10 b9_11 r5_7 b8_11 b3_6 r7_9 b1_4
                              · exact b910_14 G r0_2 r4_6 r1_5 b3_8 r7_10 b2_11 b3_10 b3_11 r0_9 b8_10 b9_11 r5_7 b8_11 b3_6 b7_9
                        · exact b910_15 G r0_2 r4_6 r1_5 b3_8 r7_10 b2_11 b3_10 b3_11 r0_9 b8_10 b9_11 b5_7
                  · rcases e18 G with r1_10|b1_10
                    · rcases e43 G with r5_7|b5_7
                      · rcases e30 G with r3_6|b3_6
                        · exact Or.inl (fast9 3299731736865 0 1 10 7 5 4 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_7 G r7_10) (r7_5 G r5_7) (r5_4 G) r4_6 (r6_3 G r3_6) (r3_2 G) (r2_0 G r0_2))
                        · rcases e46 G with r5_10|b5_10
                          · exact b910_16 G r0_2 r4_6 r1_5 b3_8 r7_10 b2_11 b3_10 b3_11 b0_9 r1_10 r5_7 b3_6 r5_10
                          · exact b910_17 G r0_2 r4_6 r1_5 b3_8 r7_10 b2_11 b3_10 b3_11 b0_9 r1_10 r5_7 b3_6 b5_10
                      · exact b910_18 G r0_2 r4_6 r1_5 b3_8 r7_10 b2_11 b3_10 b3_11 b0_9 r1_10 b5_7
                    · exact b910_19 G r0_2 r4_6 r1_5 b3_8 r7_10 b2_11 b3_10 b3_11 b0_9 b1_10
          · rcases e35 G with r3_11|b3_11
            · rcases e55 G with r7_11|b7_11
              · exact Or.inl (fast9 123147000252705 0 1 5 4 6 7 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
              · rcases e50 G with r6_10|b6_10
                · exact Or.inl (fast9 129742459406625 0 1 5 4 6 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 r6_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                · rcases e39 G with r4_9|b4_9
                  · rcases e58 G with r9_10|b9_10
                    · exact Or.inl (fast9 130085972904225 0 1 5 4 9 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 r9_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                    · rcases e57 G with r8_11|b8_11
                      · exact Or.inl (fast9 123514672941345 0 1 5 4 9 8 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_8 G) r8_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                      · rcases e4 G with r0_6|b0_6
                        · exact b910_20 G r0_2 r4_6 r1_5 b3_8 b7_10 r3_11 b7_11 b6_10 r4_9 b9_10 b8_11 r0_6
                        · exact b910_21 G r0_2 r4_6 r1_5 b3_8 b7_10 r3_11 b7_11 b6_10 r4_9 b9_10 b8_11 b0_6
                  · exact b910_22 G r0_2 r4_6 r1_5 b3_8 b7_10 r3_11 b7_11 b6_10 b4_9
            · rcases e39 G with r4_9|b4_9
              · rcases e31 G with r3_7|b3_7
                · exact b910_23 G r0_2 r4_6 r1_5 b3_8 b7_10 b3_11 r4_9 r3_7
                · rcases e17 G with r1_9|b1_9
                  · rcases e34 G with r3_10|b3_10
                    · rcases e51 G with r6_11|b6_11
                      · exact Or.inl (fast9 113249784989985 0 1 5 4 6 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 r6_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
                      · rcases e56 G with r8_10|b8_10
                        · exact Or.inl (fast9 8065952024865 0 1 5 4 9 8 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_8 G) r8_10 (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
                        · rcases e45 G with r5_9|b5_9
                          · exact b910_24 G r0_2 r4_6 r1_5 b3_8 b7_10 b3_11 r4_9 b3_7 r1_9 r3_10 b6_11 b8_10 r5_9
                          · exact b910_25 G r0_2 r4_6 r1_5 b3_8 b7_10 b3_11 r4_9 b3_7 r1_9 r3_10 b6_11 b8_10 b5_9
                    · rcases e44 G with r5_8|b5_8
                      · rcases e30 G with r3_6|b3_6
                        · exact Or.inl (fast9 360898267425 0 1 5 8 9 4 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 (r8_9 G) (r9_4 G r4_9) r4_6 (r6_3 G r3_6) (r3_2 G) (r2_0 G r0_2))
                        · rcases e23 G with r2_7|b2_7
                          · exact Or.inl (fast9 363045718305 0 1 5 8 9 4 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 (r8_9 G) (r9_4 G r4_9) r4_6 (r6_7 G) (r7_2 G r2_7) (r2_0 G r0_2))
                          · rcases e9 G with r0_11|b0_11
                            · exact b910_26 G r0_2 r4_6 r1_5 b3_8 b7_10 b3_11 r4_9 b3_7 r1_9 b3_10 r5_8 b3_6 b2_7 r0_11
                            · exact b910_27 G r0_2 r4_6 r1_5 b3_8 b7_10 b3_11 r4_9 b3_7 r1_9 b3_10 r5_8 b3_6 b2_7 b0_11
                      · rcases e4 G with r0_6|b0_6
                        · rcases e49 G with r6_9|b6_9
                          · rcases e24 G with r2_8|b2_8
                            · rcases e29 G with r3_5|b3_5
                              · exact Or.inl (fast9 506960823585 0 1 5 3 2 8 9 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_8 (r8_9 G) (r9_4 G r4_9) r4_6 (r6_0 G r0_6))
                              · rcases e28 G with r3_4|b3_4
                                · exact Or.inl (fast9 579975009825 0 1 5 4 3 2 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_8 (r8_9 G) (r9_6 G r6_9) (r6_0 G r0_6))
                                · rcases e15 G with r1_7|b1_7
                                  · exact Or.inl (fast9 290067907185 0 2 8 9 4 5 1 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) (r5_1 G r1_5) r1_7 (r7_6 G) (r6_0 G r0_6))
                                  · rcases e59 G with r9_11|b9_11
                                    · rcases e26 G with r2_10|b2_10
                                      · exact Or.inl (fast9 132353799489825 0 1 5 4 6 9 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 r6_9 r9_11 (r11_10 G) (r10_2 G r2_10) (r2_0 G r0_2))
                                      · rcases e51 G with r6_11|b6_11
                                        · exact Or.inl (fast9 106068599638305 0 1 5 4 6 11 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 r6_11 (r11_9 G r9_11) (r9_8 G) (r8_2 G r2_8) (r2_0 G r0_2))
                                        · rcases e7 G with r0_9|b0_9
                                          · rcases e53 G with r7_9|b7_9
                                            · exact Or.inl (fast9 517093984545 0 1 5 4 6 7 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_7 G) r7_9 (r9_8 G) (r8_2 G r2_8) (r2_0 G r0_2))
                                            · exact Or.inr (fast10 169760600039680 2 3 4 5 8 9 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 (b4_5 G) b5_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) b6_11 (b11_10 G) (b10_2 G b2_10))
                                          · exact Or.inr (fast10 88687660982305 0 1 7 6 11 3 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_11 (b11_3 G b3_11) b3_4 (b4_5 G) b5_8 (b8_9 G) (b9_0 G b0_9))
                                    · rcases e8 G with r0_10|b0_10
                                      · rcases e1 G with r0_3|b0_3
                                        · exact Or.inl (fast9 442468964385 0 1 5 4 6 9 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 r6_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) (r3_0 G r0_3))
                                        · exact Or.inr (fast10 92802172690465 0 1 7 10 11 9 8 5 4 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_5 G b5_8) (b5_4 G) (b4_3 G b3_4) (b3_0 G b0_3))
                                      · exact Or.inr (fast10 169905423204385 0 1 7 3 4 5 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_3 G b3_7) b3_4 (b4_5 G) b5_8 (b8_9 G) b9_11 (b11_10 G) (b10_0 G b0_10))
                            · rcases e9 G with r0_11|b0_11
                              · exact b910_28 G r0_2 r4_6 r1_5 b3_8 b7_10 b3_11 r4_9 b3_7 r1_9 b3_10 b5_8 r0_6 r6_9 b2_8 r0_11
                              · exact b910_29 G r0_2 r4_6 r1_5 b3_8 b7_10 b3_11 r4_9 b3_7 r1_9 b3_10 b5_8 r0_6 r6_9 b2_8 b0_11
                          · exact b910_30 G r0_2 r4_6 r1_5 b3_8 b7_10 b3_11 r4_9 b3_7 r1_9 b3_10 b5_8 r0_6 b6_9
                        · rcases e12 G with r1_4|b1_4
                          · rcases e59 G with r9_11|b9_11
                            · exact b910_31 G r0_2 r4_6 r1_5 b3_8 b7_10 b3_11 r4_9 b3_7 r1_9 b3_10 b5_8 b0_6 r1_4 r9_11
                            · exact b910_32 G r0_2 r4_6 r1_5 b3_8 b7_10 b3_11 r4_9 b3_7 r1_9 b3_10 b5_8 b0_6 r1_4 b9_11
                          · exact Or.inr (fast10 131965458276385 0 1 4 5 8 3 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 (b8_3 G b3_8) b3_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
                  · rcases e22 G with r2_6|b2_6
                    · rcases e4 G with r0_6|b0_6
                      · rcases e52 G with r7_8|b7_8
                        · exact Or.inl (fast9 371383863585 0 1 5 4 9 8 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_2 G r2_6) (r2_0 G r0_2))
                        · rcases e21 G with r2_5|b2_5
                          · rcases e57 G with r8_11|b8_11
                            · rcases e34 G with r3_10|b3_10
                              · exact Or.inl (fast9 92865934406145 0 2 3 10 11 8 9 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_4 G r4_9) r4_6 (r6_0 G r0_6))
                              · rcases e18 G with r1_10|b1_10
                                · exact Or.inl (fast9 74101079607585 0 1 10 11 8 9 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_4 G r4_9) (r4_5 G) (r5_2 G r2_5) (r2_0 G r0_2))
                                · rcases e55 G with r7_11|b7_11
                                  · exact Or.inl (fast9 123516971384865 0 1 5 4 9 8 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_8 G) r8_11 (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
                                  · rcases e50 G with r6_10|b6_10
                                    · exact Or.inl (fast9 132310916923425 0 1 5 4 9 8 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_8 G) r8_11 (r11_10 G) (r10_6 G r6_10) (r6_0 G r0_6))
                                    · rcases e9 G with r0_11|b0_11
                                      · rcases e43 G with r5_7|b5_7
                                        · exact Or.inl (fast9 158846231642145 0 1 5 7 6 4 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_7 (r7_6 G) (r6_4 G r4_6) r4_9 (r9_8 G) r8_11 (r11_0 G r0_11))
                                        · rcases e28 G with r3_4|b3_4
                                          · exact Or.inl (fast9 158845074035745 0 1 5 2 3 4 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_4 r4_9 (r9_8 G) r8_11 (r11_0 G r0_11))
                                          · rcases e8 G with r0_10|b0_10
                                            · exact Or.inl (fast9 151075512713985 0 6 2 5 4 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_2 G r2_6) r2_5 (r5_4 G) r4_9 (r9_8 G) r8_11 (r11_10 G) (r10_0 G r0_10))
                                            · exact Or.inr (fast10 11220760809505 0 1 9 8 3 4 5 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_3 G b3_8) b3_4 (b4_5 G) b5_7 (b7_6 G) b6_10 (b10_0 G b0_10))
                                      · rcases e26 G with r2_10|b2_10
                                        · exact Or.inl (fast9 132310765930785 0 1 5 4 9 8 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_8 G) r8_11 (r11_10 G) (r10_2 G r2_10) (r2_0 G r0_2))
                                        · exact Or.inr (fast10 183844330296865 0 1 9 8 3 2 10 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_10 (b10_6 G b6_10) (b6_7 G) b7_11 (b11_0 G b0_11))
                            · rcases e2 G with r0_4|b0_4
                              · exact b910_33 G r0_2 r4_6 r1_5 b3_8 b7_10 b3_11 r4_9 b3_7 b1_9 r2_6 r0_6 b7_8 r2_5 b8_11 r0_4
                              · exact b910_34 G r0_2 r4_6 r1_5 b3_8 b7_10 b3_11 r4_9 b3_7 b1_9 r2_6 r0_6 b7_8 r2_5 b8_11 b0_4
                          · exact b910_35 G r0_2 r4_6 r1_5 b3_8 b7_10 b3_11 r4_9 b3_7 b1_9 r2_6 r0_6 b7_8 b2_5
                      · rcases e24 G with r2_8|b2_8
                        · rcases e27 G with r2_11|b2_11
                          · rcases e40 G with r4_10|b4_10
                            · rcases e43 G with r5_7|b5_7
                              · exact Or.inl (fast9 516557244705 0 1 5 7 6 4 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_7 (r7_6 G) (r6_4 G r4_6) r4_9 (r9_8 G) (r8_2 G r2_8) (r2_0 G r0_2))
                              · rcases e46 G with r5_10|b5_10
                                · rcases e41 G with r4_11|b4_11
                                  · exact Or.inl (fast9 92874376349985 0 1 5 10 11 4 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_10 (r10_11 G) (r11_4 G r4_11) r4_9 (r9_8 G) (r8_2 G r2_8) (r2_0 G r0_2))
                                  · exact Or.inr (fast10 105779047125025 0 1 9 8 3 11 4 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_3 G b3_8) b3_11 (b11_4 G b4_11) (b4_5 G) b5_7 (b7_6 G) (b6_0 G b0_6))
                                · exact Or.inr (fast10 113475628060705 0 1 9 8 3 11 10 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_3 G b3_8) b3_11 (b11_10 G) (b10_5 G b5_10) b5_7 (b7_6 G) (b6_0 G b0_6))
                            · rcases e43 G with r5_7|b5_7
                              · exact Or.inl (fast9 516557244705 0 1 5 7 6 4 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_7 (r7_6 G) (r6_4 G r4_6) r4_9 (r9_8 G) (r8_2 G r2_8) (r2_0 G r0_2))
                              · rcases e57 G with r8_11|b8_11
                                · rcases e9 G with r0_11|b0_11
                                  · rcases e10 G with r1_2|b1_2
                                    · rcases e46 G with r5_10|b5_10
                                      · exact Or.inl (fast9 167486552408865 0 1 2 8 9 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) r5_10 (r10_11 G) (r11_0 G r0_11))
                                      · exact Or.inr (fast10 113475628060705 0 1 9 8 3 11 10 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_3 G b3_8) b3_11 (b11_10 G) (b10_5 G b5_10) b5_7 (b7_6 G) (b6_0 G b0_6))
                                    · exact Or.inr (fast10 94560592544545 0 1 2 3 11 10 4 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_7 (b7_6 G) (b6_0 G b0_6))
                                  · exact Or.inr (fast10 186042421891105 0 1 9 8 3 7 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_3 G b3_8) b3_7 (b7_5 G b5_7) (b5_4 G) b4_10 (b10_11 G) (b11_0 G b0_11))
                                · exact Or.inr (fast10 94783930826785 0 1 9 8 11 10 4 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_7 (b7_6 G) (b6_0 G b0_6))
                          · exact Or.inr (fast10 132167317345825 0 1 9 8 3 2 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
                        · exact Or.inr (fast10 132167317349665 0 1 9 8 2 3 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
                    · exact b910_36 G r0_2 r4_6 r1_5 b3_8 b7_10 b3_11 r4_9 b3_7 b1_9 b2_6
              · rcases e48 G with r6_8|b6_8
                · rcases e33 G with r3_9|b3_9
                  · exact Or.inl (fast9 506893469985 0 1 5 4 6 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 r6_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
                  · rcases e27 G with r2_11|b2_11
                    · rcases e3 G with r0_5|b0_5
                      · rcases e58 G with r9_10|b9_10
                        · exact Or.inl (fast9 57544099234305 0 2 11 10 9 8 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_6 G r6_8) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                        · rcases e59 G with r9_11|b9_11
                          · exact Or.inl (fast9 141244381792545 0 1 5 4 6 8 9 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 r6_8 (r8_9 G) r9_11 (r11_2 G r2_11) (r2_0 G r0_2))
                          · rcases e10 G with r1_2|b1_2
                            · exact b910_37 G r0_2 r4_6 r1_5 b3_8 b7_10 b3_11 b4_9 r6_8 b3_9 r2_11 r0_5 b9_10 b9_11 r1_2
                            · exact b910_38 G r0_2 r4_6 r1_5 b3_8 b7_10 b3_11 b4_9 r6_8 b3_9 r2_11 r0_5 b9_10 b9_11 b1_2
                      · exact b910_39 G r0_2 r4_6 r1_5 b3_8 b7_10 b3_11 b4_9 r6_8 b3_9 r2_11 b0_5
                    · rcases e42 G with r5_6|b5_6
                      · rcases e15 G with r1_7|b1_7
                        · rcases e2 G with r0_4|b0_4
                          · rcases e25 G with r2_9|b2_9
                            · exact Or.inl (fast9 225041777265 0 2 9 8 6 7 1 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_1 G r1_7) r1_5 (r5_4 G) (r4_0 G r0_4))
                            · rcases e34 G with r3_10|b3_10
                              · rcases e58 G with r9_10|b9_10
                                · exact Or.inl (fast9 8130443381025 0 1 5 6 8 9 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_6 r6_8 (r8_9 G) r9_10 (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
                                · rcases e57 G with r8_11|b8_11
                                  · exact Or.inl (fast9 113271242787105 0 1 5 6 8 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_6 r6_8 r8_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
                                  · rcases e43 G with r5_7|b5_7
                                    · rcases e51 G with r6_11|b6_11
                                      · exact Or.inl (fast9 113249784989985 0 1 5 4 6 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 r6_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
                                      · rcases e46 G with r5_10|b5_10
                                        · exact Or.inl (fast9 7697460463905 0 1 7 6 4 5 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_10 (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
                                        · exact Or.inr (fast10 183908509753600 2 3 8 9 4 5 10 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_10 (b10_7 G b7_10) (b7_6 G) b6_11 (b11_2 G b2_11))
                                    · rcases e50 G with r6_10|b6_10
                                      · exact Or.inl (fast9 4399750001265 0 2 3 10 6 7 1 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_10 (r10_6 G r6_10) (r6_7 G) (r7_1 G r1_7) r1_5 (r5_4 G) (r4_0 G r0_4))
                                      · exact Or.inr (fast10 186107247796480 2 3 8 9 4 5 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_7 (b7_6 G) b6_10 (b10_11 G) (b11_2 G b2_11))
                              · rcases e16 G with r1_8|b1_8
                                · exact b910_40 G r0_2 r4_6 r1_5 b3_8 b7_10 b3_11 b4_9 r6_8 b3_9 b2_11 r5_6 r1_7 r0_4 b2_9 b3_10 r1_8
                                · exact b910_41 G r0_2 r4_6 r1_5 b3_8 b7_10 b3_11 b4_9 r6_8 b3_9 b2_11 r5_6 r1_7 r0_4 b2_9 b3_10 b1_8
                          · exact b910_42 G r0_2 r4_6 r1_5 b3_8 b7_10 b3_11 b4_9 r6_8 b3_9 b2_11 r5_6 r1_7 b0_4
                        · exact b910_43 G r0_2 r4_6 r1_5 b3_8 b7_10 b3_11 b4_9 r6_8 b3_9 b2_11 r5_6 b1_7
                      · exact Or.inr (fast10 186107499454720 2 3 8 9 4 5 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_6 (b6_7 G) b7_10 (b10_11 G) (b11_2 G b2_11))
                · rcases e21 G with r2_5|b2_5
                  · rcases e25 G with r2_9|b2_9
                    · rcases e2 G with r0_4|b0_4
                      · rcases e52 G with r7_8|b7_8
                        · exact Or.inl (fast9 371384189985 0 1 5 2 9 8 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) r2_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
                        · rcases e47 G with r5_11|b5_11
                          · rcases e18 G with r1_10|b1_10
                            · exact b910_44 G r0_2 r4_6 r1_5 b3_8 b7_10 b3_11 b4_9 b6_8 r2_5 r2_9 r0_4 b7_8 r5_11 r1_10
                            · exact b910_45 G r0_2 r4_6 r1_5 b3_8 b7_10 b3_11 b4_9 b6_8 r2_5 r2_9 r0_4 b7_8 r5_11 b1_10
                          · exact b910_46 G r0_2 r4_6 r1_5 b3_8 b7_10 b3_11 b4_9 b6_8 r2_5 r2_9 r0_4 b7_8 b5_11
                      · exact b910_47 G r0_2 r4_6 r1_5 b3_8 b7_10 b3_11 b4_9 b6_8 r2_5 r2_9 b0_4
                    · exact b910_48 G r0_2 r4_6 r1_5 b3_8 b7_10 b3_11 b4_9 b6_8 r2_5 b2_9
                  · exact Or.inr (fast10 57755879153920 2 3 11 10 7 6 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) b6_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_2 G b2_5))
      · rcases e31 G with r3_7|b3_7
        · rcases e16 G with r1_8|b1_8
          · rcases e39 G with r4_9|b4_9
            · exact Or.inl (fast9 289742883105 0 1 8 9 4 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_4 G r4_9) r4_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
            · rcases e44 G with r5_8|b5_8
              · exact Or.inl (fast9 14869170465 0 1 8 5 4 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_5 G r5_8) (r5_4 G) r4_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
              · rcases e45 G with r5_9|b5_9
                · rcases e1 G with r0_3|b0_3
                  · exact Or.inl (fast9 290033405985 0 1 8 9 5 4 6 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_6 (r6_7 G) (r7_3 G r3_7) (r3_0 G r0_3))
                  · rcases e26 G with r2_10|b2_10
                    · rcases e59 G with r9_11|b9_11
                      · exact Or.inl (fast9 151115008385280 2 3 7 6 4 5 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_9 r9_11 (r11_10 G) (r10_2 G r2_10))
                      · rcases e23 G with r2_7|b2_7
                        · exact Or.inl (fast9 290033371425 0 1 8 9 5 4 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_6 (r6_7 G) (r7_2 G r2_7) (r2_0 G r0_2))
                        · rcases e51 G with r6_11|b6_11
                          · rcases e54 G with r7_10|b7_10
                            · rcases e48 G with r6_8|b6_8
                              · exact Or.inl (fast9 94572831082785 0 1 8 6 11 10 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_6 G r6_8) r6_11 (r11_10 G) (r10_7 G r7_10) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                              · exact Or.inr (fast10 371635562785 0 1 5 4 9 8 6 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_2 G b2_7) (b2_3 G) (b3_0 G b0_3))
                            · exact Or.inr (fast10 113595445979425 0 1 5 4 9 11 10 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 b9_11 (b11_10 G) (b10_7 G b7_10) (b7_2 G b2_7) (b2_3 G) (b3_0 G b0_3))
                          · exact Or.inr (fast10 105898982025505 0 1 5 4 9 11 6 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 b9_11 (b11_6 G b6_11) (b6_7 G) (b7_2 G b2_7) (b2_3 G) (b3_0 G b0_3))
                    · rcases e57 G with r8_11|b8_11
                      · rcases e41 G with r4_11|b4_11
                        · exact Or.inl (fast9 70383609153825 0 1 8 11 4 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_11 (r11_4 G r4_11) r4_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                        · exact Or.inr (fast10 132302176168225 0 1 5 8 9 4 11 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_8 (b8_9 G) (b9_4 G b4_9) b4_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) (b3_0 G b0_3))
                      · exact Or.inr (fast10 132310765971745 0 1 5 4 9 8 11 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_8 G) b8_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) (b3_0 G b0_3))
                · rcases e50 G with r6_10|b6_10
                  · rcases e57 G with r8_11|b8_11
                    · exact Or.inl (fast9 75881166965025 0 1 8 11 10 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                    · rcases e58 G with r9_10|b9_10
                      · exact Or.inl (fast9 5787300694305 0 1 8 9 10 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) r9_10 (r10_6 G r6_10) (r6_7 G) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                      · rcases e1 G with r0_3|b0_3
                        · rcases e59 G with r9_11|b9_11
                          · exact Or.inl (fast9 94848027758625 0 1 8 9 11 10 6 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) r9_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_3 G r3_7) (r3_0 G r0_3))
                          · rcases e23 G with r2_7|b2_7
                            · exact b910_49 G r0_2 r4_6 b1_5 r3_7 r1_8 b4_9 b5_8 b5_9 r6_10 b8_11 b9_10 r0_3 b9_11 r2_7
                            · exact b910_50 G r0_2 r4_6 b1_5 r3_7 r1_8 b4_9 b5_8 b5_9 r6_10 b8_11 b9_10 r0_3 b9_11 b2_7
                        · exact b910_51 G r0_2 r4_6 b1_5 r3_7 r1_8 b4_9 b5_8 b5_9 r6_10 b8_11 b9_10 b0_3
                  · rcases e9 G with r0_11|b0_11
                    · rcases e27 G with r2_11|b2_11
                      · exact b910_52 G r0_2 r4_6 b1_5 r3_7 r1_8 b4_9 b5_8 b5_9 b6_10 r0_11 r2_11
                      · exact b910_53 G r0_2 r4_6 b1_5 r3_7 r1_8 b4_9 b5_8 b5_9 b6_10 r0_11 b2_11
                    · exact b910_54 G r0_2 r4_6 b1_5 r3_7 r1_8 b4_9 b5_8 b5_9 b6_10 b0_11
          · rcases e46 G with r5_10|b5_10
            · rcases e9 G with r0_11|b0_11
              · exact Or.inl (fast9 167126932795905 0 2 3 7 6 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_10 (r10_11 G) (r11_0 G r0_11))
              · rcases e18 G with r1_10|b1_10
                · exact Or.inl (fast9 3300519151905 0 1 10 5 4 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_5 G r5_10) (r5_4 G) r4_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                · rcases e25 G with r2_9|b2_9
                  · rcases e56 G with r8_10|b8_10
                    · exact Or.inl (fast9 8350295466240 2 3 7 6 4 5 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_10 (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9))
                    · rcases e59 G with r9_11|b9_11
                      · exact Or.inl (fast9 149053424083200 2 3 7 6 4 5 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_10 (r10_11 G) (r11_9 G r9_11) (r9_2 G r2_9))
                      · rcases e37 G with r4_7|b4_7
                        · rcases e57 G with r8_11|b8_11
                          · exact Or.inl (fast9 130396017926400 2 3 7 4 5 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_4 G r4_7) (r4_5 G) r5_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_2 G r2_9))
                          · rcases e19 G with r1_11|b1_11
                            · exact Or.inl (fast9 57176489363745 0 1 11 10 5 4 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) r4_7 (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                            · rcases e49 G with r6_9|b6_9
                              · exact b910_55 G r0_2 r4_6 b1_5 r3_7 b1_8 r5_10 b0_11 b1_10 r2_9 b8_10 b9_11 r4_7 b8_11 b1_11 r6_9
                              · exact b910_56 G r0_2 r4_6 b1_5 r3_7 b1_8 r5_10 b0_11 b1_10 r2_9 b8_10 b9_11 r4_7 b8_11 b1_11 b6_9
                        · exact b910_57 G r0_2 r4_6 b1_5 r3_7 b1_8 r5_10 b0_11 b1_10 r2_9 b8_10 b9_11 b4_7
                  · rcases e34 G with r3_10|b3_10
                    · exact b910_58 G r0_2 r4_6 b1_5 r3_7 b1_8 r5_10 b0_11 b1_10 b2_9 r3_10
                    · exact b910_59 G r0_2 r4_6 b1_5 r3_7 b1_8 r5_10 b0_11 b1_10 b2_9 b3_10
            · rcases e59 G with r9_11|b9_11
              · rcases e18 G with r1_10|b1_10
                · exact b910_60 G r0_2 r4_6 b1_5 r3_7 b1_8 b5_10 r9_11 r1_10
                · rcases e38 G with r4_8|b4_8
                  · exact b910_61 G r0_2 r4_6 b1_5 r3_7 b1_8 b5_10 r9_11 b1_10 r4_8
                  · rcases e53 G with r7_9|b7_9
                    · rcases e22 G with r2_6|b2_6
                      · rcases e44 G with r5_8|b5_8
                        · rcases e12 G with r1_4|b1_4
                          · exact Or.inl (fast9 435675171105 0 1 4 5 8 9 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_8 (r8_9 G) (r9_7 G r7_9) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                          · rcases e34 G with r3_10|b3_10
                            · exact Or.inl (fast9 74036805116160 2 3 10 11 9 8 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_11 G) (r11_9 G r9_11) (r9_8 G) (r8_5 G r5_8) (r5_4 G) r4_6 (r6_2 G r2_6))
                            · rcases e55 G with r7_11|b7_11
                              · exact Or.inl (fast9 70739075539200 2 3 7 11 9 8 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 r7_11 (r11_9 G r9_11) (r9_8 G) (r8_5 G r5_8) (r5_4 G) r4_6 (r6_2 G r2_6))
                              · rcases e4 G with r0_6|b0_6
                                · exact Or.inl (fast9 370599801345 0 2 3 7 9 8 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 r7_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) r4_6 (r6_0 G r0_6))
                                · rcases e7 G with r0_9|b0_9
                                  · exact Or.inl (fast9 654000402945 0 2 3 7 6 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_8 (r8_9 G) (r9_0 G r0_9))
                                  · exact Or.inr (fast10 76592998514785 0 6 7 11 10 1 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_6 (b6_7 G) b7_11 (b11_10 G) (b10_1 G b1_10) b1_5 (b5_4 G) b4_8 (b8_9 G) (b9_0 G b0_9))
                        · rcases e47 G with r5_11|b5_11
                          · exact b910_62 G r0_2 r4_6 b1_5 r3_7 b1_8 b5_10 r9_11 b1_10 b4_8 r7_9 r2_6 b5_8 r5_11
                          · rcases e1 G with r0_3|b0_3
                            · rcases e40 G with r4_10|b4_10
                              · exact b910_63 G r0_2 r4_6 b1_5 r3_7 b1_8 b5_10 r9_11 b1_10 b4_8 r7_9 r2_6 b5_8 b5_11 r0_3 r4_10
                              · rcases e7 G with r0_9|b0_9
                                · exact b910_64 G r0_2 r4_6 b1_5 r3_7 b1_8 b5_10 r9_11 b1_10 b4_8 r7_9 r2_6 b5_8 b5_11 r0_3 b4_10 r0_9
                                · exact b910_65 G r0_2 r4_6 b1_5 r3_7 b1_8 b5_10 r9_11 b1_10 b4_8 r7_9 r2_6 b5_8 b5_11 r0_3 b4_10 b0_9
                            · exact b910_66 G r0_2 r4_6 b1_5 r3_7 b1_8 b5_10 r9_11 b1_10 b4_8 r7_9 r2_6 b5_8 b5_11 b0_3
                      · exact b910_67 G r0_2 r4_6 b1_5 r3_7 b1_8 b5_10 r9_11 b1_10 b4_8 r7_9 b2_6
                    · rcases e9 G with r0_11|b0_11
                      · rcases e22 G with r2_6|b2_6
                        · rcases e1 G with r0_3|b0_3
                          · exact b910_68 G r0_2 r4_6 b1_5 r3_7 b1_8 b5_10 r9_11 b1_10 b4_8 b7_9 r0_11 r2_6 r0_3
                          · exact b910_69 G r0_2 r4_6 b1_5 r3_7 b1_8 b5_10 r9_11 b1_10 b4_8 b7_9 r0_11 r2_6 b0_3
                        · exact b910_70 G r0_2 r4_6 b1_5 r3_7 b1_8 b5_10 r9_11 b1_10 b4_8 b7_9 r0_11 b2_6
                      · exact b910_71 G r0_2 r4_6 b1_5 r3_7 b1_8 b5_10 r9_11 b1_10 b4_8 b7_9 b0_11
              · rcases e2 G with r0_4|b0_4
                · rcases e22 G with r2_6|b2_6
                  · rcases e17 G with r1_9|b1_9
                    · rcases e52 G with r7_8|b7_8
                      · exact Or.inl (fast9 224815310625 0 1 9 8 7 3 2 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_7 G r7_8) (r7_3 G r3_7) (r3_2 G) r2_6 (r6_4 G r4_6) (r4_0 G r0_4))
                      · rcases e1 G with r0_3|b0_3
                        · rcases e44 G with r5_8|b5_8
                          · exact Or.inl (fast9 223461414945 0 1 9 8 5 4 6 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) r4_6 (r6_2 G r2_6) (r2_3 G) (r3_0 G r0_3))
                          · rcases e38 G with r4_8|b4_8
                            · exact Or.inl (fast9 225318373665 0 1 9 8 4 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_4 G r4_8) r4_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                            · rcases e50 G with r6_10|b6_10
                              · exact b910_72 G r0_2 r4_6 b1_5 r3_7 b1_8 b5_10 b9_11 r0_4 r2_6 r1_9 b7_8 r0_3 b5_8 b4_8 r6_10
                              · exact b910_73 G r0_2 r4_6 b1_5 r3_7 b1_8 b5_10 b9_11 r0_4 r2_6 r1_9 b7_8 r0_3 b5_8 b4_8 b6_10
                        · exact b910_74 G r0_2 r4_6 b1_5 r3_7 b1_8 b5_10 b9_11 r0_4 r2_6 r1_9 b7_8 b0_3
                    · rcases e1 G with r0_3|b0_3
                      · rcases e47 G with r5_11|b5_11
                        · exact b910_75 G r0_2 r4_6 b1_5 r3_7 b1_8 b5_10 b9_11 r0_4 r2_6 b1_9 r0_3 r5_11
                        · rcases e37 G with r4_7|b4_7
                          · rcases e18 G with r1_10|b1_10
                            · exact b910_76 G r0_2 r4_6 b1_5 r3_7 b1_8 b5_10 b9_11 r0_4 r2_6 b1_9 r0_3 b5_11 r4_7 r1_10
                            · rcases e19 G with r1_11|b1_11
                              · exact b910_77 G r0_2 r4_6 b1_5 r3_7 b1_8 b5_10 b9_11 r0_4 r2_6 b1_9 r0_3 b5_11 r4_7 b1_10 r1_11
                              · rcases e24 G with r2_8|b2_8
                                · rcases e45 G with r5_9|b5_9
                                  · exact Or.inl (fast9 290033406465 0 2 8 9 5 4 6 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_6 (r6_7 G) (r7_3 G r3_7) (r3_0 G r0_3))
                                  · rcases e49 G with r6_9|b6_9
                                    · exact b910_78 G r0_2 r4_6 b1_5 r3_7 b1_8 b5_10 b9_11 r0_4 r2_6 b1_9 r0_3 b5_11 r4_7 b1_10 b1_11 r2_8 b5_9 r6_9
                                    · exact b910_79 G r0_2 r4_6 b1_5 r3_7 b1_8 b5_10 b9_11 r0_4 r2_6 b1_9 r0_3 b5_11 r4_7 b1_10 b1_11 r2_8 b5_9 b6_9
                                · rcases e54 G with r7_10|b7_10
                                  · exact b910_80 G r0_2 r4_6 b1_5 r3_7 b1_8 b5_10 b9_11 r0_4 r2_6 b1_9 r0_3 b5_11 r4_7 b1_10 b1_11 b2_8 r7_10
                                  · exact b910_81 G r0_2 r4_6 b1_5 r3_7 b1_8 b5_10 b9_11 r0_4 r2_6 b1_9 r0_3 b5_11 r4_7 b1_10 b1_11 b2_8 b7_10
                          · rcases e24 G with r2_8|b2_8
                            · exact b910_82 G r0_2 r4_6 b1_5 r3_7 b1_8 b5_10 b9_11 r0_4 r2_6 b1_9 r0_3 b5_11 b4_7 r2_8
                            · exact b910_83 G r0_2 r4_6 b1_5 r3_7 b1_8 b5_10 b9_11 r0_4 r2_6 b1_9 r0_3 b5_11 b4_7 b2_8
                      · rcases e52 G with r7_8|b7_8
                        · rcases e20 G with r2_4|b2_4
                          · rcases e58 G with r9_10|b9_10
                            · exact b910_84 G r0_2 r4_6 b1_5 r3_7 b1_8 b5_10 b9_11 r0_4 r2_6 b1_9 b0_3 r7_8 r2_4 r9_10
                            · rcases e27 G with r2_11|b2_11
                              · rcases e18 G with r1_10|b1_10
                                · exact Or.inl (fast9 73669292942625 0 1 10 11 2 3 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
                                · rcases e45 G with r5_9|b5_9
                                  · exact b910_85 G r0_2 r4_6 b1_5 r3_7 b1_8 b5_10 b9_11 r0_4 r2_6 b1_9 b0_3 r7_8 r2_4 b9_10 r2_11 b1_10 r5_9
                                  · exact b910_86 G r0_2 r4_6 b1_5 r3_7 b1_8 b5_10 b9_11 r0_4 r2_6 b1_9 b0_3 r7_8 r2_4 b9_10 r2_11 b1_10 b5_9
                              · rcases e39 G with r4_9|b4_9
                                · rcases e48 G with r6_8|b6_8
                                  · rcases e41 G with r4_11|b4_11
                                    · rcases e18 G with r1_10|b1_10
                                      · exact Or.inl (fast9 73669259135265 0 1 10 11 4 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_4 G r4_11) r4_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                                      · rcases e56 G with r8_10|b8_10
                                        · exact Or.inl (fast9 148460997784065 0 2 3 7 6 8 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 (r7_6 G) r6_8 r8_10 (r10_11 G) (r11_4 G r4_11) (r4_0 G r0_4))
                                        · rcases e12 G with r1_4|b1_4
                                          · exact Or.inl (fast9 298332686625 0 1 4 9 8 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                                          · exact Or.inr (fast10 146741857069345 0 1 4 5 10 8 9 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_10 (b10_8 G b8_10) (b8_9 G) b9_11 (b11_2 G b2_11) (b2_3 G) (b3_0 G b0_3))
                                    · exact Or.inr (fast10 146522816096545 0 1 8 9 10 5 4 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_10 (b10_5 G b5_10) (b5_4 G) b4_11 (b11_2 G b2_11) (b2_3 G) (b3_0 G b0_3))
                                  · rcases e54 G with r7_10|b7_10
                                    · rcases e42 G with r5_6|b5_6
                                      · rcases e57 G with r8_11|b8_11
                                        · exact Or.inl (fast9 111631569334785 0 2 3 7 10 11 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 r7_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_4 G r4_9) (r4_0 G r0_4))
                                        · rcases e15 G with r1_7|b1_7
                                          · exact Or.inl (fast9 361724512545 0 1 7 8 9 4 5 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) r5_6 (r6_2 G r2_6) (r2_0 G r0_2))
                                          · exact Or.inr (fast10 148868733905185 0 1 7 6 8 9 10 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_8 (b8_9 G) b9_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) (b3_0 G b0_3))
                                      · exact Or.inr (fast10 148867931744545 0 1 5 6 8 9 10 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_6 b6_8 (b8_9 G) b9_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) (b3_0 G b0_3))
                                    · exact Or.inr (fast10 148659102591265 0 1 9 8 6 7 10 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) b7_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) (b3_0 G b0_3))
                                · exact Or.inr (fast10 148721839221025 0 1 8 9 4 5 10 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) (b3_0 G b0_3))
                          · exact Or.inr (fast10 94845770705185 0 1 8 9 11 10 5 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_2 G b2_4) (b2_3 G) (b3_0 G b0_3))
                        · exact b910_87 G r0_2 r4_6 b1_5 r3_7 b1_8 b5_10 b9_11 r0_4 r2_6 b1_9 b0_3 b7_8
                  · rcases e32 G with r3_8|b3_8
                    · exact b910_88 G r0_2 r4_6 b1_5 r3_7 b1_8 b5_10 b9_11 r0_4 b2_6 r3_8
                    · exact b910_89 G r0_2 r4_6 b1_5 r3_7 b1_8 b5_10 b9_11 r0_4 b2_6 b3_8
                · rcases e32 G with r3_8|b3_8
                  · rcases e50 G with r6_10|b6_10
                    · rcases e53 G with r7_9|b7_9
                      · exact b910_90 G r0_2 r4_6 b1_5 r3_7 b1_8 b5_10 b9_11 b0_4 r3_8 r6_10 r7_9
                      · rcases e27 G with r2_11|b2_11
                        · exact b910_91 G r0_2 r4_6 b1_5 r3_7 b1_8 b5_10 b9_11 b0_4 r3_8 r6_10 b7_9 r2_11
                        · exact b910_92 G r0_2 r4_6 b1_5 r3_7 b1_8 b5_10 b9_11 b0_4 r3_8 r6_10 b7_9 b2_11
                    · exact b910_93 G r0_2 r4_6 b1_5 r3_7 b1_8 b5_10 b9_11 b0_4 r3_8 b6_10
                  · rcases e20 G with r2_4|b2_4
                    · rcases e51 G with r6_11|b6_11
                      · rcases e54 G with r7_10|b7_10
                        · exact b910_94 G r0_2 r4_6 b1_5 r3_7 b1_8 b5_10 b9_11 b0_4 b3_8 r2_4 r6_11 r7_10
                        · exact b910_95 G r0_2 r4_6 b1_5 r3_7 b1_8 b5_10 b9_11 b0_4 b3_8 r2_4 r6_11 b7_10
                      · exact b910_96 G r0_2 r4_6 b1_5 r3_7 b1_8 b5_10 b9_11 b0_4 b3_8 r2_4 b6_11
                    · exact Or.inr (fast10 92801362200865 0 1 5 10 11 9 8 3 2 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_4 (b4_0 G b0_4))
        · rcases e56 G with r8_10|b8_10
          · rcases e7 G with r0_9|b0_9
            · rcases e47 G with r5_11|b5_11
              · exact b910_97 G r0_2 r4_6 b1_5 b3_7 r8_10 r0_9 r5_11
              · rcases e55 G with r7_11|b7_11
                · exact b910_98 G r0_2 r4_6 b1_5 b3_7 r8_10 r0_9 b5_11 r7_11
                · rcases e25 G with r2_9|b2_9
                  · rcases e15 G with r1_7|b1_7
                    · exact b910_99 G r0_2 r4_6 b1_5 b3_7 r8_10 r0_9 b5_11 b7_11 r2_9 r1_7
                    · rcases e20 G with r2_4|b2_4
                      · rcases e54 G with r7_10|b7_10
                        · exact b910_100 G r0_2 r4_6 b1_5 b3_7 r8_10 r0_9 b5_11 b7_11 r2_9 b1_7 r2_4 r7_10
                        · rcases e51 G with r6_11|b6_11
                          · exact b910_101 G r0_2 r4_6 b1_5 b3_7 r8_10 r0_9 b5_11 b7_11 r2_9 b1_7 r2_4 b7_10 r6_11
                          · rcases e33 G with r3_9|b3_9
                            · rcases e46 G with r5_10|b5_10
                              · exact b910_102 G r0_2 r4_6 b1_5 b3_7 r8_10 r0_9 b5_11 b7_11 r2_9 b1_7 r2_4 b7_10 b6_11 r3_9 r5_10
                              · rcases e2 G with r0_4|b0_4
                                · rcases e19 G with r1_11|b1_11
                                  · exact Or.inl (fast9 57608396961825 0 1 11 10 8 9 3 2 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_4 (r4_0 G r0_4))
                                  · rcases e49 G with r6_9|b6_9
                                    · exact b910_103 G r0_2 r4_6 b1_5 b3_7 r8_10 r0_9 b5_11 b7_11 r2_9 b1_7 r2_4 b7_10 b6_11 r3_9 b5_10 r0_4 b1_11 r6_9
                                    · exact b910_104 G r0_2 r4_6 b1_5 b3_7 r8_10 r0_9 b5_11 b7_11 r2_9 b1_7 r2_4 b7_10 b6_11 r3_9 b5_10 r0_4 b1_11 b6_9
                                · exact b910_105 G r0_2 r4_6 b1_5 b3_7 r8_10 r0_9 b5_11 b7_11 r2_9 b1_7 r2_4 b7_10 b6_11 r3_9 b5_10 b0_4
                            · exact b910_106 G r0_2 r4_6 b1_5 b3_7 r8_10 r0_9 b5_11 b7_11 r2_9 b1_7 r2_4 b7_10 b6_11 b3_9
                      · rcases e50 G with r6_10|b6_10
                        · exact b910_107 G r0_2 r4_6 b1_5 b3_7 r8_10 r0_9 b5_11 b7_11 r2_9 b1_7 b2_4 r6_10
                        · exact b910_108 G r0_2 r4_6 b1_5 b3_7 r8_10 r0_9 b5_11 b7_11 r2_9 b1_7 b2_4 b6_10
                  · rcases e50 G with r6_10|b6_10
                    · rcases e38 G with r4_8|b4_8
                      · exact b910_109 G r0_2 r4_6 b1_5 b3_7 r8_10 r0_9 b5_11 b7_11 b2_9 r6_10 r4_8
                      · exact b910_110 G r0_2 r4_6 b1_5 b3_7 r8_10 r0_9 b5_11 b7_11 b2_9 r6_10 b4_8
                    · exact b910_111 G r0_2 r4_6 b1_5 b3_7 r8_10 r0_9 b5_11 b7_11 b2_9 b6_10
            · rcases e20 G with r2_4|b2_4
              · rcases e51 G with r6_11|b6_11
                · rcases e17 G with r1_9|b1_9
                  · exact Or.inl (fast9 111274130671905 0 1 9 8 10 11 6 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_11 G) (r11_6 G r6_11) (r6_4 G r4_6) (r4_2 G r2_4) (r2_0 G r0_2))
                  · rcases e33 G with r3_9|b3_9
                    · exact b910_112 G r0_2 r4_6 b1_5 b3_7 r8_10 b0_9 r2_4 r6_11 b1_9 r3_9
                    · rcases e41 G with r4_11|b4_11
                      · rcases e16 G with r1_8|b1_8
                        · exact b910_113 G r0_2 r4_6 b1_5 b3_7 r8_10 b0_9 r2_4 r6_11 b1_9 b3_9 r4_11 r1_8
                        · rcases e15 G with r1_7|b1_7
                          · exact b910_114 G r0_2 r4_6 b1_5 b3_7 r8_10 b0_9 r2_4 r6_11 b1_9 b3_9 r4_11 b1_8 r1_7
                          · rcases e47 G with r5_11|b5_11
                            · rcases e32 G with r3_8|b3_8
                              · exact b910_115 G r0_2 r4_6 b1_5 b3_7 r8_10 b0_9 r2_4 r6_11 b1_9 b3_9 r4_11 b1_8 b1_7 r5_11 r3_8
                              · rcases e22 G with r2_6|b2_6
                                · rcases e53 G with r7_9|b7_9
                                  · exact Or.inl (fast9 76375410213120 2 4 5 11 10 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_4 (r4_5 G) r5_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_2 G r2_6))
                                  · rcases e9 G with r0_11|b0_11
                                    · exact b910_116 G r0_2 r4_6 b1_5 b3_7 r8_10 b0_9 r2_4 r6_11 b1_9 b3_9 r4_11 b1_8 b1_7 r5_11 b3_8 r2_6 b7_9 r0_11
                                    · exact b910_117 G r0_2 r4_6 b1_5 b3_7 r8_10 b0_9 r2_4 r6_11 b1_9 b3_9 r4_11 b1_8 b1_7 r5_11 b3_8 r2_6 b7_9 b0_11
                                · exact b910_118 G r0_2 r4_6 b1_5 b3_7 r8_10 b0_9 r2_4 r6_11 b1_9 b3_9 r4_11 b1_8 b1_7 r5_11 b3_8 b2_6
                            · exact b910_119 G r0_2 r4_6 b1_5 b3_7 r8_10 b0_9 r2_4 r6_11 b1_9 b3_9 r4_11 b1_8 b1_7 b5_11
                      · exact b910_120 G r0_2 r4_6 b1_5 b3_7 r8_10 b0_9 r2_4 r6_11 b1_9 b3_9 b4_11
                · rcases e32 G with r3_8|b3_8
                  · rcases e40 G with r4_10|b4_10
                    · rcases e15 G with r1_7|b1_7
                      · exact Or.inl (fast9 6628007315745 0 1 7 6 4 10 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) r4_10 (r10_8 G r8_10) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                      · rcases e46 G with r5_10|b5_10
                        · exact b910_121 G r0_2 r4_6 b1_5 b3_7 r8_10 b0_9 r2_4 b6_11 r3_8 r4_10 b1_7 r5_10
                        · exact b910_122 G r0_2 r4_6 b1_5 b3_7 r8_10 b0_9 r2_4 b6_11 r3_8 r4_10 b1_7 b5_10
                    · exact b910_123 G r0_2 r4_6 b1_5 b3_7 r8_10 b0_9 r2_4 b6_11 r3_8 b4_10
                  · exact b910_124 G r0_2 r4_6 b1_5 b3_7 r8_10 b0_9 r2_4 b6_11 b3_8
              · rcases e48 G with r6_8|b6_8
                · rcases e51 G with r6_11|b6_11
                  · rcases e32 G with r3_8|b3_8
                    · exact b910_125 G r0_2 r4_6 b1_5 b3_7 r8_10 b0_9 b2_4 r6_8 r6_11 r3_8
                    · exact b910_126 G r0_2 r4_6 b1_5 b3_7 r8_10 b0_9 b2_4 r6_8 r6_11 b3_8
                  · exact b910_127 G r0_2 r4_6 b1_5 b3_7 r8_10 b0_9 b2_4 r6_8 b6_11
                · exact Or.inr (fast10 727866172705 0 1 5 4 2 3 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_7 (b7_6 G) b6_8 (b8_9 G) (b9_0 G b0_9))
          · rcases e7 G with r0_9|b0_9
            · rcases e20 G with r2_4|b2_4
              · rcases e51 G with r6_11|b6_11
                · rcases e18 G with r1_10|b1_10
                  · exact b910_128 G r0_2 r4_6 b1_5 b3_7 b8_10 r0_9 r2_4 r6_11 r1_10
                  · rcases e52 G with r7_8|b7_8
                    · exact b910_129 G r0_2 r4_6 b1_5 b3_7 b8_10 r0_9 r2_4 r6_11 b1_10 r7_8
                    · rcases e27 G with r2_11|b2_11
                      · rcases e44 G with r5_8|b5_8
                        · exact b910_130 G r0_2 r4_6 b1_5 b3_7 b8_10 r0_9 r2_4 r6_11 b1_10 b7_8 r2_11 r5_8
                        · rcases e4 G with r0_6|b0_6
                          · rcases e45 G with r5_9|b5_9
                            · exact b910_131 G r0_2 r4_6 b1_5 b3_7 b8_10 r0_9 r2_4 r6_11 b1_10 b7_8 r2_11 b5_8 r0_6 r5_9
                            · rcases e35 G with r3_11|b3_11
                              · exact b910_132 G r0_2 r4_6 b1_5 b3_7 b8_10 r0_9 r2_4 r6_11 b1_10 b7_8 r2_11 b5_8 r0_6 b5_9 r3_11
                              · exact b910_133 G r0_2 r4_6 b1_5 b3_7 b8_10 r0_9 r2_4 r6_11 b1_10 b7_8 r2_11 b5_8 r0_6 b5_9 b3_11
                          · exact b910_134 G r0_2 r4_6 b1_5 b3_7 b8_10 r0_9 r2_4 r6_11 b1_10 b7_8 r2_11 b5_8 b0_6
                      · exact b910_135 G r0_2 r4_6 b1_5 b3_7 b8_10 r0_9 r2_4 r6_11 b1_10 b7_8 b2_11
                · rcases e45 G with r5_9|b5_9
                  · rcases e15 G with r1_7|b1_7
                    · exact b910_136 G r0_2 r4_6 b1_5 b3_7 b8_10 r0_9 r2_4 b6_11 r5_9 r1_7
                    · rcases e28 G with r3_4|b3_4
                      · rcases e25 G with r2_9|b2_9
                        · rcases e54 G with r7_10|b7_10
                          · exact b910_137 G r0_2 r4_6 b1_5 b3_7 b8_10 r0_9 r2_4 b6_11 r5_9 b1_7 r3_4 r2_9 r7_10
                          · rcases e55 G with r7_11|b7_11
                            · exact b910_138 G r0_2 r4_6 b1_5 b3_7 b8_10 r0_9 r2_4 b6_11 r5_9 b1_7 r3_4 r2_9 b7_10 r7_11
                            · rcases e1 G with r0_3|b0_3
                              · exact b910_139 G r0_2 r4_6 b1_5 b3_7 b8_10 r0_9 r2_4 b6_11 r5_9 b1_7 r3_4 r2_9 b7_10 b7_11 r0_3
                              · exact b910_140 G r0_2 r4_6 b1_5 b3_7 b8_10 r0_9 r2_4 b6_11 r5_9 b1_7 r3_4 r2_9 b7_10 b7_11 b0_3
                        · exact b910_141 G r0_2 r4_6 b1_5 b3_7 b8_10 r0_9 r2_4 b6_11 r5_9 b1_7 r3_4 b2_9
                      · exact b910_142 G r0_2 r4_6 b1_5 b3_7 b8_10 r0_9 r2_4 b6_11 r5_9 b1_7 b3_4
                  · exact b910_143 G r0_2 r4_6 b1_5 b3_7 b8_10 r0_9 r2_4 b6_11 b5_9
              · rcases e19 G with r1_11|b1_11
                · rcases e49 G with r6_9|b6_9
                  · rcases e51 G with r6_11|b6_11
                    · rcases e29 G with r3_5|b3_5
                      · rcases e52 G with r7_8|b7_8
                        · exact Or.inl (fast9 654819275265 0 2 3 5 4 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_5 (r5_4 G) r4_6 (r6_7 G) r7_8 (r8_9 G) (r9_0 G r0_9))
                        · rcases e9 G with r0_11|b0_11
                          · rcases e58 G with r9_10|b9_10
                            · exact Or.inl (fast9 167606908957185 0 2 3 5 4 6 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_5 (r5_4 G) r4_6 r6_9 r9_10 (r10_11 G) (r11_0 G r0_11))
                            · rcases e8 G with r0_10|b0_10
                              · rcases e32 G with r3_8|b3_8
                                · exact Or.inl (fast9 53429466918945 0 1 11 6 4 5 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_6 G r6_11) (r6_4 G r4_6) (r4_5 G) (r5_3 G r3_5) r3_8 (r8_9 G) (r9_0 G r0_9))
                                · rcases e55 G with r7_11|b7_11
                                  · exact Or.inl (fast9 52777723529505 0 1 11 7 6 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
                                  · rcases e14 G with r1_6|b1_6
                                    · exact Or.inl (fast9 150633198203505 0 2 3 5 4 6 1 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_5 (r5_4 G) r4_6 (r6_1 G r1_6) r1_11 (r11_10 G) (r10_0 G r0_10))
                                    · exact Or.inr (fast10 148462425560080 1 5 4 2 3 8 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_8 b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_1 G b1_6))
                              · exact Or.inr (fast10 11649833788705 0 1 5 4 2 3 7 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_7 b7_8 (b8_9 G) b9_10 (b10_0 G b0_10))
                          · exact Or.inr (fast10 185853707314465 0 1 5 4 2 3 7 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_7 b7_8 b8_10 (b10_11 G) (b11_0 G b0_11))
                      · rcases e50 G with r6_10|b6_10
                        · rcases e44 G with r5_8|b5_8
                          · exact Or.inl (fast9 57827531292705 0 1 11 10 6 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_6 G r6_10) (r6_4 G r4_6) (r4_5 G) r5_8 (r8_9 G) (r9_0 G r0_9))
                          · rcases e32 G with r3_8|b3_8
                            · exact Or.inl (fast9 57617070197025 0 1 11 10 6 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_6 G r6_10) r6_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                            · rcases e55 G with r7_11|b7_11
                              · rcases e28 G with r3_4|b3_4
                                · exact b910_144 G r0_2 r4_6 b1_5 b3_7 b8_10 r0_9 b2_4 r1_11 r6_9 r6_11 b3_5 r6_10 b5_8 b3_8 r7_11 r3_4
                                · exact b910_145 G r0_2 r4_6 b1_5 b3_7 b8_10 r0_9 b2_4 r1_11 r6_9 r6_11 b3_5 r6_10 b5_8 b3_8 r7_11 b3_4
                              · exact b910_146 G r0_2 r4_6 b1_5 b3_7 b8_10 r0_9 b2_4 r1_11 r6_9 r6_11 b3_5 r6_10 b5_8 b3_8 b7_11
                        · exact b910_147 G r0_2 r4_6 b1_5 b3_7 b8_10 r0_9 b2_4 r1_11 r6_9 r6_11 b3_5 b6_10
                    · rcases e16 G with r1_8|b1_8
                      · rcases e45 G with r5_9|b5_9
                        · rcases e54 G with r7_10|b7_10
                          · exact Or.inl (fast9 57794531622945 0 1 11 10 7 6 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_9 (r9_0 G r0_9))
                          · rcases e4 G with r0_6|b0_6
                            · rcases e8 G with r0_10|b0_10
                              · exact Or.inl (fast9 151002498138225 0 6 4 5 9 8 1 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_4 G r4_6) (r4_5 G) r5_9 (r9_8 G) (r8_1 G r1_8) r1_11 (r11_10 G) (r10_0 G r0_10))
                              · exact Or.inr (fast10 169326807377185 0 1 5 4 2 3 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_7 (b7_6 G) b6_11 (b11_10 G) (b10_0 G b0_10))
                            · exact Or.inr (fast10 167127817676065 0 1 5 4 2 3 7 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_7 b7_10 (b10_11 G) (b11_6 G b6_11) (b6_0 G b0_6))
                        · exact Or.inr (fast10 95138703089920 2 3 7 6 11 10 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 (b7_6 G) b6_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_2 G b2_4))
                      · exact Or.inr (fast10 150677773046800 1 5 4 2 3 7 6 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_7 (b7_6 G) b6_11 (b11_10 G) (b10_8 G b8_10) (b8_1 G b1_8))
                  · exact b910_148 G r0_2 r4_6 b1_5 b3_7 b8_10 r0_9 b2_4 r1_11 b6_9
                · rcases e53 G with r7_9|b7_9
                  · rcases e48 G with r6_8|b6_8
                    · rcases e51 G with r6_11|b6_11
                      · exact b910_149 G r0_2 r4_6 b1_5 b3_7 b8_10 r0_9 b2_4 b1_11 r7_9 r6_8 r6_11
                      · rcases e16 G with r1_8|b1_8
                        · rcases e45 G with r5_9|b5_9
                          · rcases e8 G with r0_10|b0_10
                            · rcases e28 G with r3_4|b3_4
                              · exact Or.inl (fast9 289206143265 0 1 8 9 7 6 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_4 G r4_6) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
                              · rcases e25 G with r2_9|b2_9
                                · rcases e47 G with r5_11|b5_11
                                  · exact Or.inl (fast9 151059711393825 0 1 8 6 7 9 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_6 G r6_8) (r6_7 G) r7_9 (r9_5 G r5_9) r5_11 (r11_10 G) (r10_0 G r0_10))
                                  · rcases e33 G with r3_9|b3_9
                                    · exact Or.inl (fast9 493995002145 0 1 8 6 4 5 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_6 G r6_8) (r6_4 G r4_6) (r4_5 G) r5_9 (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
                                    · rcases e52 G with r7_8|b7_8
                                      · exact Or.inl (fast9 563806079265 0 1 8 7 6 4 5 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_7 G r7_8) (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_9 (r9_2 G r2_9) (r2_0 G r0_2))
                                      · exact Or.inr (fast10 176366542869520 1 5 4 2 3 9 8 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) b6_11 (b11_1 G b1_11))
                                · rcases e15 G with r1_7|b1_7
                                  · rcases e29 G with r3_5|b3_5
                                    · exact Or.inl (fast9 434671487265 0 1 7 6 8 9 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_8 (r8_9 G) (r9_5 G r5_9) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
                                    · exact Or.inr (fast10 132668690940160 2 4 5 3 7 6 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b2_4 (b4_5 G) (b5_3 G b3_5) b3_7 (b7_6 G) b6_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9))
                                  · exact Or.inr (fast10 148806274581520 1 5 4 2 9 8 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) (b4_2 G b2_4) b2_9 (b9_8 G) b8_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_1 G b1_7))
                            · exact Or.inr (fast10 169326807377185 0 1 5 4 2 3 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_7 (b7_6 G) b6_11 (b11_10 G) (b10_0 G b0_10))
                          · exact Or.inr (fast10 95138703089920 2 3 7 6 11 10 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 (b7_6 G) b6_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_2 G b2_4))
                        · exact Or.inr (fast10 150677773046800 1 5 4 2 3 7 6 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_7 (b7_6 G) b6_11 (b11_10 G) (b10_8 G b8_10) (b8_1 G b1_8))
                    · exact Or.inr (fast10 185853555201040 1 5 4 2 3 7 6 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_7 (b7_6 G) b6_8 b8_10 (b10_11 G) (b11_1 G b1_11))
                  · exact Or.inr (fast10 186334474097680 1 5 4 2 3 7 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_7 b7_9 (b9_8 G) b8_10 (b10_11 G) (b11_1 G b1_11))
            · rcases e35 G with r3_11|b3_11
              · rcases e50 G with r6_10|b6_10
                · rcases e20 G with r2_4|b2_4
                  · rcases e37 G with r4_7|b4_7
                    · exact b910_150 G r0_2 r4_6 b1_5 b3_7 b8_10 b0_9 r3_11 r6_10 r2_4 r4_7
                    · exact b910_151 G r0_2 r4_6 b1_5 b3_7 b8_10 b0_9 r3_11 r6_10 r2_4 b4_7
                  · exact b910_152 G r0_2 r4_6 b1_5 b3_7 b8_10 b0_9 r3_11 r6_10 b2_4
                · rcases e21 G with r2_5|b2_5
                  · rcases e28 G with r3_4|b3_4
                    · rcases e57 G with r8_11|b8_11
                      · exact b910_153 G r0_2 r4_6 b1_5 b3_7 b8_10 b0_9 r3_11 b6_10 r2_5 r3_4 r8_11
                      · exact b910_154 G r0_2 r4_6 b1_5 b3_7 b8_10 b0_9 r3_11 b6_10 r2_5 r3_4 b8_11
                    · exact Or.inr (fast10 9523673976865 0 1 5 4 3 7 6 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) b3_7 (b7_6 G) b6_10 (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                  · exact Or.inr (fast10 9523673715745 0 1 5 2 3 7 6 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_2 G b2_5) (b2_3 G) b3_7 (b7_6 G) b6_10 (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
              · rcases e20 G with r2_4|b2_4
                · rcases e42 G with r5_6|b5_6
                  · rcases e37 G with r4_7|b4_7
                    · rcases e14 G with r1_6|b1_6
                      · exact b910_155 G r0_2 r4_6 b1_5 b3_7 b8_10 b0_9 b3_11 r2_4 r5_6 r4_7 r1_6
                      · exact b910_156 G r0_2 r4_6 b1_5 b3_7 b8_10 b0_9 b3_11 r2_4 r5_6 r4_7 b1_6
                    · exact Or.inr (fast10 132668590415905 0 1 5 4 7 3 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_7 (b7_3 G b3_7) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                  · exact Or.inr (fast10 132668657262625 0 1 5 6 7 3 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_6 (b6_7 G) (b7_3 G b3_7) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                · exact Or.inr (fast10 132667248239905 0 1 5 4 2 3 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
    · rcases e56 G with r8_10|b8_10
      · rcases e17 G with r1_9|b1_9
        · rcases e35 G with r3_11|b3_11
          · rcases e3 G with r0_5|b0_5
            · exact b910_157 G r0_2 b4_6 r8_10 r1_9 r3_11 r0_5
            · rcases e31 G with r3_7|b3_7
              · rcases e50 G with r6_10|b6_10
                · exact Or.inl (fast9 5722876184865 0 1 9 8 10 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_6 G r6_10) (r6_7 G) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                · rcases e4 G with r0_6|b0_6
                  · exact Or.inl (fast9 111276311212065 0 1 9 8 10 11 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_11 G) (r11_3 G r3_11) r3_7 (r7_6 G) (r6_0 G r0_6))
                  · rcases e55 G with r7_11|b7_11
                    · exact Or.inl (fast9 111275891788065 0 1 9 8 10 11 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_11 G) (r11_7 G r7_11) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                    · rcases e16 G with r1_8|b1_8
                      · exact b910_158 G r0_2 b4_6 r8_10 r1_9 r3_11 b0_5 r3_7 b6_10 b0_6 b7_11 r1_8
                      · exact b910_159 G r0_2 b4_6 r8_10 r1_9 r3_11 b0_5 r3_7 b6_10 b0_6 b7_11 b1_8
              · rcases e16 G with r1_8|b1_8
                · rcases e45 G with r5_9|b5_9
                  · exact b910_160 G r0_2 b4_6 r8_10 r1_9 r3_11 b0_5 b3_7 r1_8 r5_9
                  · rcases e10 G with r1_2|b1_2
                    · rcases e54 G with r7_10|b7_10
                      · exact b910_161 G r0_2 b4_6 r8_10 r1_9 r3_11 b0_5 b3_7 r1_8 b5_9 r1_2 r7_10
                      · rcases e57 G with r8_11|b8_11
                        · rcases e50 G with r6_10|b6_10
                          · exact b910_162 G r0_2 b4_6 r8_10 r1_9 r3_11 b0_5 b3_7 r1_8 b5_9 r1_2 b7_10 r8_11 r6_10
                          · exact b910_163 G r0_2 b4_6 r8_10 r1_9 r3_11 b0_5 b3_7 r1_8 b5_9 r1_2 b7_10 r8_11 b6_10
                        · exact b910_164 G r0_2 b4_6 r8_10 r1_9 r3_11 b0_5 b3_7 r1_8 b5_9 r1_2 b7_10 b8_11
                    · exact b910_165 G r0_2 b4_6 r8_10 r1_9 r3_11 b0_5 b3_7 r1_8 b5_9 b1_2
                · rcases e25 G with r2_9|b2_9
                  · rcases e54 G with r7_10|b7_10
                    · exact b910_166 G r0_2 b4_6 r8_10 r1_9 r3_11 b0_5 b3_7 b1_8 r2_9 r7_10
                    · exact b910_167 G r0_2 b4_6 r8_10 r1_9 r3_11 b0_5 b3_7 b1_8 r2_9 b7_10
                  · exact Or.inr (fast10 289787176225 0 1 8 9 2 3 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
          · rcases e29 G with r3_5|b3_5
            · rcases e40 G with r4_10|b4_10
              · exact Or.inl (fast9 5720904206625 0 1 9 8 10 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_4 G r4_10) (r4_5 G) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
              · rcases e47 G with r5_11|b5_11
                · exact Or.inl (fast9 111274020079905 0 1 9 8 10 11 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_11 G) (r11_5 G r5_11) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
                · rcases e52 G with r7_8|b7_8
                  · rcases e42 G with r5_6|b5_6
                    · exact Or.inl (fast9 224788515105 0 1 9 8 7 6 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_5 G r5_6) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
                    · rcases e5 G with r0_7|b0_7
                      · rcases e41 G with r4_11|b4_11
                        · exact Or.inl (fast9 113286477853185 0 2 3 5 4 11 10 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_5 (r5_4 G) r4_11 (r11_10 G) (r10_8 G r8_10) (r8_7 G r7_8) (r7_0 G r0_7))
                        · rcases e12 G with r1_4|b1_4
                          · exact Or.inl (fast9 517816529505 0 2 3 5 4 1 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_5 (r5_4 G) (r4_1 G r1_4) r1_9 (r9_8 G) (r8_7 G r7_8) (r7_0 G r0_7))
                          · rcases e23 G with r2_7|b2_7
                            · exact b910_168 G r0_2 b4_6 r8_10 r1_9 b3_11 r3_5 b4_10 b5_11 r7_8 b5_6 r0_7 b4_11 b1_4 r2_7
                            · exact b910_169 G r0_2 b4_6 r8_10 r1_9 b3_11 r3_5 b4_10 b5_11 r7_8 b5_6 r0_7 b4_11 b1_4 b2_7
                      · exact b910_170 G r0_2 b4_6 r8_10 r1_9 b3_11 r3_5 b4_10 b5_11 r7_8 b5_6 b0_7
                  · rcases e45 G with r5_9|b5_9
                    · rcases e10 G with r1_2|b1_2
                      · exact b910_171 G r0_2 b4_6 r8_10 r1_9 b3_11 r3_5 b4_10 b5_11 b7_8 r5_9 r1_2
                      · exact b910_172 G r0_2 b4_6 r8_10 r1_9 b3_11 r3_5 b4_10 b5_11 b7_8 r5_9 b1_2
                    · exact b910_173 G r0_2 b4_6 r8_10 r1_9 b3_11 r3_5 b4_10 b5_11 b7_8 b5_9
            · rcases e54 G with r7_10|b7_10
              · rcases e30 G with r3_6|b3_6
                · exact Or.inl (fast9 5722624526625 0 1 9 8 10 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_7 G r7_10) (r7_6 G) (r6_3 G r3_6) (r3_2 G) (r2_0 G r0_2))
                · rcases e6 G with r0_8|b0_8
                  · rcases e42 G with r5_6|b5_6
                    · exact b910_174 G r0_2 b4_6 r8_10 r1_9 b3_11 b3_5 r7_10 b3_6 r0_8 r5_6
                    · rcases e22 G with r2_6|b2_6
                      · exact b910_175 G r0_2 b4_6 r8_10 r1_9 b3_11 b3_5 r7_10 b3_6 r0_8 b5_6 r2_6
                      · rcases e52 G with r7_8|b7_8
                        · rcases e41 G with r4_11|b4_11
                          · exact b910_176 G r0_2 b4_6 r8_10 r1_9 b3_11 b3_5 r7_10 b3_6 r0_8 b5_6 b2_6 r7_8 r4_11
                          · rcases e15 G with r1_7|b1_7
                            · rcases e47 G with r5_11|b5_11
                              · exact b910_177 G r0_2 b4_6 r8_10 r1_9 b3_11 b3_5 r7_10 b3_6 r0_8 b5_6 b2_6 r7_8 b4_11 r1_7 r5_11
                              · rcases e34 G with r3_10|b3_10
                                · exact b910_178 G r0_2 b4_6 r8_10 r1_9 b3_11 b3_5 r7_10 b3_6 r0_8 b5_6 b2_6 r7_8 b4_11 r1_7 b5_11 r3_10
                                · rcases e23 G with r2_7|b2_7
                                  · exact b910_179 G r0_2 b4_6 r8_10 r1_9 b3_11 b3_5 r7_10 b3_6 r0_8 b5_6 b2_6 r7_8 b4_11 r1_7 b5_11 b3_10 r2_7
                                  · exact b910_180 G r0_2 b4_6 r8_10 r1_9 b3_11 b3_5 r7_10 b3_6 r0_8 b5_6 b2_6 r7_8 b4_11 r1_7 b5_11 b3_10 b2_7
                            · exact b910_181 G r0_2 b4_6 r8_10 r1_9 b3_11 b3_5 r7_10 b3_6 r0_8 b5_6 b2_6 r7_8 b4_11 b1_7
                        · rcases e39 G with r4_9|b4_9
                          · rcases e59 G with r9_11|b9_11
                            · exact b910_182 G r0_2 b4_6 r8_10 r1_9 b3_11 b3_5 r7_10 b3_6 r0_8 b5_6 b2_6 b7_8 r4_9 r9_11
                            · exact b910_183 G r0_2 b4_6 r8_10 r1_9 b3_11 b3_5 r7_10 b3_6 r0_8 b5_6 b2_6 b7_8 r4_9 b9_11
                          · exact b910_184 G r0_2 b4_6 r8_10 r1_9 b3_11 b3_5 r7_10 b3_6 r0_8 b5_6 b2_6 b7_8 b4_9
                  · rcases e19 G with r1_11|b1_11
                    · rcases e53 G with r7_9|b7_9
                      · exact b910_185 G r0_2 b4_6 r8_10 r1_9 b3_11 b3_5 r7_10 b3_6 b0_8 r1_11 r7_9
                      · exact b910_186 G r0_2 b4_6 r8_10 r1_9 b3_11 b3_5 r7_10 b3_6 b0_8 r1_11 b7_9
                    · exact b910_187 G r0_2 b4_6 r8_10 r1_9 b3_11 b3_5 r7_10 b3_6 b0_8 b1_11
              · rcases e9 G with r0_11|b0_11
                · rcases e24 G with r2_8|b2_8
                  · rcases e25 G with r2_9|b2_9
                    · rcases e28 G with r3_4|b3_4
                      · exact b910_188 G r0_2 b4_6 r8_10 r1_9 b3_11 b3_5 b7_10 r0_11 r2_8 r2_9 r3_4
                      · rcases e15 G with r1_7|b1_7
                        · exact b910_189 G r0_2 b4_6 r8_10 r1_9 b3_11 b3_5 b7_10 r0_11 r2_8 r2_9 b3_4 r1_7
                        · rcases e45 G with r5_9|b5_9
                          · exact b910_190 G r0_2 b4_6 r8_10 r1_9 b3_11 b3_5 b7_10 r0_11 r2_8 r2_9 b3_4 b1_7 r5_9
                          · exact b910_191 G r0_2 b4_6 r8_10 r1_9 b3_11 b3_5 b7_10 r0_11 r2_8 r2_9 b3_4 b1_7 b5_9
                    · rcases e44 G with r5_8|b5_8
                      · rcases e12 G with r1_4|b1_4
                        · exact b910_192 G r0_2 b4_6 r8_10 r1_9 b3_11 b3_5 b7_10 r0_11 r2_8 b2_9 r5_8 r1_4
                        · rcases e4 G with r0_6|b0_6
                          · rcases e37 G with r4_7|b4_7
                            · rcases e7 G with r0_9|b0_9
                              · rcases e28 G with r3_4|b3_4
                                · exact Or.inl (fast9 225637262625 0 1 9 8 2 3 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) r3_4 r4_7 (r7_6 G) (r6_0 G r0_6))
                                · rcases e31 G with r3_7|b3_7
                                  · exact Or.inl (fast9 225223018785 0 1 9 8 5 4 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) r4_7 (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                                  · rcases e57 G with r8_11|b8_11
                                    · rcases e46 G with r5_10|b5_10
                                      · exact Or.inl (fast9 5723201667105 0 1 9 8 10 5 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_5 G r5_10) (r5_4 G) r4_7 (r7_6 G) (r6_0 G r0_6))
                                      · rcases e14 G with r1_6|b1_6
                                        · exact Or.inl (fast9 167156962885665 0 1 6 7 4 5 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_4 G r4_7) (r4_5 G) r5_8 r8_10 (r10_11 G) (r11_0 G r0_11))
                                        · rcases e59 G with r9_11|b9_11
                                          · exact Or.inl (fast9 70598682673185 0 1 9 11 8 5 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 r9_11 (r11_8 G r8_11) (r8_5 G r5_8) (r5_4 G) r4_7 (r7_6 G) (r6_0 G r0_6))
                                          · exact Or.inr (fast10 132356299179280 1 4 5 3 2 9 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_9 b9_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_1 G b1_6))
                                    · exact Or.inr (fast10 149161617137920 2 3 5 4 6 7 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_2 G b2_9))
                              · exact Or.inr (fast10 130430976362785 0 1 4 6 7 10 11 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_9 (b9_0 G b0_9))
                            · exact b910_193 G r0_2 b4_6 r8_10 r1_9 b3_11 b3_5 b7_10 r0_11 r2_8 b2_9 r5_8 b1_4 r0_6 b4_7
                          · rcases e39 G with r4_9|b4_9
                            · rcases e27 G with r2_11|b2_11
                              · exact Or.inl (fast9 148666003491105 0 1 9 4 5 8 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_4 G r4_9) (r4_5 G) r5_8 r8_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
                              · exact Or.inr (fast10 131943983437345 0 1 4 5 3 2 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
                            · exact Or.inr (fast10 132218857153825 0 1 4 9 2 3 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_9 (b9_2 G b2_9) (b2_3 G) b3_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
                      · exact Or.inr (fast10 57901905813760 2 3 11 10 7 6 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_8 (b8_9 G) (b9_2 G b2_9))
                  · exact b910_194 G r0_2 b4_6 r8_10 r1_9 b3_11 b3_5 b7_10 r0_11 b2_8
                · rcases e10 G with r1_2|b1_2
                  · rcases e21 G with r2_5|b2_5
                    · rcases e7 G with r0_9|b0_9
                      · rcases e41 G with r4_11|b4_11
                        · exact Or.inl (fast9 113902537212705 0 1 2 5 4 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_5 (r5_4 G) r4_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                        · rcases e14 G with r1_6|b1_6
                          · exact b910_195 G r0_2 b4_6 r8_10 r1_9 b3_11 b3_5 b7_10 b0_11 r1_2 r2_5 r0_9 b4_11 r1_6
                          · exact b910_196 G r0_2 b4_6 r8_10 r1_9 b3_11 b3_5 b7_10 b0_11 r1_2 r2_5 r0_9 b4_11 b1_6
                      · exact b910_197 G r0_2 b4_6 r8_10 r1_9 b3_11 b3_5 b7_10 b0_11 r1_2 r2_5 b0_9
                    · rcases e32 G with r3_8|b3_8
                      · exact b910_198 G r0_2 b4_6 r8_10 r1_9 b3_11 b3_5 b7_10 b0_11 r1_2 b2_5 r3_8
                      · exact b910_199 G r0_2 b4_6 r8_10 r1_9 b3_11 b3_5 b7_10 b0_11 r1_2 b2_5 b3_8
                  · exact Or.inr (fast10 185819735671585 0 1 2 3 5 4 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
        · rcases e35 G with r3_11|b3_11
          · rcases e13 G with r1_5|b1_5
            · rcases e38 G with r4_8|b4_8
              · exact Or.inl (fast9 129763850357025 0 1 5 4 8 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_8 r8_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
              · rcases e45 G with r5_9|b5_9
                · exact Or.inl (fast9 130038728001825 0 1 5 9 8 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_8 G) r8_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                · rcases e54 G with r7_10|b7_10
                  · rcases e42 G with r5_6|b5_6
                    · exact Or.inl (fast9 129743784544545 0 1 5 6 7 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_6 (r6_7 G) r7_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                    · rcases e23 G with r2_7|b2_7
                      · rcases e39 G with r4_9|b4_9
                        · exact Or.inl (fast9 8068099475745 0 1 5 4 9 8 10 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_8 G) r8_10 (r10_7 G r7_10) (r7_2 G r2_7) (r2_0 G r0_2))
                        · rcases e28 G with r3_4|b3_4
                          · exact Or.inl (fast9 113251848575265 0 1 5 4 3 11 10 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_3 G r3_4) r3_11 (r11_10 G) (r10_7 G r7_10) (r7_2 G r2_7) (r2_0 G r0_2))
                          · rcases e5 G with r0_7|b0_7
                            · exact b910_200 G r0_2 b4_6 r8_10 b1_9 r3_11 r1_5 b4_8 b5_9 r7_10 b5_6 r2_7 b4_9 b3_4 r0_7
                            · exact b910_201 G r0_2 b4_6 r8_10 b1_9 r3_11 r1_5 b4_8 b5_9 r7_10 b5_6 r2_7 b4_9 b3_4 b0_7
                      · exact b910_202 G r0_2 b4_6 r8_10 b1_9 r3_11 r1_5 b4_8 b5_9 r7_10 b5_6 b2_7
                  · rcases e47 G with r5_11|b5_11
                    · rcases e1 G with r0_3|b0_3
                      · exact b910_203 G r0_2 b4_6 r8_10 b1_9 r3_11 r1_5 b4_8 b5_9 b7_10 r5_11 r0_3
                      · exact b910_204 G r0_2 b4_6 r8_10 b1_9 r3_11 r1_5 b4_8 b5_9 b7_10 r5_11 b0_3
                    · exact b910_205 G r0_2 b4_6 r8_10 b1_9 r3_11 r1_5 b4_8 b5_9 b7_10 b5_11
            · rcases e52 G with r7_8|b7_8
              · rcases e14 G with r1_6|b1_6
                · exact Or.inl (fast9 129764971022625 0 1 6 7 8 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_8 r8_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                · rcases e26 G with r2_10|b2_10
                  · rcases e42 G with r5_6|b5_6
                    · exact b910_206 G r0_2 b4_6 r8_10 b1_9 r3_11 b1_5 r7_8 b1_6 r2_10 r5_6
                    · rcases e4 G with r0_6|b0_6
                      · exact b910_207 G r0_2 b4_6 r8_10 b1_9 r3_11 b1_5 r7_8 b1_6 r2_10 b5_6 r0_6
                      · rcases e54 G with r7_10|b7_10
                        · rcases e39 G with r4_9|b4_9
                          · exact b910_208 G r0_2 b4_6 r8_10 b1_9 r3_11 b1_5 r7_8 b1_6 r2_10 b5_6 b0_6 r7_10 r4_9
                          · rcases e31 G with r3_7|b3_7
                            · rcases e45 G with r5_9|b5_9
                              · exact b910_209 G r0_2 b4_6 r8_10 b1_9 r3_11 b1_5 r7_8 b1_6 r2_10 b5_6 b0_6 r7_10 b4_9 r3_7 r5_9
                              · rcases e16 G with r1_8|b1_8
                                · exact b910_210 G r0_2 b4_6 r8_10 b1_9 r3_11 b1_5 r7_8 b1_6 r2_10 b5_6 b0_6 r7_10 b4_9 r3_7 b5_9 r1_8
                                · rcases e5 G with r0_7|b0_7
                                  · exact b910_211 G r0_2 b4_6 r8_10 b1_9 r3_11 b1_5 r7_8 b1_6 r2_10 b5_6 b0_6 r7_10 b4_9 r3_7 b5_9 b1_8 r0_7
                                  · exact b910_212 G r0_2 b4_6 r8_10 b1_9 r3_11 b1_5 r7_8 b1_6 r2_10 b5_6 b0_6 r7_10 b4_9 r3_7 b5_9 b1_8 b0_7
                            · exact b910_213 G r0_2 b4_6 r8_10 b1_9 r3_11 b1_5 r7_8 b1_6 r2_10 b5_6 b0_6 r7_10 b4_9 b3_7
                        · rcases e41 G with r4_11|b4_11
                          · rcases e59 G with r9_11|b9_11
                            · exact b910_214 G r0_2 b4_6 r8_10 b1_9 r3_11 b1_5 r7_8 b1_6 r2_10 b5_6 b0_6 b7_10 r4_11 r9_11
                            · exact b910_215 G r0_2 b4_6 r8_10 b1_9 r3_11 b1_5 r7_8 b1_6 r2_10 b5_6 b0_6 b7_10 r4_11 b9_11
                          · exact b910_216 G r0_2 b4_6 r8_10 b1_9 r3_11 b1_5 r7_8 b1_6 r2_10 b5_6 b0_6 b7_10 b4_11
                  · rcases e33 G with r3_9|b3_9
                    · rcases e55 G with r7_11|b7_11
                      · exact b910_217 G r0_2 b4_6 r8_10 b1_9 r3_11 b1_5 r7_8 b1_6 b2_10 r3_9 r7_11
                      · exact b910_218 G r0_2 b4_6 r8_10 b1_9 r3_11 b1_5 r7_8 b1_6 b2_10 r3_9 b7_11
                    · exact b910_219 G r0_2 b4_6 r8_10 b1_9 r3_11 b1_5 r7_8 b1_6 b2_10 b3_9
              · rcases e25 G with r2_9|b2_9
                · rcases e8 G with r0_10|b0_10
                  · rcases e9 G with r0_11|b0_11
                    · rcases e12 G with r1_4|b1_4
                      · exact b910_220 G r0_2 b4_6 r8_10 b1_9 r3_11 b1_5 b7_8 r2_9 r0_10 r0_11 r1_4
                      · rcases e31 G with r3_7|b3_7
                        · exact b910_221 G r0_2 b4_6 r8_10 b1_9 r3_11 b1_5 b7_8 r2_9 r0_10 r0_11 b1_4 r3_7
                        · rcases e47 G with r5_11|b5_11
                          · exact b910_222 G r0_2 b4_6 r8_10 b1_9 r3_11 b1_5 b7_8 r2_9 r0_10 r0_11 b1_4 b3_7 r5_11
                          · exact b910_223 G r0_2 b4_6 r8_10 b1_9 r3_11 b1_5 b7_8 r2_9 r0_10 r0_11 b1_4 b3_7 b5_11
                    · rcases e46 G with r5_10|b5_10
                      · rcases e28 G with r3_4|b3_4
                        · exact b910_224 G r0_2 b4_6 r8_10 b1_9 r3_11 b1_5 b7_8 r2_9 r0_10 b0_11 r5_10 r3_4
                        · rcases e22 G with r2_6|b2_6
                          · rcases e37 G with r4_7|b4_7
                            · rcases e27 G with r2_11|b2_11
                              · rcases e12 G with r1_4|b1_4
                                · exact Or.inl (fast9 150634250860065 0 1 4 7 6 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_7 (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_11 (r11_10 G) (r10_0 G r0_10))
                                · rcases e15 G with r1_7|b1_7
                                  · exact Or.inl (fast9 7177701165345 0 1 7 4 5 10 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_4 G r4_7) (r4_5 G) r5_10 (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
                                  · rcases e58 G with r9_10|b9_10
                                    · rcases e44 G with r5_8|b5_8
                                      · exact Or.inl (fast9 10476555928065 0 2 6 7 4 5 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_6 (r6_7 G) (r7_4 G r4_7) (r4_5 G) r5_8 (r8_9 G) r9_10 (r10_0 G r0_10))
                                      · rcases e30 G with r3_6|b3_6
                                        · exact Or.inl (fast9 8350547124480 2 3 6 7 4 5 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_7 G) (r7_4 G r4_7) (r4_5 G) r5_10 (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9))
                                        · rcases e59 G with r9_11|b9_11
                                          · exact Or.inl (fast9 58551299416320 2 3 11 9 10 5 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_9 G r9_11) r9_10 (r10_5 G r5_10) (r5_4 G) r4_7 (r7_6 G) (r6_2 G r2_6))
                                          · exact Or.inr (fast10 176576678613025 0 1 5 4 3 6 7 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) b3_6 (b6_7 G) b7_8 (b8_9 G) b9_11 (b11_0 G b0_11))
                                    · exact Or.inr (fast10 186398983585825 0 1 5 4 6 7 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_8 (b8_9 G) b9_10 (b10_11 G) (b11_0 G b0_11))
                              · exact Or.inr (fast10 176146642077985 0 1 9 8 7 6 4 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_3 G b3_4) (b3_2 G) b2_11 (b11_0 G b0_11))
                            · exact b910_225 G r0_2 b4_6 r8_10 b1_9 r3_11 b1_5 b7_8 r2_9 r0_10 b0_11 r5_10 b3_4 r2_6 b4_7
                          · rcases e41 G with r4_11|b4_11
                            · rcases e7 G with r0_9|b0_9
                              · exact Or.inl (fast9 78718167233025 0 2 3 11 4 5 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_4 G r4_11) (r4_5 G) r5_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                              · exact Or.inr (fast10 728117827105 0 1 5 4 3 2 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_6 (b6_7 G) b7_8 (b8_9 G) (b9_0 G b0_9))
                            · exact Or.inr (fast10 176146642208545 0 1 9 8 7 6 2 3 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_4 b4_11 (b11_0 G b0_11))
                      · exact Or.inr (fast10 186042255081505 0 1 9 8 7 6 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_11 G) (b11_0 G b0_11))
                  · exact b910_226 G r0_2 b4_6 r8_10 b1_9 r3_11 b1_5 b7_8 r2_9 b0_10
                · rcases e1 G with r0_3|b0_3
                  · rcases e3 G with r0_5|b0_5
                    · rcases e27 G with r2_11|b2_11
                      · rcases e39 G with r4_9|b4_9
                        · exact Or.inl (fast9 76373118431745 0 2 3 11 10 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_4 G r4_9) (r4_5 G) (r5_0 G r0_5))
                        · rcases e30 G with r3_6|b3_6
                          · exact b910_227 G r0_2 b4_6 r8_10 b1_9 r3_11 b1_5 b7_8 b2_9 r0_3 r0_5 r2_11 b4_9 r3_6
                          · exact b910_228 G r0_2 b4_6 r8_10 b1_9 r3_11 b1_5 b7_8 b2_9 r0_3 r0_5 r2_11 b4_9 b3_6
                      · exact b910_229 G r0_2 b4_6 r8_10 b1_9 r3_11 b1_5 b7_8 b2_9 r0_3 r0_5 b2_11
                    · rcases e18 G with r1_10|b1_10
                      · exact b910_230 G r0_2 b4_6 r8_10 b1_9 r3_11 b1_5 b7_8 b2_9 r0_3 b0_5 r1_10
                      · exact b910_231 G r0_2 b4_6 r8_10 b1_9 r3_11 b1_5 b7_8 b2_9 r0_3 b0_5 b1_10
                  · exact Or.inr (fast10 581518534945 0 1 5 4 6 7 8 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) (b3_0 G b0_3))
          · rcases e3 G with r0_5|b0_5
            · rcases e24 G with r2_8|b2_8
              · rcases e54 G with r7_10|b7_10
                · rcases e14 G with r1_6|b1_6
                  · exact b910_232 G r0_2 b4_6 r8_10 b1_9 b3_11 r0_5 r2_8 r7_10 r1_6
                  · rcases e41 G with r4_11|b4_11
                    · exact b910_233 G r0_2 b4_6 r8_10 b1_9 b3_11 r0_5 r2_8 r7_10 b1_6 r4_11
                    · rcases e23 G with r2_7|b2_7
                      · rcases e39 G with r4_9|b4_9
                        · exact b910_234 G r0_2 b4_6 r8_10 b1_9 b3_11 r0_5 r2_8 r7_10 b1_6 b4_11 r2_7 r4_9
                        · rcases e8 G with r0_10|b0_10
                          · rcases e42 G with r5_6|b5_6
                            · exact b910_235 G r0_2 b4_6 r8_10 b1_9 b3_11 r0_5 r2_8 r7_10 b1_6 b4_11 r2_7 b4_9 r0_10 r5_6
                            · rcases e32 G with r3_8|b3_8
                              · exact b910_236 G r0_2 b4_6 r8_10 b1_9 b3_11 r0_5 r2_8 r7_10 b1_6 b4_11 r2_7 b4_9 r0_10 b5_6 r3_8
                              · exact b910_237 G r0_2 b4_6 r8_10 b1_9 b3_11 r0_5 r2_8 r7_10 b1_6 b4_11 r2_7 b4_9 r0_10 b5_6 b3_8
                          · exact b910_238 G r0_2 b4_6 r8_10 b1_9 b3_11 r0_5 r2_8 r7_10 b1_6 b4_11 r2_7 b4_9 b0_10
                      · exact b910_239 G r0_2 b4_6 r8_10 b1_9 b3_11 r0_5 r2_8 r7_10 b1_6 b4_11 b2_7
                · rcases e45 G with r5_9|b5_9
                  · rcases e19 G with r1_11|b1_11
                    · exact b910_240 G r0_2 b4_6 r8_10 b1_9 b3_11 r0_5 r2_8 b7_10 r5_9 r1_11
                    · rcases e32 G with r3_8|b3_8
                      · rcases e21 G with r2_5|b2_5
                        · rcases e51 G with r6_11|b6_11
                          · exact b910_241 G r0_2 b4_6 r8_10 b1_9 b3_11 r0_5 r2_8 b7_10 r5_9 b1_11 r3_8 r2_5 r6_11
                          · rcases e55 G with r7_11|b7_11
                            · exact b910_242 G r0_2 b4_6 r8_10 b1_9 b3_11 r0_5 r2_8 b7_10 r5_9 b1_11 r3_8 r2_5 b6_11 r7_11
                            · rcases e1 G with r0_3|b0_3
                              · exact b910_243 G r0_2 b4_6 r8_10 b1_9 b3_11 r0_5 r2_8 b7_10 r5_9 b1_11 r3_8 r2_5 b6_11 b7_11 r0_3
                              · exact b910_244 G r0_2 b4_6 r8_10 b1_9 b3_11 r0_5 r2_8 b7_10 r5_9 b1_11 r3_8 r2_5 b6_11 b7_11 b0_3
                        · exact b910_245 G r0_2 b4_6 r8_10 b1_9 b3_11 r0_5 r2_8 b7_10 r5_9 b1_11 r3_8 b2_5
                      · exact b910_246 G r0_2 b4_6 r8_10 b1_9 b3_11 r0_5 r2_8 b7_10 r5_9 b1_11 b3_8
                  · exact b910_247 G r0_2 b4_6 r8_10 b1_9 b3_11 r0_5 r2_8 b7_10 b5_9
              · rcases e15 G with r1_7|b1_7
                · rcases e46 G with r5_10|b5_10
                  · rcases e54 G with r7_10|b7_10
                    · rcases e33 G with r3_9|b3_9
                      · rcases e41 G with r4_11|b4_11
                        · exact Or.inl (fast9 130038734795265 0 2 3 9 8 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_9 (r9_8 G) r8_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) (r5_0 G r0_5))
                        · rcases e5 G with r0_7|b0_7
                          · rcases e42 G with r5_6|b5_6
                            · exact Or.inl (fast9 6895979999745 0 2 3 9 8 10 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_9 (r9_8 G) r8_10 (r10_5 G r5_10) r5_6 (r6_7 G) (r7_0 G r0_7))
                            · rcases e4 G with r0_6|b0_6
                              · rcases e28 G with r3_4|b3_4
                                · exact Or.inl (fast9 4832653504545 0 1 7 10 8 9 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_10 (r10_8 G r8_10) (r8_9 G) (r9_3 G r3_9) r3_4 (r4_5 G) (r5_0 G r0_5))
                                · rcases e55 G with r7_11|b7_11
                                  · exact Or.inl (fast9 76373913798945 0 1 7 11 10 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
                                  · rcases e18 G with r1_10|b1_10
                                    · exact Or.inl (fast9 6895721001585 0 2 3 9 8 10 1 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_9 (r9_8 G) r8_10 (r10_1 G r1_10) r1_7 (r7_6 G) (r6_0 G r0_6))
                                    · exact Or.inr (fast10 169477379871760 1 9 8 2 3 4 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_4 b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_1 G b1_10))
                              · exact Or.inr (fast10 123368818369825 0 1 9 8 2 3 11 4 5 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_11 (b11_4 G b4_11) (b4_5 G) b5_6 (b6_0 G b0_6))
                          · exact Or.inr (fast10 123371476509985 0 1 9 8 2 3 11 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_11 (b11_4 G b4_11) b4_6 (b6_7 G) (b7_0 G b0_7))
                      · rcases e50 G with r6_10|b6_10
                        · rcases e39 G with r4_9|b4_9
                          · exact Or.inl (fast9 6005246656545 0 1 7 6 10 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_10 (r10_8 G r8_10) (r8_9 G) (r9_4 G r4_9) (r4_5 G) (r5_0 G r0_5))
                          · rcases e28 G with r3_4|b3_4
                            · exact Or.inl (fast9 5498437339425 0 1 7 6 10 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_10 (r10_5 G r5_10) (r5_4 G) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
                            · rcases e55 G with r7_11|b7_11
                              · rcases e32 G with r3_8|b3_8
                                · exact b910_248 G r0_2 b4_6 r8_10 b1_9 b3_11 r0_5 b2_8 r1_7 r5_10 r7_10 b3_9 r6_10 b4_9 b3_4 r7_11 r3_8
                                · exact b910_249 G r0_2 b4_6 r8_10 b1_9 b3_11 r0_5 b2_8 r1_7 r5_10 r7_10 b3_9 r6_10 b4_9 b3_4 r7_11 b3_8
                              · exact b910_250 G r0_2 b4_6 r8_10 b1_9 b3_11 r0_5 b2_8 r1_7 r5_10 r7_10 b3_9 r6_10 b4_9 b3_4 b7_11
                        · exact b910_251 G r0_2 b4_6 r8_10 b1_9 b3_11 r0_5 b2_8 r1_7 r5_10 r7_10 b3_9 b6_10
                    · rcases e12 G with r1_4|b1_4
                      · rcases e45 G with r5_9|b5_9
                        · rcases e51 G with r6_11|b6_11
                          · exact Or.inl (fast9 95138702426145 0 1 7 6 11 10 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_5 G r5_9) (r5_0 G r0_5))
                          · rcases e8 G with r0_10|b0_10
                            · rcases e4 G with r0_6|b0_6
                              · exact Or.inl (fast9 10411846205505 0 6 7 1 4 5 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_7 G) (r7_1 G r1_7) r1_4 (r4_5 G) r5_9 (r9_8 G) r8_10 (r10_0 G r0_10))
                              · exact Or.inr (fast10 132167317349665 0 1 9 8 2 3 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
                            · exact Or.inr (fast10 134366307050785 0 1 9 8 2 3 11 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_11 (b11_6 G b6_11) (b6_7 G) b7_10 (b10_0 G b0_10))
                        · exact Or.inr (fast10 57837481304320 2 3 11 10 7 6 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) (b8_2 G b2_8))
                      · exact Or.inr (fast10 111777648113680 1 4 6 7 10 11 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_8 (b8_9 G) (b9_1 G b1_9))
                  · exact b910_252 G r0_2 b4_6 r8_10 b1_9 b3_11 r0_5 b2_8 r1_7 b5_10
                · rcases e47 G with r5_11|b5_11
                  · rcases e40 G with r4_10|b4_10
                    · rcases e54 G with r7_10|b7_10
                      · exact b910_253 G r0_2 b4_6 r8_10 b1_9 b3_11 r0_5 b2_8 b1_7 r5_11 r4_10 r7_10
                      · rcases e12 G with r1_4|b1_4
                        · rcases e45 G with r5_9|b5_9
                          · rcases e4 G with r0_6|b0_6
                            · rcases e32 G with r3_8|b3_8
                              · exact Or.inl (fast9 94588069185825 0 1 4 5 11 10 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_11 (r11_10 G) (r10_8 G r8_10) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                              · rcases e21 G with r2_5|b2_5
                                · rcases e53 G with r7_9|b7_9
                                  · exact Or.inl (fast9 92842318037025 0 1 4 10 11 5 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_10 (r10_11 G) (r11_5 G r5_11) r5_9 (r9_7 G r7_9) (r7_6 G) (r6_0 G r0_6))
                                  · rcases e29 G with r3_5|b3_5
                                    · exact Or.inl (fast9 4831845779745 0 1 4 10 8 9 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_10 (r10_8 G r8_10) (r8_9 G) (r9_5 G r5_9) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
                                    · rcases e41 G with r4_11|b4_11
                                      · exact Or.inl (fast9 76373117045025 0 1 4 11 10 8 9 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_5 G r5_9) (r5_2 G r2_5) (r2_0 G r0_2))
                                      · exact Or.inr (fast10 74393672054800 1 7 10 11 4 5 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 b7_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_8 (b8_9 G) (b9_1 G b1_9))
                                · rcases e19 G with r1_11|b1_11
                                  · rcases e33 G with r3_9|b3_9
                                    · exact Or.inl (fast9 92840019593505 0 1 4 10 11 5 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_10 (r10_11 G) (r11_5 G r5_11) r5_9 (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
                                    · exact Or.inr (fast10 130405208654080 2 5 4 6 7 10 11 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b2_5 (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_3 G b3_11) b3_9 (b9_8 G) (b8_2 G b2_8))
                                  · exact Or.inr (fast10 185970059510800 1 9 8 2 5 4 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_9 (b9_8 G) (b8_2 G b2_8) b2_5 (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_1 G b1_11))
                            · exact Or.inr (fast10 132167317349665 0 1 9 8 2 3 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
                          · exact Or.inr (fast10 57837481304320 2 3 11 10 7 6 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) (b8_2 G b2_8))
                        · exact Or.inr (fast10 111777648113680 1 4 6 7 10 11 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_8 (b8_9 G) (b9_1 G b1_9))
                    · exact Or.inr (fast10 111777111373840 1 7 6 4 10 11 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) (b6_4 G b4_6) b4_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_8 (b8_9 G) (b9_1 G b1_9))
                  · exact Or.inr (fast10 106279558477840 1 7 6 4 5 11 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_11 (b11_3 G b3_11) (b3_2 G) b2_8 (b8_9 G) (b9_1 G b1_9))
            · rcases e31 G with r3_7|b3_7
              · rcases e50 G with r6_10|b6_10
                · rcases e24 G with r2_8|b2_8
                  · rcases e57 G with r8_11|b8_11
                    · exact b910_254 G r0_2 b4_6 r8_10 b1_9 b3_11 b0_5 r3_7 r6_10 r2_8 r8_11
                    · exact b910_255 G r0_2 b4_6 r8_10 b1_9 b3_11 b0_5 r3_7 r6_10 r2_8 b8_11
                  · exact b910_256 G r0_2 b4_6 r8_10 b1_9 b3_11 b0_5 r3_7 r6_10 b2_8
                · rcases e25 G with r2_9|b2_9
                  · rcases e32 G with r3_8|b3_8
                    · rcases e37 G with r4_7|b4_7
                      · exact b910_257 G r0_2 b4_6 r8_10 b1_9 b3_11 b0_5 r3_7 b6_10 r2_9 r3_8 r4_7
                      · exact b910_258 G r0_2 b4_6 r8_10 b1_9 b3_11 b0_5 r3_7 b6_10 r2_9 r3_8 b4_7
                    · exact Or.inr (fast10 113473181274145 0 1 9 8 3 11 10 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_3 G b3_8) b3_11 (b11_10 G) (b10_6 G b6_10) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                  · exact Or.inr (fast10 113456001405985 0 1 9 2 3 11 10 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_2 G b2_9) (b2_3 G) b3_11 (b11_10 G) (b10_6 G b6_10) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
              · rcases e24 G with r2_8|b2_8
                · rcases e58 G with r9_10|b9_10
                  · rcases e57 G with r8_11|b8_11
                    · rcases e18 G with r1_10|b1_10
                      · exact b910_259 G r0_2 b4_6 r8_10 b1_9 b3_11 b0_5 b3_7 r2_8 r9_10 r8_11 r1_10
                      · exact b910_260 G r0_2 b4_6 r8_10 b1_9 b3_11 b0_5 b3_7 r2_8 r9_10 r8_11 b1_10
                    · exact Or.inr (fast10 88186292887585 0 1 9 8 11 3 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_11 (b11_3 G b3_11) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                  · exact Or.inr (fast10 92567159529505 0 1 9 10 11 3 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 b9_10 (b10_11 G) (b11_3 G b3_11) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                · exact Or.inr (fast10 225362666785 0 1 9 8 2 3 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
      · rcases e45 G with r5_9|b5_9
        · rcases e15 G with r1_7|b1_7
          · rcases e28 G with r3_4|b3_4
            · rcases e49 G with r6_9|b6_9
              · exact Or.inl (fast9 344476584225 0 1 7 6 9 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_9 (r9_5 G r5_9) (r5_4 G) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
              · rcases e52 G with r7_8|b7_8
                · exact Or.inl (fast9 361589344545 0 1 7 8 9 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
                · rcases e19 G with r1_11|b1_11
                  · rcases e58 G with r9_10|b9_10
                    · exact Or.inl (fast9 57518208813345 0 1 11 10 9 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_9 G r9_10) (r9_5 G r5_9) (r5_4 G) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
                    · rcases e47 G with r5_11|b5_11
                      · rcases e48 G with r6_8|b6_8
                        · rcases e27 G with r2_11|b2_11
                          · exact Or.inl (fast9 141172159809825 0 1 7 6 8 9 5 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_8 (r8_9 G) (r9_5 G r5_9) r5_11 (r11_2 G r2_11) (r2_0 G r0_2))
                          · rcases e29 G with r3_5|b3_5
                            · exact Or.inl (fast9 434671487265 0 1 7 6 8 9 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_8 (r8_9 G) (r9_5 G r5_9) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
                            · exact Or.inr (fast10 186398983594240 2 3 5 4 6 7 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 (b5_4 G) b4_6 (b6_7 G) b7_8 (b8_9 G) b9_10 (b10_11 G) (b11_2 G b2_11))
                        · rcases e27 G with r2_11|b2_11
                          · exact b910_261 G r0_2 b4_6 b8_10 r5_9 r1_7 r3_4 b6_9 b7_8 r1_11 b9_10 r5_11 b6_8 r2_11
                          · exact b910_262 G r0_2 b4_6 b8_10 r5_9 r1_7 r3_4 b6_9 b7_8 r1_11 b9_10 r5_11 b6_8 b2_11
                      · exact b910_263 G r0_2 b4_6 b8_10 r5_9 r1_7 r3_4 b6_9 b7_8 r1_11 b9_10 b5_11
                  · rcases e1 G with r0_3|b0_3
                    · rcases e21 G with r2_5|b2_5
                      · rcases e48 G with r6_8|b6_8
                        · exact Or.inl (fast9 434671491105 0 1 7 6 8 9 5 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_8 (r8_9 G) (r9_5 G r5_9) (r5_2 G r2_5) (r2_3 G) (r3_0 G r0_3))
                        · rcases e46 G with r5_10|b5_10
                          · exact b910_264 G r0_2 b4_6 b8_10 r5_9 r1_7 r3_4 b6_9 b7_8 b1_11 r0_3 r2_5 b6_8 r5_10
                          · exact b910_265 G r0_2 b4_6 b8_10 r5_9 r1_7 r3_4 b6_9 b7_8 b1_11 r0_3 r2_5 b6_8 b5_10
                      · exact b910_266 G r0_2 b4_6 b8_10 r5_9 r1_7 r3_4 b6_9 b7_8 b1_11 r0_3 b2_5
                    · exact b910_267 G r0_2 b4_6 b8_10 r5_9 r1_7 r3_4 b6_9 b7_8 b1_11 b0_3
            · rcases e25 G with r2_9|b2_9
              · rcases e51 G with r6_11|b6_11
                · rcases e41 G with r4_11|b4_11
                  · exact Or.inl (fast9 88511566186785 0 1 7 6 11 4 5 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_11 (r11_4 G r4_11) (r4_5 G) r5_9 (r9_2 G r2_9) (r2_0 G r0_2))
                  · rcases e46 G with r5_10|b5_10
                    · exact Or.inl (fast9 95108635560225 0 1 7 6 11 10 5 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_11 (r11_10 G) (r10_5 G r5_10) r5_9 (r9_2 G r2_9) (r2_0 G r0_2))
                    · rcases e7 G with r0_9|b0_9
                      · rcases e40 G with r4_10|b4_10
                        · exact Or.inl (fast9 95177356541985 0 1 7 6 11 10 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) r5_9 (r9_0 G r0_9))
                        · rcases e34 G with r3_10|b3_10
                          · exact Or.inl (fast9 95177347725345 0 1 7 6 11 10 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) r2_9 (r9_0 G r0_9))
                          · rcases e23 G with r2_7|b2_7
                            · exact b910_268 G r0_2 b4_6 b8_10 r5_9 r1_7 b3_4 r2_9 r6_11 b4_11 b5_10 r0_9 b4_10 b3_10 r2_7
                            · exact b910_269 G r0_2 b4_6 b8_10 r5_9 r1_7 b3_4 r2_9 r6_11 b4_11 b5_10 r0_9 b4_10 b3_10 b2_7
                      · exact b910_270 G r0_2 b4_6 b8_10 r5_9 r1_7 b3_4 r2_9 r6_11 b4_11 b5_10 b0_9
                · rcases e13 G with r1_5|b1_5
                  · rcases e48 G with r6_8|b6_8
                    · exact b910_271 G r0_2 b4_6 b8_10 r5_9 r1_7 b3_4 r2_9 b6_11 r1_5 r6_8
                    · rcases e7 G with r0_9|b0_9
                      · rcases e30 G with r3_6|b3_6
                        · exact b910_272 G r0_2 b4_6 b8_10 r5_9 r1_7 b3_4 r2_9 b6_11 r1_5 b6_8 r0_9 r3_6
                        · rcases e50 G with r6_10|b6_10
                          · exact b910_273 G r0_2 b4_6 b8_10 r5_9 r1_7 b3_4 r2_9 b6_11 r1_5 b6_8 r0_9 b3_6 r6_10
                          · rcases e43 G with r5_7|b5_7
                            · rcases e35 G with r3_11|b3_11
                              · exact b910_274 G r0_2 b4_6 b8_10 r5_9 r1_7 b3_4 r2_9 b6_11 r1_5 b6_8 r0_9 b3_6 b6_10 r5_7 r3_11
                              · rcases e2 G with r0_4|b0_4
                                · rcases e34 G with r3_10|b3_10
                                  · exact b910_275 G r0_2 b4_6 b8_10 r5_9 r1_7 b3_4 r2_9 b6_11 r1_5 b6_8 r0_9 b3_6 b6_10 r5_7 b3_11 r0_4 r3_10
                                  · exact b910_276 G r0_2 b4_6 b8_10 r5_9 r1_7 b3_4 r2_9 b6_11 r1_5 b6_8 r0_9 b3_6 b6_10 r5_7 b3_11 r0_4 b3_10
                                · rcases e17 G with r1_9|b1_9
                                  · rcases e19 G with r1_11|b1_11
                                    · exact b910_277 G r0_2 b4_6 b8_10 r5_9 r1_7 b3_4 r2_9 b6_11 r1_5 b6_8 r0_9 b3_6 b6_10 r5_7 b3_11 b0_4 r1_9 r1_11
                                    · exact b910_278 G r0_2 b4_6 b8_10 r5_9 r1_7 b3_4 r2_9 b6_11 r1_5 b6_8 r0_9 b3_6 b6_10 r5_7 b3_11 b0_4 r1_9 b1_11
                                  · rcases e22 G with r2_6|b2_6
                                    · rcases e55 G with r7_11|b7_11
                                      · rcases e29 G with r3_5|b3_5
                                        · rcases e46 G with r5_10|b5_10
                                          · exact Or.inl (fast9 92979183224865 0 1 5 10 11 7 6 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_2 G r2_6) r2_9 (r9_0 G r0_9))
                                          · exact Or.inr (fast10 132164827635745 0 1 9 8 6 3 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_6 G b6_8) (b6_3 G b3_6) b3_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
                                        · exact Or.inr (fast10 129965804388385 0 1 9 8 6 10 11 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_6 G b6_8) b6_10 (b10_11 G) (b11_3 G b3_11) b3_5 (b5_4 G) (b4_0 G b0_4))
                                      · exact Or.inr (fast10 111276026662945 0 1 9 8 10 11 7 6 3 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_3 G b3_6) b3_4 (b4_0 G b0_4))
                                    · exact Or.inr (fast10 111274164385825 0 1 9 8 10 11 3 2 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_6 (b6_4 G b4_6) (b4_0 G b0_4))
                            · rcases e27 G with r2_11|b2_11
                              · exact b910_279 G r0_2 b4_6 b8_10 r5_9 r1_7 b3_4 r2_9 b6_11 r1_5 b6_8 r0_9 b3_6 b6_10 b5_7 r2_11
                              · exact b910_280 G r0_2 b4_6 b8_10 r5_9 r1_7 b3_4 r2_9 b6_11 r1_5 b6_8 r0_9 b3_6 b6_10 b5_7 b2_11
                      · rcases e27 G with r2_11|b2_11
                        · exact b910_281 G r0_2 b4_6 b8_10 r5_9 r1_7 b3_4 r2_9 b6_11 r1_5 b6_8 b0_9 r2_11
                        · exact b910_282 G r0_2 b4_6 b8_10 r5_9 r1_7 b3_4 r2_9 b6_11 r1_5 b6_8 b0_9 b2_11
                  · rcases e6 G with r0_8|b0_8
                    · rcases e33 G with r3_9|b3_9
                      · rcases e23 G with r2_7|b2_7
                        · exact b910_283 G r0_2 b4_6 b8_10 r5_9 r1_7 b3_4 r2_9 b6_11 b1_5 r0_8 r3_9 r2_7
                        · exact b910_284 G r0_2 b4_6 b8_10 r5_9 r1_7 b3_4 r2_9 b6_11 b1_5 r0_8 r3_9 b2_7
                      · exact b910_285 G r0_2 b4_6 b8_10 r5_9 r1_7 b3_4 r2_9 b6_11 b1_5 r0_8 b3_9
                    · exact b910_286 G r0_2 b4_6 b8_10 r5_9 r1_7 b3_4 r2_9 b6_11 b1_5 b0_8
              · rcases e47 G with r5_11|b5_11
                · rcases e55 G with r7_11|b7_11
                  · rcases e32 G with r3_8|b3_8
                    · exact Or.inl (fast9 70811936393505 0 1 7 11 5 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_5 G r5_11) r5_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                    · rcases e13 G with r1_5|b1_5
                      · rcases e5 G with r0_7|b0_7
                        · rcases e34 G with r3_10|b3_10
                          · exact b910_287 G r0_2 b4_6 b8_10 r5_9 r1_7 b3_4 b2_9 r5_11 r7_11 b3_8 r1_5 r0_7 r3_10
                          · rcases e48 G with r6_8|b6_8
                            · exact b910_288 G r0_2 b4_6 b8_10 r5_9 r1_7 b3_4 b2_9 r5_11 r7_11 b3_8 r1_5 r0_7 b3_10 r6_8
                            · exact b910_289 G r0_2 b4_6 b8_10 r5_9 r1_7 b3_4 b2_9 r5_11 r7_11 b3_8 r1_5 r0_7 b3_10 b6_8
                        · exact b910_290 G r0_2 b4_6 b8_10 r5_9 r1_7 b3_4 b2_9 r5_11 r7_11 b3_8 r1_5 b0_7
                      · exact b910_291 G r0_2 b4_6 b8_10 r5_9 r1_7 b3_4 b2_9 r5_11 r7_11 b3_8 b1_5
                  · exact b910_292 G r0_2 b4_6 b8_10 r5_9 r1_7 b3_4 b2_9 r5_11 b7_11
                · exact b910_293 G r0_2 b4_6 b8_10 r5_9 r1_7 b3_4 b2_9 b5_11
          · rcases e35 G with r3_11|b3_11
            · rcases e47 G with r5_11|b5_11
              · rcases e16 G with r1_8|b1_8
                · exact b910_294 G r0_2 b4_6 b8_10 r5_9 b1_7 r3_11 r5_11 r1_8
                · rcases e25 G with r2_9|b2_9
                  · rcases e12 G with r1_4|b1_4
                    · exact b910_295 G r0_2 b4_6 b8_10 r5_9 b1_7 r3_11 r5_11 b1_8 r2_9 r1_4
                    · rcases e29 G with r3_5|b3_5
                      · rcases e18 G with r1_10|b1_10
                        · exact b910_296 G r0_2 b4_6 b8_10 r5_9 b1_7 r3_11 r5_11 b1_8 r2_9 b1_4 r3_5 r1_10
                        · rcases e14 G with r1_6|b1_6
                          · exact b910_297 G r0_2 b4_6 b8_10 r5_9 b1_7 r3_11 r5_11 b1_8 r2_9 b1_4 r3_5 b1_10 r1_6
                          · rcases e7 G with r0_9|b0_9
                            · rcases e54 G with r7_10|b7_10
                              · exact b910_298 G r0_2 b4_6 b8_10 r5_9 b1_7 r3_11 r5_11 b1_8 r2_9 b1_4 r3_5 b1_10 b1_6 r0_9 r7_10
                              · rcases e32 G with r3_8|b3_8
                                · rcases e50 G with r6_10|b6_10
                                  · exact b910_299 G r0_2 b4_6 b8_10 r5_9 b1_7 r3_11 r5_11 b1_8 r2_9 b1_4 r3_5 b1_10 b1_6 r0_9 b7_10 r3_8 r6_10
                                  · exact b910_300 G r0_2 b4_6 b8_10 r5_9 b1_7 r3_11 r5_11 b1_8 r2_9 b1_4 r3_5 b1_10 b1_6 r0_9 b7_10 r3_8 b6_10
                                · rcases e21 G with r2_5|b2_5
                                  · rcases e23 G with r2_7|b2_7
                                    · exact b910_301 G r0_2 b4_6 b8_10 r5_9 b1_7 r3_11 r5_11 b1_8 r2_9 b1_4 r3_5 b1_10 b1_6 r0_9 b7_10 b3_8 r2_5 r2_7
                                    · exact b910_302 G r0_2 b4_6 b8_10 r5_9 b1_7 r3_11 r5_11 b1_8 r2_9 b1_4 r3_5 b1_10 b1_6 r0_9 b7_10 b3_8 r2_5 b2_7
                                  · rcases e19 G with r1_11|b1_11
                                    · rcases e5 G with r0_7|b0_7
                                      · rcases e58 G with r9_10|b9_10
                                        · rcases e49 G with r6_9|b6_9
                                          · exact Or.inl (fast9 53260148823585 0 1 11 5 3 2 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_5 G r5_11) (r5_3 G r3_5) (r3_2 G) r2_9 (r9_6 G r6_9) (r6_7 G) (r7_0 G r0_7))
                                          · exact Or.inr (fast10 11504475853840 1 4 5 2 3 8 9 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) b7_10 (b10_1 G b1_10))
                                        · exact Or.inr (fast10 9305486152720 1 4 5 2 3 8 9 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_8 (b8_9 G) b9_10 (b10_7 G b7_10) (b7_6 G) (b6_1 G b1_6))
                                      · exact Or.inr (fast10 3318557988385 0 1 10 8 3 2 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_3 G b3_8) (b3_2 G) b2_5 (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
                                    · exact Or.inr (fast10 185852417570320 1 7 6 4 5 2 3 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_8 b8_10 (b10_11 G) (b11_1 G b1_11))
                            · rcases e55 G with r7_11|b7_11
                              · exact b910_303 G r0_2 b4_6 b8_10 r5_9 b1_7 r3_11 r5_11 b1_8 r2_9 b1_4 r3_5 b1_10 b1_6 b0_9 r7_11
                              · exact b910_304 G r0_2 b4_6 b8_10 r5_9 b1_7 r3_11 r5_11 b1_8 r2_9 b1_4 r3_5 b1_10 b1_6 b0_9 b7_11
                      · rcases e55 G with r7_11|b7_11
                        · exact b910_305 G r0_2 b4_6 b8_10 r5_9 b1_7 r3_11 r5_11 b1_8 r2_9 b1_4 b3_5 r7_11
                        · exact b910_306 G r0_2 b4_6 b8_10 r5_9 b1_7 r3_11 r5_11 b1_8 r2_9 b1_4 b3_5 b7_11
                  · rcases e28 G with r3_4|b3_4
                    · rcases e46 G with r5_10|b5_10
                      · rcases e9 G with r0_11|b0_11
                        · exact b910_307 G r0_2 b4_6 b8_10 r5_9 b1_7 r3_11 r5_11 b1_8 b2_9 r3_4 r5_10 r0_11
                        · exact b910_308 G r0_2 b4_6 b8_10 r5_9 b1_7 r3_11 r5_11 b1_8 b2_9 r3_4 r5_10 b0_11
                      · exact b910_309 G r0_2 b4_6 b8_10 r5_9 b1_7 r3_11 r5_11 b1_8 b2_9 r3_4 b5_10
                    · exact b910_310 G r0_2 b4_6 b8_10 r5_9 b1_7 r3_11 r5_11 b1_8 b2_9 b3_4
              · rcases e7 G with r0_9|b0_9
                · rcases e11 G with r1_3|b1_3
                  · rcases e25 G with r2_9|b2_9
                    · rcases e40 G with r4_10|b4_10
                      · exact Or.inl (fast9 76416065878305 0 1 3 11 10 4 5 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) r5_9 (r9_2 G r2_9) (r2_0 G r0_2))
                      · rcases e37 G with r4_7|b4_7
                        · exact b910_311 G r0_2 b4_6 b8_10 r5_9 b1_7 r3_11 b5_11 r0_9 r1_3 r2_9 b4_10 r4_7
                        · rcases e49 G with r6_9|b6_9
                          · rcases e54 G with r7_10|b7_10
                            · exact Or.inl (fast9 76417786198305 0 1 3 11 10 7 6 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) r6_9 (r9_2 G r2_9) (r2_0 G r0_2))
                            · rcases e24 G with r2_8|b2_8
                              · exact b910_312 G r0_2 b4_6 b8_10 r5_9 b1_7 r3_11 b5_11 r0_9 r1_3 r2_9 b4_10 b4_7 r6_9 b7_10 r2_8
                              · exact b910_313 G r0_2 b4_6 b8_10 r5_9 b1_7 r3_11 b5_11 r0_9 r1_3 r2_9 b4_10 b4_7 r6_9 b7_10 b2_8
                          · exact b910_314 G r0_2 b4_6 b8_10 r5_9 b1_7 r3_11 b5_11 r0_9 r1_3 r2_9 b4_10 b4_7 b6_9
                    · exact b910_315 G r0_2 b4_6 b8_10 r5_9 b1_7 r3_11 b5_11 r0_9 r1_3 b2_9
                  · exact b910_316 G r0_2 b4_6 b8_10 r5_9 b1_7 r3_11 b5_11 r0_9 b1_3
                · exact Or.inr (fast10 132668123840545 0 1 7 6 4 5 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
            · rcases e16 G with r1_8|b1_8
              · rcases e20 G with r2_4|b2_4
                · rcases e29 G with r3_5|b3_5
                  · rcases e7 G with r0_9|b0_9
                    · rcases e8 G with r0_10|b0_10
                      · exact b910_317 G r0_2 b4_6 b8_10 r5_9 b1_7 b3_11 r1_8 r2_4 r3_5 r0_9 r0_10
                      · exact b910_318 G r0_2 b4_6 b8_10 r5_9 b1_7 b3_11 r1_8 r2_4 r3_5 r0_9 b0_10
                    · exact b910_319 G r0_2 b4_6 b8_10 r5_9 b1_7 b3_11 r1_8 r2_4 r3_5 b0_9
                  · exact b910_320 G r0_2 b4_6 b8_10 r5_9 b1_7 b3_11 r1_8 r2_4 b3_5
                · rcases e43 G with r5_7|b5_7
                  · exact b910_321 G r0_2 b4_6 b8_10 r5_9 b1_7 b3_11 r1_8 b2_4 r5_7
                  · rcases e6 G with r0_8|b0_8
                    · rcases e17 G with r1_9|b1_9
                      · rcases e49 G with r6_9|b6_9
                        · rcases e8 G with r0_10|b0_10
                          · rcases e28 G with r3_4|b3_4
                            · exact b910_322 G r0_2 b4_6 b8_10 r5_9 b1_7 b3_11 r1_8 b2_4 b5_7 r0_8 r1_9 r6_9 r0_10 r3_4
                            · exact b910_323 G r0_2 b4_6 b8_10 r5_9 b1_7 b3_11 r1_8 b2_4 b5_7 r0_8 r1_9 r6_9 r0_10 b3_4
                          · exact b910_324 G r0_2 b4_6 b8_10 r5_9 b1_7 b3_11 r1_8 b2_4 b5_7 r0_8 r1_9 r6_9 b0_10
                        · exact Or.inr (fast10 57610671366400 2 3 11 10 8 9 6 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_5 G b5_7) (b5_4 G) (b4_2 G b2_4))
                      · exact Or.inr (fast10 132667785110800 1 7 5 4 2 3 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_5 G b5_7) (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_1 G b1_9))
                    · exact Or.inr (fast10 150676852536865 0 1 7 5 4 2 3 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_5 G b5_7) (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))
              · rcases e21 G with r2_5|b2_5
                · rcases e31 G with r3_7|b3_7
                  · rcases e7 G with r0_9|b0_9
                    · rcases e20 G with r2_4|b2_4
                      · rcases e29 G with r3_5|b3_5
                        · exact b910_325 G r0_2 b4_6 b8_10 r5_9 b1_7 b3_11 b1_8 r2_5 r3_7 r0_9 r2_4 r3_5
                        · exact b910_326 G r0_2 b4_6 b8_10 r5_9 b1_7 b3_11 b1_8 r2_5 r3_7 r0_9 r2_4 b3_5
                      · exact b910_327 G r0_2 b4_6 b8_10 r5_9 b1_7 b3_11 b1_8 r2_5 r3_7 r0_9 b2_4
                    · exact b910_328 G r0_2 b4_6 b8_10 r5_9 b1_7 b3_11 b1_8 r2_5 r3_7 b0_9
                  · rcases e3 G with r0_5|b0_5
                    · rcases e58 G with r9_10|b9_10
                      · rcases e27 G with r2_11|b2_11
                        · rcases e2 G with r0_4|b0_4
                          · rcases e47 G with r5_11|b5_11
                            · exact b910_329 G r0_2 b4_6 b8_10 r5_9 b1_7 b3_11 b1_8 r2_5 b3_7 r0_5 r9_10 r2_11 r0_4 r5_11
                            · exact b910_330 G r0_2 b4_6 b8_10 r5_9 b1_7 b3_11 b1_8 r2_5 b3_7 r0_5 r9_10 r2_11 r0_4 b5_11
                          · rcases e17 G with r1_9|b1_9
                            · rcases e42 G with r5_6|b5_6
                              · rcases e23 G with r2_7|b2_7
                                · exact Or.inl (fast9 92567157868065 0 1 9 10 11 2 7 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 r9_10 (r10_11 G) (r11_2 G r2_11) r2_7 (r7_6 G) (r6_5 G r5_6) (r5_0 G r0_5))
                                · exact Or.inr (fast10 92374160795425 0 1 8 10 11 3 2 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 b8_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_7 (b7_6 G) (b6_4 G b4_6) (b4_0 G b0_4))
                              · exact Or.inr (fast10 92373885018145 0 1 8 10 11 3 7 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 b8_10 (b10_11 G) (b11_3 G b3_11) b3_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) (b4_0 G b0_4))
                            · exact Or.inr (fast10 111276311867425 0 1 9 8 10 11 3 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_3 G b3_11) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_0 G b0_4))
                        · exact b910_331 G r0_2 b4_6 b8_10 r5_9 b1_7 b3_11 b1_8 r2_5 b3_7 r0_5 r9_10 b2_11
                      · rcases e2 G with r0_4|b0_4
                        · rcases e20 G with r2_4|b2_4
                          · rcases e13 G with r1_5|b1_5
                            · rcases e27 G with r2_11|b2_11
                              · exact b910_332 G r0_2 b4_6 b8_10 r5_9 b1_7 b3_11 b1_8 r2_5 b3_7 r0_5 b9_10 r0_4 r2_4 r1_5 r2_11
                              · exact b910_333 G r0_2 b4_6 b8_10 r5_9 b1_7 b3_11 b1_8 r2_5 b3_7 r0_5 b9_10 r0_4 r2_4 r1_5 b2_11
                            · exact Or.inr (fast10 132604231901200 1 5 4 6 7 3 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_6 (b6_7 G) (b7_3 G b3_7) b3_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_1 G b1_8))
                          · exact Or.inr (fast10 132603407787280 1 7 6 4 2 3 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) (b6_4 G b4_6) (b4_2 G b2_4) (b2_3 G) b3_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_1 G b1_8))
                        · exact Or.inr (fast10 111340736376865 0 1 8 9 10 11 3 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_10 (b10_11 G) (b11_3 G b3_11) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_0 G b0_4))
                    · exact Or.inr (fast10 92373886001185 0 1 8 10 11 3 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 b8_10 (b10_11 G) (b11_3 G b3_11) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                · exact Or.inr (fast10 150676635416080 1 7 6 4 5 2 3 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_1 G b1_8))
        · rcases e55 G with r7_11|b7_11
          · rcases e15 G with r1_7|b1_7
            · rcases e35 G with r3_11|b3_11
              · rcases e19 G with r1_11|b1_11
                · rcases e42 G with r5_6|b5_6
                  · rcases e28 G with r3_4|b3_4
                    · exact Or.inl (fast9 52777722546465 0 1 11 7 6 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_7 G r7_11) (r7_6 G) (r6_5 G r5_6) (r5_4 G) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
                    · rcases e2 G with r0_4|b0_4
                      · exact Or.inl (fast9 70370481222225 0 2 3 11 1 7 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_1 G r1_11) r1_7 (r7_6 G) (r6_5 G r5_6) (r5_4 G) (r4_0 G r0_4))
                      · rcases e27 G with r2_11|b2_11
                        · rcases e40 G with r4_10|b4_10
                          · exact Or.inl (fast9 148434947803425 0 1 7 6 5 4 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_5 G r5_6) (r5_4 G) r4_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
                          · rcases e38 G with r4_8|b4_8
                            · exact b910_334 G r0_2 b4_6 b8_10 b5_9 r7_11 r1_7 r3_11 r1_11 r5_6 b3_4 b0_4 r2_11 b4_10 r4_8
                            · rcases e39 G with r4_9|b4_9
                              · exact b910_335 G r0_2 b4_6 b8_10 b5_9 r7_11 r1_7 r3_11 r1_11 r5_6 b3_4 b0_4 r2_11 b4_10 b4_8 r4_9
                              · rcases e11 G with r1_3|b1_3
                                · exact b910_336 G r0_2 b4_6 b8_10 b5_9 r7_11 r1_7 r3_11 r1_11 r5_6 b3_4 b0_4 r2_11 b4_10 b4_8 b4_9 r1_3
                                · exact b910_337 G r0_2 b4_6 b8_10 b5_9 r7_11 r1_7 r3_11 r1_11 r5_6 b3_4 b0_4 r2_11 b4_10 b4_8 b4_9 b1_3
                        · exact b910_338 G r0_2 b4_6 b8_10 b5_9 r7_11 r1_7 r3_11 r1_11 r5_6 b3_4 b0_4 b2_11
                  · rcases e31 G with r3_7|b3_7
                    · rcases e58 G with r9_10|b9_10
                      · rcases e48 G with r6_8|b6_8
                        · rcases e39 G with r4_9|b4_9
                          · rcases e3 G with r0_5|b0_5
                            · exact Or.inl (fast9 95039851610145 0 1 7 3 11 10 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) r3_11 (r11_10 G) (r10_9 G r9_10) (r9_4 G r4_9) (r4_5 G) (r5_0 G r0_5))
                            · rcases e21 G with r2_5|b2_5
                              · exact Or.inl (fast9 434672961825 0 1 7 6 8 9 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) (r5_2 G r2_5) (r2_0 G r0_2))
                              · rcases e13 G with r1_5|b1_5
                                · exact Or.inl (fast9 130085972904225 0 1 5 4 9 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 r9_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                                · rcases e29 G with r3_5|b3_5
                                  · exact Or.inl (fast9 57518209796385 0 1 11 10 9 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_9 G r9_10) (r9_4 G r4_9) (r4_5 G) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
                                  · rcases e2 G with r0_4|b0_4
                                    · exact Or.inl (fast9 53357822165025 0 1 11 3 7 6 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) r3_7 (r7_6 G) r6_8 (r8_9 G) (r9_4 G r4_9) (r4_0 G r0_4))
                                    · rcases e27 G with r2_11|b2_11
                                      · exact Or.inl (fast9 148868733864225 0 1 7 6 8 9 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_8 (r8_9 G) r9_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
                                      · rcases e17 G with r1_9|b1_9
                                        · exact Or.inl (fast9 123370335144225 0 1 9 8 6 7 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) r7_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                                        · exact Or.inr (fast10 111274022831905 0 1 9 8 10 11 2 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_5 (b5_4 G) (b4_0 G b0_4))
                          · rcases e8 G with r0_10|b0_10
                            · exact Or.inl (fast9 63253426225185 0 1 11 3 7 6 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) r3_7 (r7_6 G) r6_8 (r8_9 G) r9_10 (r10_0 G r0_10))
                            · rcases e23 G with r2_7|b2_7
                              · exact Or.inl (fast9 57546236758305 0 1 11 10 9 8 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_2 G r2_7) (r2_0 G r0_2))
                              · rcases e1 G with r0_3|b0_3
                                · exact Or.inl (fast9 148868733898785 0 1 7 6 8 9 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_8 (r8_9 G) r9_10 (r10_11 G) (r11_3 G r3_11) (r3_0 G r0_3))
                                · exact Or.inr (fast10 11584692167425 0 3 2 7 6 4 5 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 (b3_2 G) b2_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_0 G b0_10))
                        · exact b910_339 G r0_2 b4_6 b8_10 b5_9 r7_11 r1_7 r3_11 r1_11 b5_6 r3_7 r9_10 b6_8
                      · rcases e46 G with r5_10|b5_10
                        · exact b910_340 G r0_2 b4_6 b8_10 b5_9 r7_11 r1_7 r3_11 r1_11 b5_6 r3_7 b9_10 r5_10
                        · rcases e48 G with r6_8|b6_8
                          · exact b910_341 G r0_2 b4_6 b8_10 b5_9 r7_11 r1_7 r3_11 r1_11 b5_6 r3_7 b9_10 b5_10 r6_8
                          · rcases e12 G with r1_4|b1_4
                            · rcases e44 G with r5_8|b5_8
                              · exact b910_342 G r0_2 b4_6 b8_10 b5_9 r7_11 r1_7 r3_11 r1_11 b5_6 r3_7 b9_10 b5_10 b6_8 r1_4 r5_8
                              · rcases e4 G with r0_6|b0_6
                                · exact b910_343 G r0_2 b4_6 b8_10 b5_9 r7_11 r1_7 r3_11 r1_11 b5_6 r3_7 b9_10 b5_10 b6_8 r1_4 b5_8 r0_6
                                · rcases e26 G with r2_10|b2_10
                                  · exact b910_344 G r0_2 b4_6 b8_10 b5_9 r7_11 r1_7 r3_11 r1_11 b5_6 r3_7 b9_10 b5_10 b6_8 r1_4 b5_8 b0_6 r2_10
                                  · exact b910_345 G r0_2 b4_6 b8_10 b5_9 r7_11 r1_7 r3_11 r1_11 b5_6 r3_7 b9_10 b5_10 b6_8 r1_4 b5_8 b0_6 b2_10
                            · rcases e52 G with r7_8|b7_8
                              · rcases e33 G with r3_9|b3_9
                                · exact b910_346 G r0_2 b4_6 b8_10 b5_9 r7_11 r1_7 r3_11 r1_11 b5_6 r3_7 b9_10 b5_10 b6_8 b1_4 r7_8 r3_9
                                · rcases e8 G with r0_10|b0_10
                                  · exact b910_347 G r0_2 b4_6 b8_10 b5_9 r7_11 r1_7 r3_11 r1_11 b5_6 r3_7 b9_10 b5_10 b6_8 b1_4 r7_8 b3_9 r0_10
                                  · exact b910_348 G r0_2 b4_6 b8_10 b5_9 r7_11 r1_7 r3_11 r1_11 b5_6 r3_7 b9_10 b5_10 b6_8 b1_4 r7_8 b3_9 b0_10
                              · exact b910_349 G r0_2 b4_6 b8_10 b5_9 r7_11 r1_7 r3_11 r1_11 b5_6 r3_7 b9_10 b5_10 b6_8 b1_4 b7_8
                    · rcases e8 G with r0_10|b0_10
                      · rcases e24 G with r2_8|b2_8
                        · exact b910_350 G r0_2 b4_6 b8_10 b5_9 r7_11 r1_7 r3_11 r1_11 b5_6 b3_7 r0_10 r2_8
                        · exact b910_351 G r0_2 b4_6 b8_10 b5_9 r7_11 r1_7 r3_11 r1_11 b5_6 b3_7 r0_10 b2_8
                      · exact b910_352 G r0_2 b4_6 b8_10 b5_9 r7_11 r1_7 r3_11 r1_11 b5_6 b3_7 b0_10
                · rcases e5 G with r0_7|b0_7
                  · rcases e11 G with r1_3|b1_3
                    · rcases e58 G with r9_10|b9_10
                      · exact b910_353 G r0_2 b4_6 b8_10 b5_9 r7_11 r1_7 r3_11 b1_11 r0_7 r1_3 r9_10
                      · rcases e3 G with r0_5|b0_5
                        · rcases e40 G with r4_10|b4_10
                          · exact Or.inl (fast9 113251049812545 0 2 3 1 7 11 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) (r3_1 G r1_3) r1_7 r7_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) (r5_0 G r0_5))
                          · rcases e52 G with r7_8|b7_8
                            · rcases e39 G with r4_9|b4_9
                              · exact Or.inl (fast9 70876902469665 0 1 3 11 7 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_11 (r11_7 G r7_11) r7_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) (r5_0 G r0_5))
                              · rcases e38 G with r4_8|b4_8
                                · exact b910_354 G r0_2 b4_6 b8_10 b5_9 r7_11 r1_7 r3_11 b1_11 r0_7 r1_3 b9_10 r0_5 b4_10 r7_8 b4_9 r4_8
                                · rcases e4 G with r0_6|b0_6
                                  · rcases e25 G with r2_9|b2_9
                                    · exact b910_355 G r0_2 b4_6 b8_10 b5_9 r7_11 r1_7 r3_11 b1_11 r0_7 r1_3 b9_10 r0_5 b4_10 r7_8 b4_9 b4_8 r0_6 r2_9
                                    · exact b910_356 G r0_2 b4_6 b8_10 b5_9 r7_11 r1_7 r3_11 b1_11 r0_7 r1_3 b9_10 r0_5 b4_10 r7_8 b4_9 b4_8 r0_6 b2_9
                                  · rcases e25 G with r2_9|b2_9
                                    · rcases e43 G with r5_7|b5_7
                                      · rcases e28 G with r3_4|b3_4
                                        · exact Or.inl (fast9 581436717345 0 1 3 4 5 7 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_4 (r4_5 G) r5_7 r7_8 (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
                                        · rcases e22 G with r2_6|b2_6
                                          · rcases e46 G with r5_10|b5_10
                                            · exact Or.inl (fast9 131943099282465 0 1 3 2 6 7 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_6 (r6_7 G) r7_11 (r11_10 G) (r10_5 G r5_10) (r5_0 G r0_5))
                                            · rcases e41 G with r4_11|b4_11
                                              · exact Or.inl (fast9 123147006784545 0 1 3 2 6 7 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_6 (r6_7 G) r7_11 (r11_4 G r4_11) (r4_5 G) (r5_0 G r0_5))
                                              · rcases e37 G with r4_7|b4_7
                                                · exact Or.inl (fast9 371256210465 0 1 3 2 9 8 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_9 (r9_8 G) (r8_7 G r7_8) (r7_4 G r4_7) (r4_5 G) (r5_0 G r0_5))
                                                · exact Or.inr (fast10 57619575734305 0 1 11 10 5 9 8 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_5 G b5_10) b5_9 (b9_8 G) (b8_4 G b4_8) b4_7 (b7_6 G) (b6_0 G b0_6))
                                          · exact Or.inr (fast10 57608564607265 0 1 11 10 8 9 4 3 2 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_4 G b4_9) (b4_3 G b3_4) (b3_2 G) b2_6 (b6_0 G b0_6))
                                      · exact Or.inr (fast10 57684003192865 0 1 11 10 4 8 9 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_4 G b4_10) b4_8 (b8_9 G) (b9_5 G b5_9) b5_7 (b7_6 G) (b6_0 G b0_6))
                                    · rcases e28 G with r3_4|b3_4
                                      · rcases e21 G with r2_5|b2_5
                                        · rcases e30 G with r3_6|b3_6
                                          · rcases e26 G with r2_10|b2_10
                                            · exact Or.inl (fast9 148436491187745 0 1 3 4 5 2 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_4 (r4_5 G) (r5_2 G r2_5) r2_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
                                            · rcases e37 G with r4_7|b4_7
                                              · rcases e18 G with r1_10|b1_10
                                                · exact Or.inl (fast9 73669702866465 0 1 10 11 3 2 5 4 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_5 (r5_4 G) r4_7 (r7_0 G r0_7))
                                                · rcases e33 G with r3_9|b3_9
                                                  · exact Or.inl (fast9 297972218145 0 1 3 9 8 7 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_9 (r9_8 G) (r8_7 G r7_8) (r7_4 G r4_7) (r4_5 G) (r5_2 G r2_5) (r2_0 G r0_2))
                                                  · exact Or.inr (fast10 57655817757985 0 1 11 10 2 3 9 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_9 (b9_5 G b5_9) (b5_4 G) b4_6 (b6_0 G b0_6))
                                              · exact Or.inr (fast10 57589513061665 0 1 11 10 2 9 5 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_2 G b2_10) b2_9 (b9_5 G b5_9) (b5_4 G) b4_7 (b7_6 G) (b6_0 G b0_6))
                                          · exact Or.inr (fast10 57655815411745 0 1 11 10 4 5 9 2 3 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_9 (b9_2 G b2_9) (b2_3 G) b3_6 (b6_0 G b0_6))
                                        · exact Or.inr (fast10 57608573093665 0 1 11 10 8 9 2 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9) b2_5 (b5_4 G) b4_6 (b6_0 G b0_6))
                                      · exact Or.inr (fast10 57608564737825 0 1 11 10 8 9 2 3 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_4 b4_6 (b6_0 G b0_6))
                            · exact b910_357 G r0_2 b4_6 b8_10 b5_9 r7_11 r1_7 r3_11 b1_11 r0_7 r1_3 b9_10 r0_5 b4_10 b7_8
                        · exact b910_358 G r0_2 b4_6 b8_10 b5_9 r7_11 r1_7 r3_11 b1_11 r0_7 r1_3 b9_10 b0_5
                    · rcases e22 G with r2_6|b2_6
                      · rcases e2 G with r0_4|b0_4
                        · exact b910_359 G r0_2 b4_6 b8_10 b5_9 r7_11 r1_7 r3_11 b1_11 r0_7 b1_3 r2_6 r0_4
                        · exact b910_360 G r0_2 b4_6 b8_10 b5_9 r7_11 r1_7 r3_11 b1_11 r0_7 b1_3 r2_6 b0_4
                      · exact Or.inr (fast10 186332934906640 1 3 2 6 4 5 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_6 (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_1 G b1_11))
                  · exact Or.inr (fast10 57611239555105 0 1 11 10 8 9 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
              · rcases e23 G with r2_7|b2_7
                · rcases e14 G with r1_6|b1_6
                  · rcases e20 G with r2_4|b2_4
                    · rcases e46 G with r5_10|b5_10
                      · exact Or.inl (fast9 94559131928865 0 1 6 7 11 10 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) (r4_2 G r2_4) (r2_0 G r0_2))
                      · rcases e11 G with r1_3|b1_3
                        · rcases e58 G with r9_10|b9_10
                          · rcases e38 G with r4_8|b4_8
                            · exact Or.inl (fast9 76309489781025 0 1 7 11 10 9 8 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_4 G r4_8) (r4_2 G r2_4) (r2_0 G r0_2))
                            · rcases e6 G with r0_8|b0_8
                              · exact Or.inl (fast9 113839450371105 0 1 3 2 7 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_7 r7_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_0 G r0_8))
                              · rcases e5 G with r0_7|b0_7
                                · rcases e44 G with r5_8|b5_8
                                  · exact Or.inl (fast9 148870281757185 0 2 4 5 8 9 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_4 (r4_5 G) r5_8 (r8_9 G) r9_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
                                  · rcases e39 G with r4_9|b4_9
                                    · exact Or.inl (fast9 148848802870305 0 1 3 2 4 9 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_4 r4_9 r9_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
                                    · rcases e24 G with r2_8|b2_8
                                      · exact Or.inl (fast9 148870277379105 0 1 3 2 8 9 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_8 (r8_9 G) r9_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
                                      · rcases e17 G with r1_9|b1_9
                                        · rcases e43 G with r5_7|b5_7
                                          · exact Or.inl (fast9 92566753642785 0 1 9 10 11 7 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 r9_10 (r10_11 G) (r11_7 G r7_11) (r7_5 G r5_7) (r5_4 G) (r4_2 G r2_4) (r2_0 G r0_2))
                                          · exact Or.inr (fast10 57837763436800 2 3 11 10 5 7 6 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_10 G) (b10_5 G b5_10) b5_7 (b7_6 G) (b6_4 G b4_6) b4_9 (b9_8 G) (b8_2 G b2_8))
                                        · exact Or.inr (fast10 129991485720865 0 1 9 4 5 10 11 3 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_4 G b4_9) (b4_5 G) b5_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_8 (b8_0 G b0_8))
                                · rcases e24 G with r2_8|b2_8
                                  · exact Or.inl (fast9 95074520140065 0 1 6 7 11 10 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_2 G r2_8) (r2_0 G r0_2))
                                  · exact Or.inr (fast10 129785914493185 0 7 6 4 5 10 11 3 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_8 (b8_0 G b0_8))
                          · rcases e52 G with r7_8|b7_8
                            · rcases e59 G with r9_11|b9_11
                              · exact b910_361 G r0_2 b4_6 b8_10 b5_9 r7_11 r1_7 b3_11 r2_7 r1_6 r2_4 b5_10 r1_3 b9_10 r7_8 r9_11
                              · exact b910_362 G r0_2 b4_6 b8_10 b5_9 r7_11 r1_7 b3_11 r2_7 r1_6 r2_4 b5_10 r1_3 b9_10 r7_8 b9_11
                            · exact b910_363 G r0_2 b4_6 b8_10 b5_9 r7_11 r1_7 b3_11 r2_7 r1_6 r2_4 b5_10 r1_3 b9_10 b7_8
                        · exact b910_364 G r0_2 b4_6 b8_10 b5_9 r7_11 r1_7 b3_11 r2_7 r1_6 r2_4 b5_10 b1_3
                    · rcases e43 G with r5_7|b5_7
                      · rcases e16 G with r1_8|b1_8
                        · rcases e58 G with r9_10|b9_10
                          · rcases e33 G with r3_9|b3_9
                            · exact Or.inl (fast9 95040160434465 0 1 6 7 11 10 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_11 (r11_10 G) (r10_9 G r9_10) (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
                            · rcases e9 G with r0_11|b0_11
                              · exact Or.inl (fast9 167633445978705 0 2 7 6 1 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_7 (r7_6 G) (r6_1 G r1_6) r1_8 (r8_9 G) r9_10 (r10_11 G) (r11_0 G r0_11))
                              · rcases e11 G with r1_3|b1_3
                                · rcases e5 G with r0_7|b0_7
                                  · exact Or.inl (fast9 148870277378625 0 2 3 1 8 9 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) (r3_1 G r1_3) r1_8 (r8_9 G) r9_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
                                  · exact Or.inr (fast10 186333448660225 0 7 6 4 2 3 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 (b7_6 G) (b6_4 G b4_6) (b4_2 G b2_4) (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                                · exact Or.inr (fast10 186332867802145 0 1 3 2 4 5 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_4 (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                          · rcases e4 G with r0_6|b0_6
                            · rcases e39 G with r4_9|b4_9
                              · rcases e28 G with r3_4|b3_4
                                · exact Or.inl (fast9 290061641505 0 1 8 9 4 3 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_4 G r4_9) (r4_3 G r3_4) (r3_2 G) r2_7 (r7_6 G) (r6_0 G r0_6))
                                · rcases e29 G with r3_5|b3_5
                                  · exact Or.inl (fast9 442537161345 0 2 3 5 4 9 8 1 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_5 (r5_4 G) r4_9 (r9_8 G) (r8_1 G r1_8) r1_6 (r6_0 G r0_6))
                                  · rcases e32 G with r3_8|b3_8
                                    · exact Or.inl (fast9 443191494945 0 1 7 5 4 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) (r5_4 G) r4_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                                    · rcases e10 G with r1_2|b1_2
                                      · exact Or.inl (fast9 363083465265 0 2 1 8 9 4 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_1 G r1_2) r1_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) r5_7 (r7_6 G) (r6_0 G r0_6))
                                      · rcases e8 G with r0_10|b0_10
                                        · exact Or.inl (fast9 150922741481505 0 1 8 9 4 5 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) r5_7 r7_11 (r11_10 G) (r10_0 G r0_10))
                                        · exact Or.inr (fast10 169767177847585 0 1 2 4 5 9 8 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_4 (b4_5 G) b5_9 (b9_8 G) (b8_3 G b3_8) b3_11 (b11_10 G) (b10_0 G b0_10))
                              · rcases e34 G with r3_10|b3_10
                                · rcases e59 G with r9_11|b9_11
                                  · exact Or.inl (fast9 92801509372545 0 2 3 10 11 9 8 1 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_10 (r10_11 G) (r11_9 G r9_11) (r9_8 G) (r8_1 G r1_8) r1_6 (r6_0 G r0_6))
                                  · rcases e33 G with r3_9|b3_9
                                    · exact Or.inl (fast9 130032282392865 0 1 8 9 3 10 11 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_3 G r3_9) r3_10 (r10_11 G) (r11_7 G r7_11) (r7_2 G r2_7) (r2_0 G r0_2))
                                    · rcases e52 G with r7_8|b7_8
                                      · rcases e57 G with r8_11|b8_11
                                        · exact Or.inl (fast9 113272296605985 0 1 6 7 8 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_8 r8_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
                                        · rcases e13 G with r1_5|b1_5
                                          · rcases e41 G with r4_11|b4_11
                                            · exact Or.inl (fast9 113250507524385 0 1 7 5 4 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) (r5_4 G) r4_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
                                            · rcases e40 G with r4_10|b4_10
                                              · exact Or.inl (fast9 5499860051745 0 1 5 4 10 3 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_3 G r3_10) (r3_2 G) r2_7 (r7_6 G) (r6_0 G r0_6))
                                              · rcases e28 G with r3_4|b3_4
                                                · exact Or.inl (fast9 129744522991905 0 1 5 4 3 10 11 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_3 G r3_4) r3_10 (r10_11 G) (r11_7 G r7_11) (r7_2 G r2_7) (r2_0 G r0_2))
                                                · rcases e3 G with r0_5|b0_5
                                                  · exact Or.inl (fast9 92360714236545 0 2 3 10 11 7 6 1 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_1 G r1_6) r1_5 (r5_0 G r0_5))
                                                  · rcases e19 G with r1_11|b1_11
                                                    · exact Or.inl (fast9 92361282564705 0 2 3 10 11 1 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_10 (r10_11 G) (r11_1 G r1_11) r1_5 r5_7 (r7_6 G) (r6_0 G r0_6))
                                                    · exact Or.inr (fast10 57608407447585 0 1 11 10 8 9 3 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_4 (b4_5 G) (b5_0 G b0_5))
                                          · rcases e6 G with r0_8|b0_8
                                            · exact Or.inl (fast9 92399359505025 0 2 3 10 11 7 6 1 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_1 G r1_6) r1_8 (r8_0 G r0_8))
                                            · exact Or.inr (fast10 167649756865825 0 1 5 4 2 3 9 10 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_9 b9_10 (b10_11 G) (b11_8 G b8_11) (b8_0 G b0_8))
                                      · rcases e42 G with r5_6|b5_6
                                        · exact Or.inl (fast9 113251094399265 0 1 6 5 7 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_5 G r5_6) r5_7 r7_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
                                        · exact Or.inr (fast10 76100253917440 2 3 9 11 10 8 7 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_9 b9_11 (b11_10 G) (b10_8 G b8_10) (b8_7 G b7_8) (b7_6 G) (b6_5 G b5_6) (b5_4 G) (b4_2 G b2_4))
                                · rcases e19 G with r1_11|b1_11
                                  · exact b910_365 G r0_2 b4_6 b8_10 b5_9 r7_11 r1_7 b3_11 r2_7 r1_6 b2_4 r5_7 r1_8 b9_10 r0_6 b4_9 b3_10 r1_11
                                  · exact b910_366 G r0_2 b4_6 b8_10 b5_9 r7_11 r1_7 b3_11 r2_7 r1_6 b2_4 r5_7 r1_8 b9_10 r0_6 b4_9 b3_10 b1_11
                            · exact b910_367 G r0_2 b4_6 b8_10 b5_9 r7_11 r1_7 b3_11 r2_7 r1_6 b2_4 r5_7 r1_8 b9_10 b0_6
                        · exact b910_368 G r0_2 b4_6 b8_10 b5_9 r7_11 r1_7 b3_11 r2_7 r1_6 b2_4 r5_7 b1_8
                      · exact Or.inr (fast10 57610702823680 2 3 11 10 8 9 5 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) b5_7 (b7_6 G) (b6_4 G b4_6) (b4_2 G b2_4))
                  · exact b910_369 G r0_2 b4_6 b8_10 b5_9 r7_11 r1_7 b3_11 r2_7 b1_6
                · exact Or.inr (fast10 57611239563520 2 3 11 10 8 9 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) (b7_2 G b2_7))
            · rcases e9 G with r0_11|b0_11
              · rcases e34 G with r3_10|b3_10
                · rcases e11 G with r1_3|b1_3
                  · rcases e6 G with r0_8|b0_8
                    · rcases e49 G with r6_9|b6_9
                      · exact Or.inl (fast9 92949115318305 0 1 3 10 11 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) r6_9 (r9_8 G) (r8_0 G r0_8))
                      · rcases e27 G with r2_11|b2_11
                        · exact b910_370 G r0_2 b4_6 b8_10 b5_9 r7_11 b1_7 r0_11 r3_10 r1_3 r0_8 b6_9 r2_11
                        · exact b910_371 G r0_2 b4_6 b8_10 b5_9 r7_11 b1_7 r0_11 r3_10 r1_3 r0_8 b6_9 b2_11
                    · exact b910_372 G r0_2 b4_6 b8_10 b5_9 r7_11 b1_7 r0_11 r3_10 r1_3 b0_8
                  · rcases e25 G with r2_9|b2_9
                    · rcases e6 G with r0_8|b0_8
                      · exact b910_373 G r0_2 b4_6 b8_10 b5_9 r7_11 b1_7 r0_11 r3_10 b1_3 r2_9 r0_8
                      · rcases e47 G with r5_11|b5_11
                        · exact b910_374 G r0_2 b4_6 b8_10 b5_9 r7_11 b1_7 r0_11 r3_10 b1_3 r2_9 b0_8 r5_11
                        · rcases e22 G with r2_6|b2_6
                          · rcases e40 G with r4_10|b4_10
                            · rcases e31 G with r3_7|b3_7
                              · rcases e44 G with r5_8|b5_8
                                · exact Or.inl (fast9 76519950393600 2 3 7 11 10 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 r7_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) r5_8 (r8_9 G) (r9_2 G r2_9))
                                · rcases e7 G with r0_9|b0_9
                                  · rcases e24 G with r2_8|b2_8
                                    · exact Or.inl (fast9 167277785805825 0 9 8 2 6 7 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_9 (r9_8 G) (r8_2 G r2_8) r2_6 (r6_7 G) (r7_3 G r3_7) r3_10 (r10_11 G) (r11_0 G r0_11))
                                    · exact Or.inr (fast10 111070697497360 1 3 2 8 10 11 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_8 b8_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_6 (b6_7 G) (b7_1 G b1_7))
                                  · exact Or.inr (fast10 132668123840545 0 1 7 6 4 5 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                              · exact Or.inr (fast10 150677208051745 0 1 3 7 6 4 5 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))
                            · exact Or.inr (fast10 130404678172705 0 1 7 6 4 10 11 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) b4_10 (b10_11 G) (b11_5 G b5_11) b5_9 (b9_8 G) (b8_0 G b0_8))
                          · exact Or.inr (fast10 150676134310945 0 1 3 2 6 4 5 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_6 (b6_4 G b4_6) (b4_5 G) b5_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))
                    · rcases e41 G with r4_11|b4_11
                      · rcases e46 G with r5_10|b5_10
                        · rcases e4 G with r0_6|b0_6
                          · exact Or.inl (fast9 127545652949505 0 2 3 10 5 4 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_10 (r10_5 G r5_10) (r5_4 G) r4_11 (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
                          · rcases e37 G with r4_7|b4_7
                            · rcases e51 G with r6_11|b6_11
                              · exact Or.inl (fast9 162729739825665 0 2 3 10 5 4 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_10 (r10_5 G r5_10) (r5_4 G) r4_7 (r7_6 G) r6_11 (r11_0 G r0_11))
                              · rcases e13 G with r1_5|b1_5
                                · exact Or.inl (fast9 113251043281185 0 1 5 4 7 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_7 r7_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
                                · exact Or.inr (fast10 130038870123280 1 3 2 9 8 10 11 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_11 G) (b11_6 G b6_11) (b6_4 G b4_6) (b4_5 G) (b5_1 G b1_5))
                            · rcases e44 G with r5_8|b5_8
                              · rcases e24 G with r2_8|b2_8
                                · rcases e19 G with r1_11|b1_11
                                  · rcases e51 G with r6_11|b6_11
                                    · rcases e14 G with r1_6|b1_6
                                      · exact Or.inl (fast9 87996421769505 0 1 6 7 11 4 5 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_11 (r11_4 G r4_11) (r4_5 G) r5_8 (r8_2 G r2_8) (r2_0 G r0_2))
                                      · rcases e8 G with r0_10|b0_10
                                        · exact Or.inl (fast9 62697938126625 0 1 11 4 5 8 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_4 G r4_11) (r4_5 G) r5_8 (r8_2 G r2_8) (r2_3 G) r3_10 (r10_0 G r0_10))
                                        · rcases e29 G with r3_5|b3_5
                                          · rcases e28 G with r3_4|b3_4
                                            · exact Or.inl (fast9 57208972138785 0 1 11 10 3 4 5 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_3 G r3_10) r3_4 (r4_5 G) r5_8 (r8_2 G r2_8) (r2_0 G r0_2))
                                            · exact Or.inr (fast10 11584651224865 0 1 6 7 4 3 2 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_4 G b4_7) (b4_3 G b3_4) (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_0 G b0_10))
                                          · exact Or.inr (fast10 11583582660385 0 1 6 4 5 3 2 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_0 G b0_10))
                                    · exact Or.inr (fast10 167569127637025 0 1 7 4 5 9 8 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_4 G b4_7) (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_6 G b6_11) (b6_0 G b0_6))
                                  · exact Or.inr (fast10 57610987896865 0 1 11 10 8 9 5 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_7 (b7_6 G) (b6_0 G b0_6))
                                · exact Or.inr (fast10 436383265825 0 1 3 2 8 9 5 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_7 (b7_6 G) (b6_0 G b0_6))
                              · exact Or.inr (fast10 371958756385 0 1 3 2 9 8 5 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_7 (b7_6 G) (b6_0 G b0_6))
                        · exact Or.inr (fast10 6896265732880 1 3 2 9 8 10 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_5 G b5_10) (b5_4 G) b4_6 (b6_7 G) (b7_1 G b1_7))
                      · exact Or.inr (fast10 130041560703760 1 3 2 9 8 10 11 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_11 G) (b11_4 G b4_11) b4_6 (b6_7 G) (b7_1 G b1_7))
                · rcases e10 G with r1_2|b1_2
                  · rcases e1 G with r0_3|b0_3
                    · rcases e22 G with r2_6|b2_6
                      · exact b910_375 G r0_2 b4_6 b8_10 b5_9 r7_11 b1_7 r0_11 b3_10 r1_2 r0_3 r2_6
                      · exact b910_376 G r0_2 b4_6 b8_10 b5_9 r7_11 b1_7 r0_11 b3_10 r1_2 r0_3 b2_6
                    · exact Or.inr (fast10 10411879800865 0 1 7 6 4 5 9 8 10 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_3 G b3_10) (b3_0 G b0_3))
                  · exact Or.inr (fast10 4834681434640 1 2 3 10 8 9 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_10 (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) (b7_1 G b1_7))
              · exact Or.inr (fast10 186333740204065 0 1 7 6 4 5 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
          · rcases e11 G with r1_3|b1_3
            · rcases e2 G with r0_4|b0_4
              · rcases e24 G with r2_8|b2_8
                · rcases e15 G with r1_7|b1_7
                  · rcases e29 G with r3_5|b3_5
                    · rcases e49 G with r6_9|b6_9
                      · rcases e37 G with r4_7|b4_7
                        · exact Or.inl (fast9 436057224225 0 1 3 2 8 9 6 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_4 G r4_7) (r4_0 G r0_4))
                        · rcases e51 G with r6_11|b6_11
                          · rcases e40 G with r4_10|b4_10
                            · exact Or.inl (fast9 131942838776385 0 2 3 1 7 6 11 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) (r3_1 G r1_3) r1_7 (r7_6 G) r6_11 (r11_10 G) (r10_4 G r4_10) (r4_0 G r0_4))
                            · rcases e46 G with r5_10|b5_10
                              · exact Or.inl (fast9 94558879779105 0 1 7 6 11 10 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_11 (r11_10 G) (r10_5 G r5_10) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
                              · rcases e8 G with r0_10|b0_10
                                · exact Or.inl (fast9 151067002156065 0 1 3 2 8 9 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_8 (r8_9 G) (r9_6 G r6_9) r6_11 (r11_10 G) (r10_0 G r0_10))
                                · rcases e16 G with r1_8|b1_8
                                  · rcases e34 G with r3_10|b3_10
                                    · exact Or.inl (fast9 92874473486625 0 1 3 10 11 6 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_10 (r10_11 G) (r11_6 G r6_11) r6_9 (r9_8 G) (r8_2 G r2_8) (r2_0 G r0_2))
                                    · rcases e27 G with r2_11|b2_11
                                      · exact Or.inl (fast9 87961811645985 0 1 7 6 11 2 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_11 (r11_2 G r2_11) (r2_3 G) r3_5 (r5_4 G) (r4_0 G r0_4))
                                      · exact Or.inr (fast10 179583729475840 2 3 10 8 9 5 4 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_10 (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_2 G b2_11))
                                  · exact Or.inr (fast10 169614824046625 0 1 8 9 5 4 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
                          · rcases e21 G with r2_5|b2_5
                            · exact Or.inl (fast9 370248582945 0 1 7 6 9 8 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_9 (r9_8 G) (r8_2 G r2_8) r2_5 (r5_4 G) (r4_0 G r0_4))
                            · rcases e28 G with r3_4|b3_4
                              · exact Or.inl (fast9 370240227105 0 1 7 6 9 8 2 3 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) r3_4 (r4_0 G r0_4))
                              · exact Or.inr (fast10 113903952666880 2 3 4 6 7 11 10 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_2 G b2_5))
                      · rcases e48 G with r6_8|b6_8
                        · exact Or.inl (fast9 22356260385 0 1 7 6 8 2 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_8 (r8_2 G r2_8) (r2_3 G) r3_5 (r5_4 G) (r4_0 G r0_4))
                        · rcases e8 G with r0_10|b0_10
                          · exact b910_377 G r0_2 b4_6 b8_10 b5_9 b7_11 r1_3 r0_4 r2_8 r1_7 r3_5 b6_9 b6_8 r0_10
                          · exact b910_378 G r0_2 b4_6 b8_10 b5_9 b7_11 r1_3 r0_4 r2_8 r1_7 r3_5 b6_9 b6_8 b0_10
                    · rcases e25 G with r2_9|b2_9
                      · rcases e20 G with r2_4|b2_4
                        · rcases e42 G with r5_6|b5_6
                          · rcases e7 G with r0_9|b0_9
                            · exact Or.inl (fast9 653713082145 0 1 7 6 5 4 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_5 G r5_6) (r5_4 G) (r4_2 G r2_4) r2_8 (r8_9 G) (r9_0 G r0_9))
                            · rcases e16 G with r1_8|b1_8
                              · exact Or.inl (fast9 225075331665 0 2 9 8 1 7 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_9 (r9_8 G) (r8_1 G r1_8) r1_7 (r7_6 G) (r6_5 G r5_6) (r5_4 G) (r4_0 G r0_4))
                              · exact Or.inr (fast10 93060794417185 0 1 8 10 11 7 6 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_0 G b0_9))
                          · rcases e7 G with r0_9|b0_9
                            · exact b910_379 G r0_2 b4_6 b8_10 b5_9 b7_11 r1_3 r0_4 r2_8 r1_7 b3_5 r2_9 r2_4 b5_6 r0_9
                            · exact b910_380 G r0_2 b4_6 b8_10 b5_9 b7_11 r1_3 r0_4 r2_8 r1_7 b3_5 r2_9 r2_4 b5_6 b0_9
                        · exact Or.inr (fast10 130041027109120 2 3 5 9 8 10 11 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_2 G b2_4))
                      · exact Or.inr (fast10 132668942721280 2 3 5 4 6 7 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9))
                  · rcases e9 G with r0_11|b0_11
                    · rcases e21 G with r2_5|b2_5
                      · rcases e4 G with r0_6|b0_6
                        · rcases e58 G with r9_10|b9_10
                          · rcases e54 G with r7_10|b7_10
                            · exact Or.inl (fast9 8132671583265 0 1 3 2 8 9 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_8 (r8_9 G) r9_10 (r10_7 G r7_10) (r7_6 G) (r6_0 G r0_6))
                            · rcases e29 G with r3_5|b3_5
                              · exact Or.inl (fast9 167632577770785 0 1 3 5 2 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_5 (r5_2 G r2_5) r2_8 (r8_9 G) r9_10 (r10_11 G) (r11_0 G r0_11))
                              · rcases e25 G with r2_9|b2_9
                                · rcases e51 G with r6_11|b6_11
                                  · exact Or.inl (fast9 148868012454945 0 1 3 2 8 9 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_8 (r8_9 G) r9_10 (r10_11 G) (r11_6 G r6_11) (r6_0 G r0_6))
                                  · rcases e6 G with r0_8|b0_8
                                    · rcases e41 G with r4_11|b4_11
                                      · exact Or.inl (fast9 148867862049825 0 1 3 2 8 9 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_8 (r8_9 G) r9_10 (r10_11 G) (r11_4 G r4_11) (r4_0 G r0_4))
                                      · rcases e23 G with r2_7|b2_7
                                        · rcases e47 G with r5_11|b5_11
                                          · exact Or.inl (fast9 113838113436705 0 1 3 2 5 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_5 r5_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_0 G r0_8))
                                          · rcases e32 G with r3_8|b3_8
                                            · exact Or.inl (fast9 167632576861185 0 4 5 2 3 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_8 (r8_9 G) r9_10 (r10_11 G) (r11_0 G r0_11))
                                            · rcases e17 G with r1_9|b1_9
                                              · exact Or.inl (fast9 167606807057505 0 4 5 2 3 1 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) (r5_2 G r2_5) (r2_3 G) (r3_1 G r1_3) r1_9 r9_10 (r10_11 G) (r11_0 G r0_11))
                                              · rcases e30 G with r3_6|b3_6
                                                · exact Or.inl (fast9 167608213059105 0 1 3 6 7 2 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_6 (r6_7 G) (r7_2 G r2_7) r2_9 r9_10 (r10_11 G) (r11_0 G r0_11))
                                                · exact Or.inr (fast10 132667837661200 1 7 6 3 5 4 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) (b6_3 G b3_6) b3_5 (b5_4 G) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_1 G b1_9))
                                        · exact Or.inr (fast10 130041563848960 2 3 5 9 8 10 11 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_4 G b4_11) b4_6 (b6_7 G) (b7_2 G b2_7))
                                    · exact Or.inr (fast10 93021316513825 0 1 7 10 11 6 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_10 (b10_11 G) (b11_6 G b6_11) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) (b8_0 G b0_8))
                                · exact Or.inr (fast10 132668942721280 2 3 5 4 6 7 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9))
                          · rcases e35 G with r3_11|b3_11
                            · exact b910_381 G r0_2 b4_6 b8_10 b5_9 b7_11 r1_3 r0_4 r2_8 b1_7 r0_11 r2_5 r0_6 b9_10 r3_11
                            · rcases e23 G with r2_7|b2_7
                              · rcases e26 G with r2_10|b2_10
                                · rcases e6 G with r0_8|b0_8
                                  · rcases e39 G with r4_9|b4_9
                                    · rcases e57 G with r8_11|b8_11
                                      · exact Or.inl (fast9 158845076124705 0 1 3 2 5 4 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_5 (r5_4 G) r4_9 (r9_8 G) r8_11 (r11_0 G r0_11))
                                      · rcases e16 G with r1_8|b1_8
                                        · exact Or.inl (fast9 290067908385 0 1 8 9 4 5 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) (r5_2 G r2_5) r2_7 (r7_6 G) (r6_0 G r0_6))
                                        · rcases e29 G with r3_5|b3_5
                                          · exact Or.inl (fast9 589256152065 0 6 7 2 3 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_5 (r5_4 G) r4_9 (r9_8 G) (r8_0 G r0_8))
                                          · exact Or.inr (fast10 132603413028880 1 7 6 4 5 3 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) b3_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_1 G b1_8))
                                    · rcases e59 G with r9_11|b9_11
                                      · rcases e1 G with r0_3|b0_3
                                        · rcases e46 G with r5_10|b5_10
                                          · exact Or.inl (fast9 130330787853345 0 1 3 2 5 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_5 r5_10 (r10_11 G) (r11_9 G r9_11) (r9_8 G) (r8_0 G r0_8))
                                          · rcases e48 G with r6_8|b6_8
                                            · exact Or.inl (fast9 158910937838625 0 1 3 2 7 6 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_7 (r7_6 G) r6_8 (r8_9 G) r9_11 (r11_0 G r0_11))
                                            · rcases e3 G with r0_5|b0_5
                                              · rcases e40 G with r4_10|b4_10
                                                · exact Or.inl (fast9 132375187633185 0 1 3 2 8 9 11 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_8 (r8_9 G) r9_11 (r11_10 G) (r10_4 G r4_10) (r4_0 G r0_4))
                                                · rcases e38 G with r4_8|b4_8
                                                  · exact Or.inl (fast9 158909500634145 0 1 3 2 5 4 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_5 (r5_4 G) r4_8 (r8_9 G) r9_11 (r11_0 G r0_11))
                                                  · rcases e10 G with r1_2|b1_2
                                                    · rcases e50 G with r6_10|b6_10
                                                      · exact Or.inl (fast9 130331940225825 0 1 2 7 6 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_7 (r7_6 G) r6_10 (r10_11 G) (r11_9 G r9_11) (r9_8 G) (r8_0 G r0_8))
                                                      · rcases e20 G with r2_4|b2_4
                                                        · rcases e54 G with r7_10|b7_10
                                                          · exact Or.inl (fast9 113612773393185 0 1 2 8 9 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_8 (r8_9 G) r9_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_0 G r0_6))
                                                          · rcases e18 G with r1_10|b1_10
                                                            · exact Or.inl (fast9 74036656211745 0 1 10 11 9 8 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_9 G r9_11) (r9_8 G) (r8_2 G r2_8) r2_4 (r4_5 G) (r5_0 G r0_5))
                                                            · rcases e29 G with r3_5|b3_5
                                                              · exact Or.inl (fast9 130330786805025 0 1 3 5 2 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_5 (r5_2 G r2_5) r2_10 (r10_11 G) (r11_9 G r9_11) (r9_8 G) (r8_0 G r0_8))
                                                              · exact Or.inr (fast10 169686162898960 1 7 6 8 9 4 5 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) b6_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_3 G b3_5) b3_11 (b11_10 G) (b10_1 G b1_10))
                                                        · exact Or.inr (fast10 62080625025280 2 3 11 7 6 8 9 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_7 G b7_11) (b7_6 G) b6_8 (b8_9 G) b9_10 (b10_5 G b5_10) (b5_4 G) (b4_2 G b2_4))
                                                    · exact Or.inr (fast10 76384534147600 1 2 3 11 10 4 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_11 (b11_10 G) (b10_4 G b4_10) b4_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_1 G b1_7))
                                              · exact Or.inr (fast10 76309634547745 0 1 7 11 10 9 8 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_6 G b6_8) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                                        · exact Or.inr (fast10 167607682834465 0 1 7 6 4 5 9 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 b9_10 (b10_11 G) (b11_3 G b3_11) (b3_0 G b0_3))
                                      · rcases e44 G with r5_8|b5_8
                                        · rcases e53 G with r7_9|b7_9
                                          · exact Or.inl (fast9 509109875745 0 1 3 2 5 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_5 r5_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_0 G r0_6))
                                          · rcases e33 G with r3_9|b3_9
                                            · exact Or.inl (fast9 298657527585 0 1 3 9 8 5 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_9 (r9_8 G) (r8_5 G r5_8) (r5_2 G r2_5) r2_7 (r7_6 G) (r6_0 G r0_6))
                                            · rcases e49 G with r6_9|b6_9
                                              · rcases e3 G with r0_5|b0_5
                                                · exact Or.inl (fast9 516848366625 0 1 3 2 7 6 9 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_7 (r7_6 G) r6_9 (r9_8 G) (r8_5 G r5_8) (r5_0 G r0_5))
                                                · rcases e16 G with r1_8|b1_8
                                                  · exact Or.inl (fast9 289466287905 0 1 8 9 6 7 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_2 G r2_7) r2_5 (r5_4 G) (r4_0 G r0_4))
                                                  · exact Or.inr (fast10 105842903437345 0 1 8 9 3 11 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_3 G b3_9) b3_11 (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                                              · rcases e13 G with r1_5|b1_5
                                                · rcases e41 G with r4_11|b4_11
                                                  · exact Or.inl (fast9 111089337971745 0 1 3 2 10 11 4 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) r5_8 (r8_0 G r0_8))
                                                  · rcases e48 G with r6_8|b6_8
                                                    · exact Or.inl (fast9 31516603425 0 1 3 2 7 6 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_7 (r7_6 G) r6_8 (r8_5 G r5_8) (r5_4 G) (r4_0 G r0_4))
                                                    · rcases e3 G with r0_5|b0_5
                                                      · rcases e7 G with r0_9|b0_9
                                                        · exact Or.inl (fast9 653681251425 0 6 7 2 3 1 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_7 G) (r7_2 G r2_7) (r2_3 G) (r3_1 G r1_3) r1_5 r5_8 (r8_9 G) (r9_0 G r0_9))
                                                        · exact Or.inr (fast10 130451924058145 0 1 7 6 8 10 11 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_8 b8_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_9 (b9_0 G b0_9))
                                                      · exact Or.inr (fast10 113903415918625 0 1 7 6 4 11 10 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_0 G b0_5))
                                                · rcases e28 G with r3_4|b3_4
                                                  · exact Or.inl (fast9 28073801505 0 1 3 4 5 8 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_4 (r4_5 G) r5_8 (r8_2 G r2_8) r2_7 (r7_6 G) (r6_0 G r0_6))
                                                  · exact Or.inr (fast10 95140658233360 1 5 4 3 11 10 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) (b4_3 G b3_4) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_1 G b1_7))
                                        · rcases e7 G with r0_9|b0_9
                                          · rcases e42 G with r5_6|b5_6
                                            · rcases e54 G with r7_10|b7_10
                                              · exact Or.inl (fast9 167127752389665 0 1 3 2 5 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_5 r5_6 (r6_7 G) r7_10 (r10_11 G) (r11_0 G r0_11))
                                              · rcases e12 G with r1_4|b1_4
                                                · exact Or.inl (fast9 654533920545 0 1 4 5 6 7 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_6 (r6_7 G) (r7_2 G r2_7) r2_8 (r8_9 G) (r9_0 G r0_9))
                                                · rcases e30 G with r3_6|b3_6
                                                  · rcases e25 G with r2_9|b2_9
                                                    · rcases e41 G with r4_11|b4_11
                                                      · exact Or.inl (fast9 158331125117985 0 1 3 2 7 6 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_7 (r7_6 G) (r6_5 G r5_6) (r5_4 G) r4_11 (r11_0 G r0_11))
                                                      · rcases e52 G with r7_8|b7_8
                                                        · exact Or.inl (fast9 654819996705 0 1 3 2 5 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_5 r5_6 (r6_7 G) r7_8 (r8_9 G) (r9_0 G r0_9))
                                                        · rcases e22 G with r2_6|b2_6
                                                          · rcases e38 G with r4_8|b4_8
                                                            · exact Or.inl (fast9 652925678625 0 1 3 2 6 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_6 (r6_5 G r5_6) (r5_4 G) r4_8 (r8_9 G) (r9_0 G r0_9))
                                                            · rcases e53 G with r7_9|b7_9
                                                              · exact Or.inl (fast9 590395487265 0 1 3 2 5 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_5 r5_6 (r6_7 G) r7_9 (r9_8 G) (r8_0 G r0_8))
                                                              · rcases e20 G with r2_4|b2_4
                                                                · exact Or.inl (fast9 652907788065 0 1 3 6 5 4 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_6 (r6_5 G r5_6) (r5_4 G) (r4_2 G r2_4) r2_8 (r8_9 G) (r9_0 G r0_9))
                                                                · rcases e14 G with r1_6|b1_6
                                                                  · exact Or.inl (fast9 652905441105 0 4 5 6 1 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) r5_6 (r6_1 G r1_6) r1_3 (r3_2 G) r2_8 (r8_9 G) (r9_0 G r0_9))
                                                                  · exact Or.inr (fast10 95140404413200 1 4 2 3 11 10 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_2 G b2_4) (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_1 G b1_6))
                                                          · exact Or.inr (fast10 105916732176400 1 4 5 8 9 11 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_5 G) b5_8 (b8_9 G) b9_11 (b11_3 G b3_11) (b3_2 G) b2_6 (b6_7 G) (b7_1 G b1_7))
                                                    · exact Or.inr (fast10 150996557919760 1 4 5 8 9 2 3 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_5 G) b5_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_11 (b11_10 G) (b10_7 G b7_10) (b7_1 G b1_7))
                                                  · exact Or.inr (fast10 130105987989520 1 4 5 8 9 10 11 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_5 G) b5_8 (b8_9 G) b9_10 (b10_11 G) (b11_3 G b3_11) b3_6 (b6_7 G) (b7_1 G b1_7))
                                            · rcases e1 G with r0_3|b0_3
                                              · exact b910_382 G r0_2 b4_6 b8_10 b5_9 b7_11 r1_3 r0_4 r2_8 b1_7 r0_11 r2_5 r0_6 b9_10 b3_11 r2_7 r2_10 r0_8 b4_9 b9_11 b5_8 r0_9 b5_6 r0_3
                                              · exact Or.inr (fast10 158910374060065 0 1 7 6 4 5 8 9 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_8 (b8_9 G) b9_11 (b11_3 G b3_11) (b3_0 G b0_3))
                                          · exact Or.inr (fast10 167843905994785 0 1 7 6 4 5 8 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_8 b8_10 (b10_11 G) (b11_9 G b9_11) (b9_0 G b0_9))
                                  · rcases e29 G with r3_5|b3_5
                                    · rcases e50 G with r6_10|b6_10
                                      · exact Or.inl (fast9 167127499683105 0 1 3 5 2 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_5 (r5_2 G r2_5) r2_7 (r7_6 G) r6_10 (r10_11 G) (r11_0 G r0_11))
                                      · exact Or.inr (fast10 76528642097185 0 1 7 11 10 6 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_11 (b11_10 G) (b10_6 G b6_10) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) (b8_0 G b0_8))
                                    · exact Or.inr (fast10 150676921741345 0 1 7 6 4 5 3 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))
                                · exact Or.inr (fast10 64361250300160 2 3 11 7 6 4 5 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_2 G b2_10))
                              · exact Or.inr (fast10 57611239563520 2 3 11 10 8 9 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) (b7_2 G b2_7))
                        · exact Or.inr (fast10 76374090514465 0 1 7 11 10 8 9 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_0 G b0_6))
                      · exact b910_383 G r0_2 b4_6 b8_10 b5_9 b7_11 r1_3 r0_4 r2_8 b1_7 r0_11 b2_5
                    · exact Or.inr (fast10 186333740204065 0 1 7 6 4 5 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                · rcases e34 G with r3_10|b3_10
                  · rcases e15 G with r1_7|b1_7
                    · rcases e33 G with r3_9|b3_9
                      · rcases e51 G with r6_11|b6_11
                        · exact b910_384 G r0_2 b4_6 b8_10 b5_9 b7_11 r1_3 r0_4 b2_8 r3_10 r1_7 r3_9 r6_11
                        · rcases e13 G with r1_5|b1_5
                          · exact b910_385 G r0_2 b4_6 b8_10 b5_9 b7_11 r1_3 r0_4 b2_8 r3_10 r1_7 r3_9 b6_11 r1_5
                          · exact b910_386 G r0_2 b4_6 b8_10 b5_9 b7_11 r1_3 r0_4 b2_8 r3_10 r1_7 r3_9 b6_11 b1_5
                      · exact Or.inr (fast10 150884185350400 2 3 9 5 4 6 7 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_9 (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_2 G b2_8))
                    · rcases e1 G with r0_3|b0_3
                      · rcases e9 G with r0_11|b0_11
                        · rcases e33 G with r3_9|b3_9
                          · rcases e4 G with r0_6|b0_6
                            · rcases e44 G with r5_8|b5_8
                              · rcases e40 G with r4_10|b4_10
                                · exact Or.inl (fast9 167422126927905 0 1 3 9 8 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) r4_10 (r10_11 G) (r11_0 G r0_11))
                                · rcases e30 G with r3_6|b3_6
                                  · rcases e43 G with r5_7|b5_7
                                    · exact Or.inl (fast9 167560402202625 0 6 7 5 8 9 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_7 G) (r7_5 G r5_7) r5_8 (r8_9 G) (r9_3 G r3_9) r3_10 (r10_11 G) (r11_0 G r0_11))
                                    · rcases e35 G with r3_11|b3_11
                                      · rcases e37 G with r4_7|b4_7
                                        · exact Or.inl (fast9 298657984545 0 1 3 9 8 5 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) r4_7 (r7_6 G) (r6_0 G r0_6))
                                        · rcases e53 G with r7_9|b7_9
                                          · exact Or.inl (fast9 443799908385 0 1 3 6 7 9 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_6 (r6_7 G) r7_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) (r4_0 G r0_4))
                                          · rcases e52 G with r7_8|b7_8
                                            · exact Or.inl (fast9 167144393437185 0 4 5 8 7 6 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) r5_8 (r8_7 G r7_8) (r7_6 G) (r6_3 G r3_6) r3_10 (r10_11 G) (r11_0 G r0_11))
                                            · rcases e27 G with r2_11|b2_11
                                              · exact Or.inl (fast9 57616995275265 0 2 11 10 3 9 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_11 (r11_10 G) (r10_3 G r3_10) r3_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) (r4_0 G r0_4))
                                              · rcases e18 G with r1_10|b1_10
                                                · exact Or.inl (fast9 74109669691425 0 1 10 11 3 9 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_3 G r3_11) r3_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) (r4_0 G r0_4))
                                                · exact Or.inr (fast10 169767765018640 1 7 6 4 5 9 8 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) (b8_2 G b2_8) b2_11 (b11_10 G) (b10_1 G b1_10))
                                      · exact Or.inr (fast10 57838018044160 2 3 11 10 4 6 7 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_10 G) (b10_4 G b4_10) b4_6 (b6_7 G) (b7_5 G b5_7) b5_9 (b9_8 G) (b8_2 G b2_8))
                                  · exact Or.inr (fast10 95220557881600 2 3 6 7 11 10 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_6 (b6_7 G) b7_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_9 (b9_8 G) (b8_2 G b2_8))
                              · rcases e10 G with r1_2|b1_2
                                · exact b910_387 G r0_2 b4_6 b8_10 b5_9 b7_11 r1_3 r0_4 b2_8 r3_10 b1_7 r0_3 r0_11 r3_9 r0_6 b5_8 r1_2
                                · exact b910_388 G r0_2 b4_6 b8_10 b5_9 b7_11 r1_3 r0_4 b2_8 r3_10 b1_7 r0_3 r0_11 r3_9 r0_6 b5_8 b1_2
                            · exact Or.inr (fast10 76374090514465 0 1 7 11 10 8 9 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_0 G b0_6))
                          · exact Or.inr (fast10 150884185350400 2 3 9 5 4 6 7 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_9 (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_2 G b2_8))
                        · exact Or.inr (fast10 186333740204065 0 1 7 6 4 5 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                      · exact Or.inr (fast10 516275153185 0 1 7 6 4 5 9 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) (b3_0 G b0_3))
                  · exact Or.inr (fast10 74330155720960 2 3 10 11 7 6 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) (b8_2 G b2_8))
              · rcases e14 G with r1_6|b1_6
                · rcases e13 G with r1_5|b1_5
                  · rcases e32 G with r3_8|b3_8
                    · rcases e23 G with r2_7|b2_7
                      · exact b910_389 G r0_2 b4_6 b8_10 b5_9 b7_11 r1_3 b0_4 r1_6 r1_5 r3_8 r2_7
                      · rcases e35 G with r3_11|b3_11
                        · rcases e18 G with r1_10|b1_10
                          · rcases e30 G with r3_6|b3_6
                            · exact b910_390 G r0_2 b4_6 b8_10 b5_9 b7_11 r1_3 b0_4 r1_6 r1_5 r3_8 b2_7 r3_11 r1_10 r3_6
                            · exact Or.inr (fast10 167570889253120 2 3 6 4 5 9 8 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_6 (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_7 G b7_11) (b7_2 G b2_7))
                          · exact b910_391 G r0_2 b4_6 b8_10 b5_9 b7_11 r1_3 b0_4 r1_6 r1_5 r3_8 b2_7 r3_11 b1_10
                        · exact Or.inr (fast10 57611239563520 2 3 11 10 8 9 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) (b7_2 G b2_7))
                    · rcases e26 G with r2_10|b2_10
                      · rcases e25 G with r2_9|b2_9
                        · rcases e19 G with r1_11|b1_11
                          · rcases e23 G with r2_7|b2_7
                            · exact b910_392 G r0_2 b4_6 b8_10 b5_9 b7_11 r1_3 b0_4 r1_6 r1_5 b3_8 r2_10 r2_9 r1_11 r2_7
                            · exact b910_393 G r0_2 b4_6 b8_10 b5_9 b7_11 r1_3 b0_4 r1_6 r1_5 b3_8 r2_10 r2_9 r1_11 b2_7
                          · exact b910_394 G r0_2 b4_6 b8_10 b5_9 b7_11 r1_3 b0_4 r1_6 r1_5 b3_8 r2_10 r2_9 b1_11
                        · exact Or.inr (fast10 93060794425600 2 3 8 10 11 7 6 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_8 b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_2 G b2_9))
                      · exact Or.inr (fast10 169614824055040 2 3 8 9 5 4 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_2 G b2_10))
                  · exact Or.inr (fast10 130041027100705 0 1 5 9 8 10 11 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_0 G b0_4))
                · exact Or.inr (fast10 95138954739745 0 1 6 7 11 10 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))
            · exact b910_395 G r0_2 b4_6 b8_10 b5_9 b7_11 b1_3
  · rcases e36 G with r4_6|b4_6
    · rcases e56 G with r8_10|b8_10
      · rcases e45 G with r5_9|b5_9
        · rcases e55 G with r7_11|b7_11
          · rcases e12 G with r1_4|b1_4
            · exact b910_396 G b0_2 r4_6 r8_10 r5_9 r7_11 r1_4
            · rcases e31 G with r3_7|b3_7
              · rcases e26 G with r2_10|b2_10
                · exact Or.inl (fast9 10411879768320 2 3 7 6 4 5 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_9 (r9_8 G) r8_10 (r10_2 G r2_10))
                · rcases e20 G with r2_4|b2_4
                  · exact Or.inl (fast9 76373922750720 2 3 7 11 10 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 r7_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_2 G r2_4))
                  · rcases e35 G with r3_11|b3_11
                    · exact Or.inl (fast9 167568741765120 3 7 6 4 5 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_9 (r9_8 G) r8_10 (r10_11 G) (r11_3 G r3_11))
                    · rcases e44 G with r5_8|b5_8
                      · exact b910_397 G b0_2 r4_6 r8_10 r5_9 r7_11 b1_4 r3_7 b2_10 b2_4 b3_11 r5_8
                      · exact b910_398 G b0_2 r4_6 r8_10 r5_9 r7_11 b1_4 r3_7 b2_10 b2_4 b3_11 b5_8
              · rcases e44 G with r5_8|b5_8
                · rcases e17 G with r1_9|b1_9
                  · exact b910_399 G b0_2 r4_6 r8_10 r5_9 r7_11 b1_4 b3_7 r5_8 r1_9
                  · rcases e42 G with r5_6|b5_6
                    · rcases e34 G with r3_10|b3_10
                      · exact b910_400 G b0_2 r4_6 r8_10 r5_9 r7_11 b1_4 b3_7 r5_8 b1_9 r5_6 r3_10
                      · rcases e57 G with r8_11|b8_11
                        · rcases e26 G with r2_10|b2_10
                          · exact b910_401 G b0_2 r4_6 r8_10 r5_9 r7_11 b1_4 b3_7 r5_8 b1_9 r5_6 b3_10 r8_11 r2_10
                          · exact b910_402 G b0_2 r4_6 r8_10 r5_9 r7_11 b1_4 b3_7 r5_8 b1_9 r5_6 b3_10 r8_11 b2_10
                        · exact b910_403 G b0_2 r4_6 r8_10 r5_9 r7_11 b1_4 b3_7 r5_8 b1_9 r5_6 b3_10 b8_11
                    · exact b910_404 G b0_2 r4_6 r8_10 r5_9 r7_11 b1_4 b3_7 r5_8 b1_9 b5_6
                · rcases e49 G with r6_9|b6_9
                  · rcases e34 G with r3_10|b3_10
                    · exact b910_405 G b0_2 r4_6 r8_10 r5_9 r7_11 b1_4 b3_7 b5_8 r6_9 r3_10
                    · exact b910_406 G b0_2 r4_6 r8_10 r5_9 r7_11 b1_4 b3_7 b5_8 r6_9 b3_10
                  · exact Or.inr (fast10 436061051425 0 1 4 5 8 9 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
          · rcases e15 G with r1_7|b1_7
            · rcases e8 G with r0_10|b0_10
              · exact Or.inl (fast9 10411879759905 0 1 7 6 4 5 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_9 (r9_8 G) r8_10 (r10_0 G r0_10))
              · rcases e19 G with r1_11|b1_11
                · exact Or.inl (fast9 167568741761040 1 7 6 4 5 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_9 (r9_8 G) r8_10 (r10_11 G) (r11_1 G r1_11))
                · rcases e32 G with r3_8|b3_8
                  · rcases e10 G with r1_2|b1_2
                    · exact Or.inl (fast9 363334152720 1 2 3 8 9 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_6 (r6_7 G) (r7_1 G r1_7))
                    · rcases e28 G with r3_4|b3_4
                      · rcases e9 G with r0_11|b0_11
                        · exact Or.inl (fast9 167156704960545 0 1 7 6 4 3 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_3 G r3_4) r3_8 r8_10 (r10_11 G) (r11_0 G r0_11))
                        · rcases e3 G with r0_5|b0_5
                          · exact Or.inl (fast9 580702789665 0 1 7 6 4 3 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_3 G r3_4) r3_8 (r8_9 G) (r9_5 G r5_9) (r5_0 G r0_5))
                          · rcases e30 G with r3_6|b3_6
                            · exact b910_407 G b0_2 r4_6 r8_10 r5_9 b7_11 r1_7 b0_10 b1_11 r3_8 b1_2 r3_4 b0_11 b0_5 r3_6
                            · exact b910_408 G b0_2 r4_6 r8_10 r5_9 b7_11 r1_7 b0_10 b1_11 r3_8 b1_2 r3_4 b0_11 b0_5 b3_6
                      · exact b910_409 G b0_2 r4_6 r8_10 r5_9 b7_11 r1_7 b0_10 b1_11 r3_8 b1_2 b3_4
                  · rcases e17 G with r1_9|b1_9
                    · rcases e42 G with r5_6|b5_6
                      · exact b910_410 G b0_2 r4_6 r8_10 r5_9 b7_11 r1_7 b0_10 b1_11 b3_8 r1_9 r5_6
                      · exact b910_411 G b0_2 r4_6 r8_10 r5_9 b7_11 r1_7 b0_10 b1_11 b3_8 r1_9 b5_6
                    · exact b910_412 G b0_2 r4_6 r8_10 r5_9 b7_11 r1_7 b0_10 b1_11 b3_8 b1_9
            · rcases e34 G with r3_10|b3_10
              · rcases e23 G with r2_7|b2_7
                · exact Or.inl (fast9 3661869031680 2 3 10 8 9 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_8 G r8_10) (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_6 (r6_7 G) (r7_2 G r2_7))
                · rcases e38 G with r4_8|b4_8
                  · rcases e10 G with r1_2|b1_2
                    · exact b910_413 G b0_2 r4_6 r8_10 r5_9 b7_11 b1_7 r3_10 b2_7 r4_8 r1_2
                    · rcases e22 G with r2_6|b2_6
                      · exact b910_414 G b0_2 r4_6 r8_10 r5_9 b7_11 b1_7 r3_10 b2_7 r4_8 b1_2 r2_6
                      · rcases e32 G with r3_8|b3_8
                        · rcases e9 G with r0_11|b0_11
                          · exact b910_415 G b0_2 r4_6 r8_10 r5_9 b7_11 b1_7 r3_10 b2_7 r4_8 b1_2 b2_6 r3_8 r0_11
                          · rcases e29 G with r3_5|b3_5
                            · rcases e19 G with r1_11|b1_11
                              · exact b910_416 G b0_2 r4_6 r8_10 r5_9 b7_11 b1_7 r3_10 b2_7 r4_8 b1_2 b2_6 r3_8 b0_11 r3_5 r1_11
                              · rcases e54 G with r7_10|b7_10
                                · exact b910_417 G b0_2 r4_6 r8_10 r5_9 b7_11 b1_7 r3_10 b2_7 r4_8 b1_2 b2_6 r3_8 b0_11 r3_5 b1_11 r7_10
                                · rcases e30 G with r3_6|b3_6
                                  · exact b910_418 G b0_2 r4_6 r8_10 r5_9 b7_11 b1_7 r3_10 b2_7 r4_8 b1_2 b2_6 r3_8 b0_11 r3_5 b1_11 b7_10 r3_6
                                  · exact b910_419 G b0_2 r4_6 r8_10 r5_9 b7_11 b1_7 r3_10 b2_7 r4_8 b1_2 b2_6 r3_8 b0_11 r3_5 b1_11 b7_10 b3_6
                            · exact b910_420 G b0_2 r4_6 r8_10 r5_9 b7_11 b1_7 r3_10 b2_7 r4_8 b1_2 b2_6 r3_8 b0_11 b3_5
                        · rcases e7 G with r0_9|b0_9
                          · rcases e59 G with r9_11|b9_11
                            · exact b910_421 G b0_2 r4_6 r8_10 r5_9 b7_11 b1_7 r3_10 b2_7 r4_8 b1_2 b2_6 b3_8 r0_9 r9_11
                            · exact b910_422 G b0_2 r4_6 r8_10 r5_9 b7_11 b1_7 r3_10 b2_7 r4_8 b1_2 b2_6 b3_8 r0_9 b9_11
                          · exact b910_423 G b0_2 r4_6 r8_10 r5_9 b7_11 b1_7 r3_10 b2_7 r4_8 b1_2 b2_6 b3_8 b0_9
                  · rcases e47 G with r5_11|b5_11
                    · rcases e33 G with r3_9|b3_9
                      · exact b910_424 G b0_2 r4_6 r8_10 r5_9 b7_11 b1_7 r3_10 b2_7 b4_8 r5_11 r3_9
                      · exact b910_425 G b0_2 r4_6 r8_10 r5_9 b7_11 b1_7 r3_10 b2_7 b4_8 r5_11 b3_9
                    · exact b910_426 G b0_2 r4_6 r8_10 r5_9 b7_11 b1_7 r3_10 b2_7 b4_8 b5_11
              · rcases e41 G with r4_11|b4_11
                · rcases e48 G with r6_8|b6_8
                  · rcases e49 G with r6_9|b6_9
                    · rcases e5 G with r0_7|b0_7
                      · exact b910_427 G b0_2 r4_6 r8_10 r5_9 b7_11 b1_7 b3_10 r4_11 r6_8 r6_9 r0_7
                      · rcases e29 G with r3_5|b3_5
                        · exact b910_428 G b0_2 r4_6 r8_10 r5_9 b7_11 b1_7 b3_10 r4_11 r6_8 r6_9 b0_7 r3_5
                        · rcases e17 G with r1_9|b1_9
                          · exact b910_429 G b0_2 r4_6 r8_10 r5_9 b7_11 b1_7 b3_10 r4_11 r6_8 r6_9 b0_7 b3_5 r1_9
                          · exact b910_430 G b0_2 r4_6 r8_10 r5_9 b7_11 b1_7 b3_10 r4_11 r6_8 r6_9 b0_7 b3_5 b1_9
                    · rcases e16 G with r1_8|b1_8
                      · rcases e3 G with r0_5|b0_5
                        · exact b910_431 G b0_2 r4_6 r8_10 r5_9 b7_11 b1_7 b3_10 r4_11 r6_8 b6_9 r1_8 r0_5
                        · rcases e20 G with r2_4|b2_4
                          · rcases e1 G with r0_3|b0_3
                            · rcases e39 G with r4_9|b4_9
                              · rcases e5 G with r0_7|b0_7
                                · exact Or.inl (fast9 444937282305 0 3 2 4 5 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_4 (r4_5 G) r5_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_0 G r0_7))
                                · rcases e31 G with r3_7|b3_7
                                  · exact Or.inl (fast9 290033405985 0 1 8 9 5 4 6 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_6 (r6_7 G) (r7_3 G r3_7) (r3_0 G r0_3))
                                  · rcases e57 G with r8_11|b8_11
                                    · rcases e18 G with r1_10|b1_10
                                      · exact Or.inl (fast9 3659318925345 0 1 10 8 9 5 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_2 G r2_4) (r2_3 G) (r3_0 G r0_3))
                                      · rcases e21 G with r2_5|b2_5
                                        · exact Or.inl (fast9 92371869407265 0 1 8 10 11 4 5 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) (r5_2 G r2_5) (r2_3 G) (r3_0 G r0_3))
                                        · rcases e59 G with r9_11|b9_11
                                          · exact Or.inl (fast9 92784178993185 0 1 8 10 11 9 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_10 (r10_11 G) (r11_9 G r9_11) (r9_4 G r4_9) (r4_2 G r2_4) (r2_3 G) (r3_0 G r0_3))
                                          · exact Or.inr (fast10 113594177980705 0 1 7 6 9 11 10 3 2 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_9 b9_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_5 (b5_0 G b0_5))
                                    · exact Or.inr (fast10 132311634975265 0 1 7 6 9 8 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_9 (b9_8 G) b8_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
                              · exact Or.inr (fast10 92910471688705 0 2 3 10 11 7 6 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) b6_9 (b9_4 G b4_9) (b4_5 G) (b5_0 G b0_5))
                            · exact b910_432 G b0_2 r4_6 r8_10 r5_9 b7_11 b1_7 b3_10 r4_11 r6_8 b6_9 r1_8 b0_5 r2_4 b0_3
                          · rcases e7 G with r0_9|b0_9
                            · rcases e51 G with r6_11|b6_11
                              · exact Or.inl (fast9 92990446436385 0 1 8 10 11 6 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_10 (r10_11 G) (r11_6 G r6_11) (r6_4 G r4_6) (r4_5 G) r5_9 (r9_0 G r0_9))
                              · exact Or.inr (fast10 94558883510305 0 1 7 6 11 10 3 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_4 (b4_5 G) (b5_0 G b0_5))
                            · exact Or.inr (fast10 130431867638785 0 5 4 2 3 10 11 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) b6_9 (b9_0 G b0_9))
                      · exact Or.inr (fast10 132230852680225 0 1 8 9 6 7 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) b7_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
                  · exact b910_433 G b0_2 r4_6 r8_10 r5_9 b7_11 b1_7 b3_10 r4_11 b6_8
                · rcases e42 G with r5_6|b5_6
                  · rcases e14 G with r1_6|b1_6
                    · rcases e39 G with r4_9|b4_9
                      · rcases e9 G with r0_11|b0_11
                        · exact Or.inl (fast9 167568204890145 0 1 6 4 5 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) r5_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                        · rcases e21 G with r2_5|b2_5
                          · exact b910_434 G b0_2 r4_6 r8_10 r5_9 b7_11 b1_7 b3_10 b4_11 r5_6 r1_6 r4_9 b0_11 r2_5
                          · exact b910_435 G b0_2 r4_6 r8_10 r5_9 b7_11 b1_7 b3_10 b4_11 r5_6 r1_6 r4_9 b0_11 b2_5
                      · exact b910_436 G b0_2 r4_6 r8_10 r5_9 b7_11 b1_7 b3_10 b4_11 r5_6 r1_6 b4_9
                    · rcases e52 G with r7_8|b7_8
                      · exact b910_437 G b0_2 r4_6 r8_10 r5_9 b7_11 b1_7 b3_10 b4_11 r5_6 b1_6 r7_8
                      · exact b910_438 G b0_2 r4_6 r8_10 r5_9 b7_11 b1_7 b3_10 b4_11 r5_6 b1_6 b7_8
                  · exact Or.inr (fast10 131942273423905 0 1 7 6 5 4 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
        · rcases e55 G with r7_11|b7_11
          · rcases e13 G with r1_5|b1_5
            · rcases e6 G with r0_8|b0_8
              · exact Or.inl (fast9 131981747945505 0 1 5 4 6 7 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
              · rcases e17 G with r1_9|b1_9
                · exact Or.inl (fast9 113903944269840 1 5 4 6 7 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_1 G r1_9))
                · rcases e34 G with r3_10|b3_10
                  · rcases e10 G with r1_2|b1_2
                    · exact Or.inl (fast9 92360714760720 1 2 3 10 11 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_1 G r1_5))
                    · rcases e30 G with r3_6|b3_6
                      · rcases e7 G with r0_9|b0_9
                        · exact Or.inl (fast9 8349503741985 0 1 5 4 6 3 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_3 G r3_6) r3_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                        · rcases e5 G with r0_7|b0_7
                          · exact Or.inl (fast9 148436572987425 0 1 5 4 6 3 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_3 G r3_6) r3_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
                          · rcases e28 G with r3_4|b3_4
                            · exact b910_439 G b0_2 r4_6 r8_10 b5_9 r7_11 r1_5 b0_8 b1_9 r3_10 b1_2 r3_6 b0_9 b0_7 r3_4
                            · exact b910_440 G b0_2 r4_6 r8_10 b5_9 r7_11 r1_5 b0_8 b1_9 r3_10 b1_2 r3_6 b0_9 b0_7 b3_4
                      · exact b910_441 G b0_2 r4_6 r8_10 b5_9 r7_11 r1_5 b0_8 b1_9 r3_10 b1_2 b3_6
                  · rcases e19 G with r1_11|b1_11
                    · rcases e37 G with r4_7|b4_7
                      · exact b910_442 G b0_2 r4_6 r8_10 b5_9 r7_11 r1_5 b0_8 b1_9 b3_10 r1_11 r4_7
                      · exact b910_443 G b0_2 r4_6 r8_10 b5_9 r7_11 r1_5 b0_8 b1_9 b3_10 r1_11 b4_7
                    · exact b910_444 G b0_2 r4_6 r8_10 b5_9 r7_11 r1_5 b0_8 b1_9 b3_10 b1_11
            · rcases e32 G with r3_8|b3_8
              · rcases e21 G with r2_5|b2_5
                · exact Or.inl (fast9 92373599658240 2 3 8 10 11 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 r8_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5))
                · rcases e50 G with r6_10|b6_10
                  · rcases e10 G with r1_2|b1_2
                    · exact b910_445 G b0_2 r4_6 r8_10 b5_9 r7_11 b1_5 r3_8 b2_5 r6_10 r1_2
                    · rcases e20 G with r2_4|b2_4
                      · exact b910_446 G b0_2 r4_6 r8_10 b5_9 r7_11 b1_5 r3_8 b2_5 r6_10 b1_2 r2_4
                      · rcases e34 G with r3_10|b3_10
                        · rcases e7 G with r0_9|b0_9
                          · exact b910_447 G b0_2 r4_6 r8_10 b5_9 r7_11 b1_5 r3_8 b2_5 r6_10 b1_2 b2_4 r3_10 r0_9
                          · rcases e31 G with r3_7|b3_7
                            · rcases e17 G with r1_9|b1_9
                              · exact b910_448 G b0_2 r4_6 r8_10 b5_9 r7_11 b1_5 r3_8 b2_5 r6_10 b1_2 b2_4 r3_10 b0_9 r3_7 r1_9
                              · rcases e44 G with r5_8|b5_8
                                · exact b910_449 G b0_2 r4_6 r8_10 b5_9 r7_11 b1_5 r3_8 b2_5 r6_10 b1_2 b2_4 r3_10 b0_9 r3_7 b1_9 r5_8
                                · rcases e28 G with r3_4|b3_4
                                  · exact b910_450 G b0_2 r4_6 r8_10 b5_9 r7_11 b1_5 r3_8 b2_5 r6_10 b1_2 b2_4 r3_10 b0_9 r3_7 b1_9 b5_8 r3_4
                                  · exact b910_451 G b0_2 r4_6 r8_10 b5_9 r7_11 b1_5 r3_8 b2_5 r6_10 b1_2 b2_4 r3_10 b0_9 r3_7 b1_9 b5_8 b3_4
                            · exact b910_452 G b0_2 r4_6 r8_10 b5_9 r7_11 b1_5 r3_8 b2_5 r6_10 b1_2 b2_4 r3_10 b0_9 b3_7
                        · rcases e9 G with r0_11|b0_11
                          · rcases e59 G with r9_11|b9_11
                            · exact b910_453 G b0_2 r4_6 r8_10 b5_9 r7_11 b1_5 r3_8 b2_5 r6_10 b1_2 b2_4 b3_10 r0_11 r9_11
                            · exact b910_454 G b0_2 r4_6 r8_10 b5_9 r7_11 b1_5 r3_8 b2_5 r6_10 b1_2 b2_4 b3_10 r0_11 b9_11
                          · exact b910_455 G b0_2 r4_6 r8_10 b5_9 r7_11 b1_5 r3_8 b2_5 r6_10 b1_2 b2_4 b3_10 b0_11
                  · rcases e53 G with r7_9|b7_9
                    · rcases e35 G with r3_11|b3_11
                      · exact b910_456 G b0_2 r4_6 r8_10 b5_9 r7_11 b1_5 r3_8 b2_5 b6_10 r7_9 r3_11
                      · exact b910_457 G b0_2 r4_6 r8_10 b5_9 r7_11 b1_5 r3_8 b2_5 b6_10 r7_9 b3_11
                    · exact b910_458 G b0_2 r4_6 r8_10 b5_9 r7_11 b1_5 r3_8 b2_5 b6_10 b7_9
              · rcases e49 G with r6_9|b6_9
                · rcases e40 G with r4_10|b4_10
                  · rcases e41 G with r4_11|b4_11
                    · rcases e3 G with r0_5|b0_5
                      · exact b910_459 G b0_2 r4_6 r8_10 b5_9 r7_11 b1_5 b3_8 r6_9 r4_10 r4_11 r0_5
                      · rcases e31 G with r3_7|b3_7
                        · exact b910_460 G b0_2 r4_6 r8_10 b5_9 r7_11 b1_5 b3_8 r6_9 r4_10 r4_11 b0_5 r3_7
                        · rcases e19 G with r1_11|b1_11
                          · exact b910_461 G b0_2 r4_6 r8_10 b5_9 r7_11 b1_5 b3_8 r6_9 r4_10 r4_11 b0_5 b3_7 r1_11
                          · exact b910_462 G b0_2 r4_6 r8_10 b5_9 r7_11 b1_5 b3_8 r6_9 r4_10 r4_11 b0_5 b3_7 b1_11
                    · rcases e18 G with r1_10|b1_10
                      · rcases e5 G with r0_7|b0_7
                        · exact b910_463 G b0_2 r4_6 r8_10 b5_9 r7_11 b1_5 b3_8 r6_9 r4_10 b4_11 r1_10 r0_7
                        · rcases e22 G with r2_6|b2_6
                          · rcases e1 G with r0_3|b0_3
                            · rcases e51 G with r6_11|b6_11
                              · rcases e3 G with r0_5|b0_5
                                · exact Or.inl (fast9 113251116917505 0 3 2 6 7 11 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_6 (r6_7 G) r7_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) (r5_0 G r0_5))
                                · rcases e29 G with r3_5|b3_5
                                  · exact Or.inl (fast9 3659421683745 0 1 10 8 9 6 4 5 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_9 G) (r9_6 G r6_9) (r6_4 G r4_6) (r4_5 G) (r5_3 G r3_5) (r3_0 G r0_3))
                                  · rcases e58 G with r9_10|b9_10
                                    · rcases e16 G with r1_8|b1_8
                                      · exact Or.inl (fast9 5785438820385 0 1 8 9 10 4 6 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) r9_10 (r10_4 G r4_10) r4_6 (r6_2 G r2_6) (r2_3 G) (r3_0 G r0_3))
                                      · rcases e23 G with r2_7|b2_7
                                        · exact Or.inl (fast9 3661291886625 0 1 10 8 9 6 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_2 G r2_7) (r2_3 G) (r3_0 G r0_3))
                                        · rcases e59 G with r9_11|b9_11
                                          · exact Or.inl (fast9 109212545882145 0 1 10 8 9 11 6 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_9 G) r9_11 (r11_6 G r6_11) (r6_2 G r2_6) (r2_3 G) (r3_0 G r0_3))
                                          · exact Or.inr (fast10 88405999651105 0 1 5 4 11 9 8 3 2 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_9 G b9_11) (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_7 (b7_0 G b0_7))
                                    · exact Or.inr (fast10 95073399511585 0 1 5 4 11 10 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                              · exact Or.inr (fast10 141101107720705 0 2 3 8 9 5 4 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_11 (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
                            · exact b910_464 G b0_2 r4_6 r8_10 b5_9 r7_11 b1_5 b3_8 r6_9 r4_10 b4_11 r1_10 b0_7 r2_6 b0_3
                          · rcases e9 G with r0_11|b0_11
                            · rcases e39 G with r4_9|b4_9
                              · exact Or.inl (fast9 161991251853345 0 1 10 8 9 4 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_9 G) (r9_4 G r4_9) r4_6 (r6_7 G) r7_11 (r11_0 G r0_11))
                              · exact Or.inr (fast10 372205975585 0 1 5 4 9 8 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_6 (b6_7 G) (b7_0 G b0_7))
                            · exact Or.inr (fast10 176429262787585 0 7 6 2 3 8 9 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_11 (b11_0 G b0_11))
                      · exact Or.inr (fast10 74182681795105 0 1 10 11 4 5 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                  · exact b910_465 G b0_2 r4_6 r8_10 b5_9 r7_11 b1_5 b3_8 r6_9 b4_10
                · rcases e37 G with r4_7|b4_7
                  · rcases e12 G with r1_4|b1_4
                    · rcases e51 G with r6_11|b6_11
                      · rcases e7 G with r0_9|b0_9
                        · exact Or.inl (fast9 113903942172705 0 1 4 6 7 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) r7_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                        · rcases e23 G with r2_7|b2_7
                          · exact b910_466 G b0_2 r4_6 r8_10 b5_9 r7_11 b1_5 b3_8 b6_9 r4_7 r1_4 r6_11 b0_9 r2_7
                          · exact b910_467 G b0_2 r4_6 r8_10 b5_9 r7_11 b1_5 b3_8 b6_9 r4_7 r1_4 r6_11 b0_9 b2_7
                      · exact b910_468 G b0_2 r4_6 r8_10 b5_9 r7_11 b1_5 b3_8 b6_9 r4_7 r1_4 b6_11
                    · rcases e46 G with r5_10|b5_10
                      · exact b910_469 G b0_2 r4_6 r8_10 b5_9 r7_11 b1_5 b3_8 b6_9 r4_7 b1_4 r5_10
                      · exact b910_470 G b0_2 r4_6 r8_10 b5_9 r7_11 b1_5 b3_8 b6_9 r4_7 b1_4 b5_10
                  · exact Or.inr (fast10 516842363425 0 1 5 4 7 6 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_7 (b7_6 G) b6_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
          · rcases e12 G with r1_4|b1_4
            · rcases e48 G with r6_8|b6_8
              · rcases e34 G with r3_10|b3_10
                · rcases e9 G with r0_11|b0_11
                  · exact b910_471 G b0_2 r4_6 r8_10 b5_9 b7_11 r1_4 r6_8 r3_10 r0_11
                  · rcases e21 G with r2_5|b2_5
                    · exact b910_472 G b0_2 r4_6 r8_10 b5_9 b7_11 r1_4 r6_8 r3_10 b0_11 r2_5
                    · rcases e16 G with r1_8|b1_8
                      · rcases e23 G with r2_7|b2_7
                        · exact b910_473 G b0_2 r4_6 r8_10 b5_9 b7_11 r1_4 r6_8 r3_10 b0_11 b2_5 r1_8 r2_7
                        · rcases e40 G with r4_10|b4_10
                          · rcases e1 G with r0_3|b0_3
                            · exact b910_474 G b0_2 r4_6 r8_10 b5_9 b7_11 r1_4 r6_8 r3_10 b0_11 b2_5 r1_8 b2_7 r4_10 r0_3
                            · rcases e49 G with r6_9|b6_9
                              · exact b910_475 G b0_2 r4_6 r8_10 b5_9 b7_11 r1_4 r6_8 r3_10 b0_11 b2_5 r1_8 b2_7 r4_10 b0_3 r6_9
                              · exact b910_476 G b0_2 r4_6 r8_10 b5_9 b7_11 r1_4 r6_8 r3_10 b0_11 b2_5 r1_8 b2_7 r4_10 b0_3 b6_9
                          · exact b910_477 G b0_2 r4_6 r8_10 b5_9 b7_11 r1_4 r6_8 r3_10 b0_11 b2_5 r1_8 b2_7 b4_10
                      · exact b910_478 G b0_2 r4_6 r8_10 b5_9 b7_11 r1_4 r6_8 r3_10 b0_11 b2_5 b1_8
                · rcases e17 G with r1_9|b1_9
                  · rcases e47 G with r5_11|b5_11
                    · exact b910_479 G b0_2 r4_6 r8_10 b5_9 b7_11 r1_4 r6_8 b3_10 r1_9 r5_11
                    · rcases e52 G with r7_8|b7_8
                      · rcases e14 G with r1_6|b1_6
                        · rcases e27 G with r2_11|b2_11
                          · exact b910_480 G b0_2 r4_6 r8_10 b5_9 b7_11 r1_4 r6_8 b3_10 r1_9 b5_11 r7_8 r1_6 r2_11
                          · rcases e35 G with r3_11|b3_11
                            · exact b910_481 G b0_2 r4_6 r8_10 b5_9 b7_11 r1_4 r6_8 b3_10 r1_9 b5_11 r7_8 r1_6 b2_11 r3_11
                            · rcases e37 G with r4_7|b4_7
                              · exact b910_482 G b0_2 r4_6 r8_10 b5_9 b7_11 r1_4 r6_8 b3_10 r1_9 b5_11 r7_8 r1_6 b2_11 b3_11 r4_7
                              · exact b910_483 G b0_2 r4_6 r8_10 b5_9 b7_11 r1_4 r6_8 b3_10 r1_9 b5_11 r7_8 r1_6 b2_11 b3_11 b4_7
                        · exact b910_484 G b0_2 r4_6 r8_10 b5_9 b7_11 r1_4 r6_8 b3_10 r1_9 b5_11 r7_8 b1_6
                      · exact b910_485 G b0_2 r4_6 r8_10 b5_9 b7_11 r1_4 r6_8 b3_10 r1_9 b5_11 b7_8
                  · exact b910_486 G b0_2 r4_6 r8_10 b5_9 b7_11 r1_4 r6_8 b3_10 b1_9
              · rcases e29 G with r3_5|b3_5
                · rcases e18 G with r1_10|b1_10
                  · rcases e34 G with r3_10|b3_10
                    · rcases e53 G with r7_9|b7_9
                      · rcases e9 G with r0_11|b0_11
                        · exact Or.inl (fast9 167569558536225 0 1 4 6 7 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) r7_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                        · rcases e28 G with r3_4|b3_4
                          · rcases e10 G with r1_2|b1_2
                            · exact Or.inl (fast9 10412695499280 1 2 3 4 6 7 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_4 r4_6 (r6_7 G) r7_9 (r9_8 G) r8_10 (r10_1 G r1_10))
                            · rcases e20 G with r2_4|b2_4
                              · rcases e5 G with r0_7|b0_7
                                · exact Or.inl (fast9 7179306488865 0 1 4 2 3 10 8 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) (r2_3 G) r3_10 (r10_8 G r8_10) (r8_9 G) (r9_7 G r7_9) (r7_0 G r0_7))
                                · rcases e35 G with r3_11|b3_11
                                  · exact Or.inl (fast9 57610410205440 2 3 11 10 8 9 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_4 G r4_6) (r4_2 G r2_4))
                                  · rcases e46 G with r5_10|b5_10
                                    · exact Or.inl (fast9 4833855217920 2 3 5 10 8 9 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 r5_10 (r10_8 G r8_10) (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_4 G r4_6) (r4_2 G r2_4))
                                    · exact Or.inr (fast10 76384540045825 0 2 3 11 10 5 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_11 (b11_10 G) (b10_5 G b5_10) b5_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_0 G b0_7))
                              · exact Or.inr (fast10 176366797718305 0 1 2 4 5 9 8 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_4 (b4_5 G) b5_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) b7_11 (b11_0 G b0_11))
                          · exact Or.inr (fast10 176366797730305 0 2 3 4 5 9 8 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_4 (b4_5 G) b5_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) b7_11 (b11_0 G b0_11))
                      · rcases e26 G with r2_10|b2_10
                        · rcases e7 G with r0_9|b0_9
                          · exact Or.inl (fast9 8349420836385 0 1 4 5 3 2 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                          · rcases e5 G with r0_7|b0_7
                            · exact Or.inl (fast9 3301091791905 0 1 10 2 3 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_2 G r2_10) (r2_3 G) r3_5 (r5_4 G) r4_6 (r6_7 G) (r7_0 G r0_7))
                            · rcases e35 G with r3_11|b3_11
                              · rcases e52 G with r7_8|b7_8
                                · exact b910_487 G b0_2 r4_6 r8_10 b5_9 b7_11 r1_4 b6_8 r3_5 r1_10 r3_10 b7_9 r2_10 b0_9 b0_7 r3_11 r7_8
                                · exact b910_488 G b0_2 r4_6 r8_10 b5_9 b7_11 r1_4 b6_8 r3_5 r1_10 r3_10 b7_9 r2_10 b0_9 b0_7 r3_11 b7_8
                              · exact b910_489 G b0_2 r4_6 r8_10 b5_9 b7_11 r1_4 b6_8 r3_5 r1_10 r3_10 b7_9 r2_10 b0_9 b0_7 b3_11
                        · exact b910_490 G b0_2 r4_6 r8_10 b5_9 b7_11 r1_4 b6_8 r3_5 r1_10 r3_10 b7_9 b2_10
                    · rcases e3 G with r0_5|b0_5
                      · rcases e17 G with r1_9|b1_9
                        · rcases e27 G with r2_11|b2_11
                          · exact Or.inl (fast9 111274022176545 0 1 9 8 10 11 2 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) r3_5 (r5_0 G r0_5))
                          · rcases e40 G with r4_10|b4_10
                            · rcases e20 G with r2_4|b2_4
                              · exact Or.inl (fast9 5720906303265 0 1 9 8 10 4 2 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_4 G r4_10) (r4_2 G r2_4) (r2_3 G) r3_5 (r5_0 G r0_5))
                              · exact Or.inr (fast10 74248552587520 2 3 10 11 7 6 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) b6_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_2 G b2_4))
                            · exact Or.inr (fast10 179665332609280 2 3 10 4 5 9 8 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_10 (b10_4 G b4_10) (b4_5 G) b5_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) b7_11 (b11_2 G b2_11))
                        · exact Or.inr (fast10 132166428170785 0 1 9 8 6 7 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) b7_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
                      · exact Or.inr (fast10 93013550313985 0 2 3 10 11 7 6 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) b6_8 (b8_9 G) (b9_5 G b5_9) (b5_0 G b0_5))
                  · exact b910_491 G b0_2 r4_6 r8_10 b5_9 b7_11 r1_4 b6_8 r3_5 b1_10
                · rcases e19 G with r1_11|b1_11
                  · rcases e8 G with r0_10|b0_10
                    · rcases e34 G with r3_10|b3_10
                      · exact b910_492 G b0_2 r4_6 r8_10 b5_9 b7_11 r1_4 b6_8 b3_5 r1_11 r0_10 r3_10
                      · rcases e3 G with r0_5|b0_5
                        · rcases e17 G with r1_9|b1_9
                          · rcases e20 G with r2_4|b2_4
                            · rcases e52 G with r7_8|b7_8
                              · exact Or.inl (fast9 57197817495585 0 1 11 10 8 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_8 G r8_10) (r8_7 G r7_8) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                              · rcases e14 G with r1_6|b1_6
                                · rcases e33 G with r3_9|b3_9
                                  · exact Or.inl (fast9 10411051345185 0 1 6 4 2 3 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_2 G r2_4) (r2_3 G) r3_9 (r9_8 G) r8_10 (r10_0 G r0_10))
                                  · rcases e15 G with r1_7|b1_7
                                    · exact Or.inl (fast9 10412412305505 0 5 4 6 7 1 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) r4_6 (r6_7 G) (r7_1 G r1_7) r1_9 (r9_8 G) r8_10 (r10_0 G r0_10))
                                    · rcases e9 G with r0_11|b0_11
                                      · exact Or.inl (fast9 167568218456145 0 5 4 6 1 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) r4_6 (r6_1 G r1_6) r1_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                                      · exact Or.inr (fast10 186252136579105 0 1 7 6 8 9 5 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_8 (b8_9 G) (b9_5 G b5_9) (b5_3 G b3_5) b3_10 (b10_11 G) (b11_0 G b0_11))
                                · rcases e47 G with r5_11|b5_11
                                  · rcases e53 G with r7_9|b7_9
                                    · exact Or.inl (fast9 150840416796705 0 1 9 7 6 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_7 G r7_9) (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_11 (r11_10 G) (r10_0 G r0_10))
                                    · exact Or.inr (fast10 132303833569825 0 1 6 8 9 7 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_8 (b8_9 G) (b9_7 G b7_9) b7_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
                                  · exact Or.inr (fast10 132302229248545 0 1 6 8 9 5 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_8 (b8_9 G) (b9_5 G b5_9) b5_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
                            · exact Or.inr (fast10 74248552587520 2 3 10 11 7 6 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) b6_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_2 G b2_4))
                          · exact Or.inr (fast10 132166428170785 0 1 9 8 6 7 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) b7_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
                        · exact Or.inr (fast10 93013550313985 0 2 3 10 11 7 6 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) b6_8 (b8_9 G) (b9_5 G b5_9) (b5_0 G b0_5))
                    · exact Or.inr (fast10 169696426996225 0 2 3 5 9 8 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 b5_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
                  · exact Or.inr (fast10 53284530330145 0 1 11 7 6 8 9 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_7 G b7_11) (b7_6 G) b6_8 (b8_9 G) (b9_5 G b5_9) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
            · rcases e31 G with r3_7|b3_7
              · rcases e26 G with r2_10|b2_10
                · rcases e48 G with r6_8|b6_8
                  · rcases e57 G with r8_11|b8_11
                    · exact b910_493 G b0_2 r4_6 r8_10 b5_9 b7_11 b1_4 r3_7 r2_10 r6_8 r8_11
                    · exact b910_494 G b0_2 r4_6 r8_10 b5_9 b7_11 b1_4 r3_7 r2_10 r6_8 b8_11
                  · exact b910_495 G b0_2 r4_6 r8_10 b5_9 b7_11 b1_4 r3_7 r2_10 b6_8
                · rcases e49 G with r6_9|b6_9
                  · rcases e52 G with r7_8|b7_8
                    · rcases e1 G with r0_3|b0_3
                      · exact b910_496 G b0_2 r4_6 r8_10 b5_9 b7_11 b1_4 r3_7 b2_10 r6_9 r7_8 r0_3
                      · exact b910_497 G b0_2 r4_6 r8_10 b5_9 b7_11 b1_4 r3_7 b2_10 r6_9 r7_8 b0_3
                    · exact Or.inr (fast10 151004343634465 0 1 4 5 9 8 7 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_8 G) (b8_7 G b7_8) b7_11 (b11_10 G) (b10_2 G b2_10) (b2_0 G b0_2))
                  · exact Or.inr (fast10 150978674493985 0 1 4 5 9 6 7 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_6 G b6_9) (b6_7 G) b7_11 (b11_10 G) (b10_2 G b2_10) (b2_0 G b0_2))
              · rcases e48 G with r6_8|b6_8
                · rcases e58 G with r9_10|b9_10
                  · rcases e57 G with r8_11|b8_11
                    · rcases e46 G with r5_10|b5_10
                      · exact b910_498 G b0_2 r4_6 r8_10 b5_9 b7_11 b1_4 b3_7 r6_8 r9_10 r8_11 r5_10
                      · exact b910_499 G b0_2 r4_6 r8_10 b5_9 b7_11 b1_4 b3_7 r6_8 r9_10 r8_11 b5_10
                    · exact Or.inr (fast10 123516821412385 0 1 4 5 9 8 11 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_8 G) b8_11 (b11_7 G b7_11) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
                  · exact Or.inr (fast10 130088121375265 0 1 4 5 9 10 11 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 b9_10 (b10_11 G) (b11_7 G b7_11) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
                · exact Or.inr (fast10 371636541985 0 1 4 5 9 8 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
      · rcases e17 G with r1_9|b1_9
        · rcases e29 G with r3_5|b3_5
          · rcases e5 G with r0_7|b0_7
            · rcases e25 G with r2_9|b2_9
              · exact Or.inl (fast9 208715338785 0 1 9 2 3 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) (r2_3 G) r3_5 (r5_4 G) r4_6 (r6_7 G) (r7_0 G r0_7))
              · rcases e32 G with r3_8|b3_8
                · exact Or.inl (fast9 225895206945 0 1 9 8 3 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_3 G r3_8) r3_5 (r5_4 G) r4_6 (r6_7 G) (r7_0 G r0_7))
                · rcases e47 G with r5_11|b5_11
                  · rcases e58 G with r9_10|b9_10
                    · exact Or.inl (fast9 92567692050465 0 1 9 10 11 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 r9_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) r4_6 (r6_7 G) (r7_0 G r0_7))
                    · rcases e19 G with r1_11|b1_11
                      · rcases e24 G with r2_8|b2_8
                        · rcases e51 G with r6_11|b6_11
                          · exact Or.inl (fast9 158480139244560 1 9 8 2 3 5 4 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) r3_5 (r5_4 G) r4_6 r6_11 (r11_1 G r1_11))
                          · rcases e15 G with r1_7|b1_7
                            · exact Or.inl (fast9 653427762960 1 7 6 4 5 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_8 (r8_9 G) (r9_1 G r1_9))
                            · exact Or.inr (fast10 95074268518945 0 1 7 6 11 10 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                        · rcases e51 G with r6_11|b6_11
                          · exact b910_500 G b0_2 r4_6 b8_10 r1_9 r3_5 r0_7 b2_9 b3_8 r5_11 b9_10 r1_11 b2_8 r6_11
                          · exact b910_501 G b0_2 r4_6 b8_10 r1_9 r3_5 r0_7 b2_9 b3_8 r5_11 b9_10 r1_11 b2_8 b6_11
                      · exact b910_502 G b0_2 r4_6 b8_10 r1_9 r3_5 r0_7 b2_9 b3_8 r5_11 b9_10 b1_11
                  · rcases e37 G with r4_7|b4_7
                    · rcases e14 G with r1_6|b1_6
                      · rcases e24 G with r2_8|b2_8
                        · exact Or.inl (fast9 225762108705 0 1 9 8 2 3 5 4 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) r3_5 (r5_4 G) r4_7 (r7_0 G r0_7))
                        · rcases e18 G with r1_10|b1_10
                          · exact b910_503 G b0_2 r4_6 b8_10 r1_9 r3_5 r0_7 b2_9 b3_8 b5_11 r4_7 r1_6 b2_8 r1_10
                          · exact b910_504 G b0_2 r4_6 b8_10 r1_9 r3_5 r0_7 b2_9 b3_8 b5_11 r4_7 r1_6 b2_8 b1_10
                      · exact b910_505 G b0_2 r4_6 b8_10 r1_9 r3_5 r0_7 b2_9 b3_8 b5_11 r4_7 b1_6
                    · exact b910_506 G b0_2 r4_6 b8_10 r1_9 r3_5 r0_7 b2_9 b3_8 b5_11 b4_7
            · rcases e33 G with r3_9|b3_9
              · rcases e55 G with r7_11|b7_11
                · rcases e9 G with r0_11|b0_11
                  · exact Or.inl (fast9 158538103406625 0 1 9 3 5 4 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) r3_5 (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_0 G r0_11))
                  · rcases e18 G with r1_10|b1_10
                    · exact Or.inl (fast9 150772516204560 1 9 3 5 4 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_9 (r9_3 G r3_9) r3_5 (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_10 G) (r10_1 G r1_10))
                    · rcases e45 G with r5_9|b5_9
                      · rcases e8 G with r0_10|b0_10
                        · exact Or.inl (fast9 150841235669025 0 1 9 5 4 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_5 G r5_9) (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_10 G) (r10_0 G r0_10))
                        · rcases e26 G with r2_10|b2_10
                          · exact Or.inl (fast9 150841235677440 2 3 9 5 4 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_5 G r5_9) (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_10 G) (r10_2 G r2_10))
                          · rcases e30 G with r3_6|b3_6
                            · exact b910_507 G b0_2 r4_6 b8_10 r1_9 r3_5 b0_7 r3_9 r7_11 b0_11 b1_10 r5_9 b0_10 b2_10 r3_6
                            · exact b910_508 G b0_2 r4_6 b8_10 r1_9 r3_5 b0_7 r3_9 r7_11 b0_11 b1_10 r5_9 b0_10 b2_10 b3_6
                      · exact b910_509 G b0_2 r4_6 b8_10 r1_9 r3_5 b0_7 r3_9 r7_11 b0_11 b1_10 b5_9
                · rcases e12 G with r1_4|b1_4
                  · rcases e52 G with r7_8|b7_8
                    · exact b910_510 G b0_2 r4_6 b8_10 r1_9 r3_5 b0_7 r3_9 b7_11 r1_4 r7_8
                    · rcases e45 G with r5_9|b5_9
                      · rcases e23 G with r2_7|b2_7
                        · exact b910_511 G b0_2 r4_6 b8_10 r1_9 r3_5 b0_7 r3_9 b7_11 r1_4 b7_8 r5_9 r2_7
                        · rcases e54 G with r7_10|b7_10
                          · exact b910_512 G b0_2 r4_6 b8_10 r1_9 r3_5 b0_7 r3_9 b7_11 r1_4 b7_8 r5_9 b2_7 r7_10
                          · rcases e14 G with r1_6|b1_6
                            · rcases e27 G with r2_11|b2_11
                              · exact b910_513 G b0_2 r4_6 b8_10 r1_9 r3_5 b0_7 r3_9 b7_11 r1_4 b7_8 r5_9 b2_7 b7_10 r1_6 r2_11
                              · rcases e3 G with r0_5|b0_5
                                · rcases e26 G with r2_10|b2_10
                                  · exact b910_514 G b0_2 r4_6 b8_10 r1_9 r3_5 b0_7 r3_9 b7_11 r1_4 b7_8 r5_9 b2_7 b7_10 r1_6 b2_11 r0_5 r2_10
                                  · exact b910_515 G b0_2 r4_6 b8_10 r1_9 r3_5 b0_7 r3_9 b7_11 r1_4 b7_8 r5_9 b2_7 b7_10 r1_6 b2_11 r0_5 b2_10
                                · rcases e39 G with r4_9|b4_9
                                  · rcases e41 G with r4_11|b4_11
                                    · exact b910_516 G b0_2 r4_6 b8_10 r1_9 r3_5 b0_7 r3_9 b7_11 r1_4 b7_8 r5_9 b2_7 b7_10 r1_6 b2_11 b0_5 r4_9 r4_11
                                    · exact b910_517 G b0_2 r4_6 b8_10 r1_9 r3_5 b0_7 r3_9 b7_11 r1_4 b7_8 r5_9 b2_7 b7_10 r1_6 b2_11 b0_5 r4_9 b4_11
                                  · rcases e31 G with r3_7|b3_7
                                    · rcases e51 G with r6_11|b6_11
                                      · rcases e10 G with r1_2|b1_2
                                        · rcases e18 G with r1_10|b1_10
                                          · exact Or.inl (fast9 150908094001680 1 2 3 9 5 4 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_9 (r9_5 G r5_9) (r5_4 G) r4_6 r6_11 (r11_10 G) (r10_1 G r1_10))
                                          · exact Or.inr (fast10 74248721335585 0 1 10 11 2 7 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_2 G b2_11) b2_7 b7_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_0 G b0_5))
                                        · exact Or.inr (fast10 95138905391905 0 1 2 7 11 10 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_7 b7_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_0 G b0_5))
                                      · exact Or.inr (fast10 95138704065025 0 2 7 6 11 10 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 b2_7 (b7_6 G) b6_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_0 G b0_5))
                                    · exact Or.inr (fast10 95138905403905 0 2 3 7 11 10 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_7 b7_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_0 G b0_5))
                            · rcases e35 G with r3_11|b3_11
                              · exact b910_518 G b0_2 r4_6 b8_10 r1_9 r3_5 b0_7 r3_9 b7_11 r1_4 b7_8 r5_9 b2_7 b7_10 b1_6 r3_11
                              · exact b910_519 G b0_2 r4_6 b8_10 r1_9 r3_5 b0_7 r3_9 b7_11 r1_4 b7_8 r5_9 b2_7 b7_10 b1_6 b3_11
                      · rcases e35 G with r3_11|b3_11
                        · exact b910_520 G b0_2 r4_6 b8_10 r1_9 r3_5 b0_7 r3_9 b7_11 r1_4 b7_8 b5_9 r3_11
                        · exact b910_521 G b0_2 r4_6 b8_10 r1_9 r3_5 b0_7 r3_9 b7_11 r1_4 b7_8 b5_9 b3_11
                  · rcases e44 G with r5_8|b5_8
                    · rcases e25 G with r2_9|b2_9
                      · rcases e30 G with r3_6|b3_6
                        · exact b910_522 G b0_2 r4_6 b8_10 r1_9 r3_5 b0_7 r3_9 b7_11 b1_4 r5_8 r2_9 r3_6
                        · exact b910_523 G b0_2 r4_6 b8_10 r1_9 r3_5 b0_7 r3_9 b7_11 b1_4 r5_8 r2_9 b3_6
                      · exact b910_524 G b0_2 r4_6 b8_10 r1_9 r3_5 b0_7 r3_9 b7_11 b1_4 r5_8 b2_9
                    · exact b910_525 G b0_2 r4_6 b8_10 r1_9 r3_5 b0_7 r3_9 b7_11 b1_4 b5_8
              · rcases e19 G with r1_11|b1_11
                · rcases e51 G with r6_11|b6_11
                  · rcases e24 G with r2_8|b2_8
                    · exact Or.inl (fast9 158480139244560 1 9 8 2 3 5 4 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) r3_5 (r5_4 G) r4_6 r6_11 (r11_1 G r1_11))
                    · rcases e12 G with r1_4|b1_4
                      · rcases e42 G with r5_6|b5_6
                        · rcases e26 G with r2_10|b2_10
                          · exact b910_526 G b0_2 r4_6 b8_10 r1_9 r3_5 b0_7 b3_9 r1_11 r6_11 b2_8 r1_4 r5_6 r2_10
                          · rcases e52 G with r7_8|b7_8
                            · exact b910_527 G b0_2 r4_6 b8_10 r1_9 r3_5 b0_7 b3_9 r1_11 r6_11 b2_8 r1_4 r5_6 b2_10 r7_8
                            · exact b910_528 G b0_2 r4_6 b8_10 r1_9 r3_5 b0_7 b3_9 r1_11 r6_11 b2_8 r1_4 r5_6 b2_10 b7_8
                        · exact b910_529 G b0_2 r4_6 b8_10 r1_9 r3_5 b0_7 b3_9 r1_11 r6_11 b2_8 r1_4 b5_6
                      · exact b910_530 G b0_2 r4_6 b8_10 r1_9 r3_5 b0_7 b3_9 r1_11 r6_11 b2_8 b1_4
                  · exact b910_531 G b0_2 r4_6 b8_10 r1_9 r3_5 b0_7 b3_9 r1_11 b6_11
                · exact b910_532 G b0_2 r4_6 b8_10 r1_9 r3_5 b0_7 b3_9 b1_11
          · rcases e55 G with r7_11|b7_11
            · rcases e19 G with r1_11|b1_11
              · rcases e44 G with r5_8|b5_8
                · exact b910_533 G b0_2 r4_6 b8_10 r1_9 b3_5 r7_11 r1_11 r5_8
                · rcases e49 G with r6_9|b6_9
                  · rcases e3 G with r0_5|b0_5
                    · exact b910_534 G b0_2 r4_6 b8_10 r1_9 b3_5 r7_11 r1_11 b5_8 r6_9 r0_5
                    · rcases e15 G with r1_7|b1_7
                      · rcases e46 G with r5_10|b5_10
                        · exact b910_535 G b0_2 r4_6 b8_10 r1_9 b3_5 r7_11 r1_11 b5_8 r6_9 b0_5 r1_7 r5_10
                        · rcases e21 G with r2_5|b2_5
                          · exact b910_536 G b0_2 r4_6 b8_10 r1_9 b3_5 r7_11 r1_11 b5_8 r6_9 b0_5 r1_7 b5_10 r2_5
                          · rcases e39 G with r4_9|b4_9
                            · rcases e34 G with r3_10|b3_10
                              · exact b910_537 G b0_2 r4_6 b8_10 r1_9 b3_5 r7_11 r1_11 b5_8 r6_9 b0_5 r1_7 b5_10 b2_5 r4_9 r3_10
                              · rcases e52 G with r7_8|b7_8
                                · rcases e26 G with r2_10|b2_10
                                  · exact b910_538 G b0_2 r4_6 b8_10 r1_9 b3_5 r7_11 r1_11 b5_8 r6_9 b0_5 r1_7 b5_10 b2_5 r4_9 b3_10 r7_8 r2_10
                                  · exact b910_539 G b0_2 r4_6 b8_10 r1_9 b3_5 r7_11 r1_11 b5_8 r6_9 b0_5 r1_7 b5_10 b2_5 r4_9 b3_10 r7_8 b2_10
                                · rcases e14 G with r1_6|b1_6
                                  · rcases e30 G with r3_6|b3_6
                                    · exact b910_540 G b0_2 r4_6 b8_10 r1_9 b3_5 r7_11 r1_11 b5_8 r6_9 b0_5 r1_7 b5_10 b2_5 r4_9 b3_10 b7_8 r1_6 r3_6
                                    · exact b910_541 G b0_2 r4_6 b8_10 r1_9 b3_5 r7_11 r1_11 b5_8 r6_9 b0_5 r1_7 b5_10 b2_5 r4_9 b3_10 b7_8 r1_6 b3_6
                                  · rcases e47 G with r5_11|b5_11
                                    · rcases e28 G with r3_4|b3_4
                                      · rcases e58 G with r9_10|b9_10
                                        · rcases e25 G with r2_9|b2_9
                                          · exact Or.inl (fast9 167607391245840 1 7 6 4 3 2 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_7 (r7_6 G) (r6_4 G r4_6) (r4_3 G r3_4) (r3_2 G) r2_9 r9_10 (r10_11 G) (r11_1 G r1_11))
                                          · exact Or.inr (fast10 10330530940705 0 1 6 7 8 9 2 3 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_10 (b10_5 G b5_10) (b5_0 G b0_5))
                                        · exact Or.inr (fast10 8131507685665 0 1 6 7 8 9 10 3 2 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_8 (b8_9 G) b9_10 (b10_3 G b3_10) (b3_2 G) b2_5 (b5_0 G b0_5))
                                      · exact Or.inr (fast10 6619676580385 0 1 6 7 8 10 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_8 b8_10 (b10_5 G b5_10) (b5_4 G) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
                                    · exact Or.inr (fast10 131964000573985 0 1 6 7 8 5 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_8 (b8_5 G b5_8) b5_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
                            · rcases e35 G with r3_11|b3_11
                              · exact b910_542 G b0_2 r4_6 b8_10 r1_9 b3_5 r7_11 r1_11 b5_8 r6_9 b0_5 r1_7 b5_10 b2_5 b4_9 r3_11
                              · exact b910_543 G b0_2 r4_6 b8_10 r1_9 b3_5 r7_11 r1_11 b5_8 r6_9 b0_5 r1_7 b5_10 b2_5 b4_9 b3_11
                      · rcases e35 G with r3_11|b3_11
                        · exact b910_544 G b0_2 r4_6 b8_10 r1_9 b3_5 r7_11 r1_11 b5_8 r6_9 b0_5 b1_7 r3_11
                        · exact b910_545 G b0_2 r4_6 b8_10 r1_9 b3_5 r7_11 r1_11 b5_8 r6_9 b0_5 b1_7 b3_11
                  · rcases e5 G with r0_7|b0_7
                    · rcases e18 G with r1_10|b1_10
                      · rcases e41 G with r4_11|b4_11
                        · exact b910_546 G b0_2 r4_6 b8_10 r1_9 b3_5 r7_11 r1_11 b5_8 b6_9 r0_7 r1_10 r4_11
                        · exact b910_547 G b0_2 r4_6 b8_10 r1_9 b3_5 r7_11 r1_11 b5_8 b6_9 r0_7 r1_10 b4_11
                      · exact b910_548 G b0_2 r4_6 b8_10 r1_9 b3_5 r7_11 r1_11 b5_8 b6_9 r0_7 b1_10
                    · exact b910_549 G b0_2 r4_6 b8_10 r1_9 b3_5 r7_11 r1_11 b5_8 b6_9 b0_7
              · rcases e39 G with r4_9|b4_9
                · rcases e43 G with r5_7|b5_7
                  · rcases e49 G with r6_9|b6_9
                    · rcases e8 G with r0_10|b0_10
                      · exact Or.inl (fast9 150841204211745 0 1 9 6 4 5 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) (r6_4 G r4_6) (r4_5 G) r5_7 r7_11 (r11_10 G) (r10_0 G r0_10))
                      · rcases e1 G with r0_3|b0_3
                        · exact b910_550 G b0_2 r4_6 b8_10 r1_9 b3_5 r7_11 b1_11 r4_9 r5_7 r6_9 b0_10 r0_3
                        · rcases e25 G with r2_9|b2_9
                          · rcases e34 G with r3_10|b3_10
                            · exact Or.inl (fast9 74287237505280 2 3 10 11 7 5 4 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_11 G) (r11_7 G r7_11) (r7_5 G r5_7) (r5_4 G) r4_6 r6_9 (r9_2 G r2_9))
                            · rcases e48 G with r6_8|b6_8
                              · exact b910_551 G b0_2 r4_6 b8_10 r1_9 b3_5 r7_11 b1_11 r4_9 r5_7 r6_9 b0_10 b0_3 r2_9 b3_10 r6_8
                              · exact b910_552 G b0_2 r4_6 b8_10 r1_9 b3_5 r7_11 b1_11 r4_9 r5_7 r6_9 b0_10 b0_3 r2_9 b3_10 b6_8
                          · exact b910_553 G b0_2 r4_6 b8_10 r1_9 b3_5 r7_11 b1_11 r4_9 r5_7 r6_9 b0_10 b0_3 b2_9
                    · exact b910_554 G b0_2 r4_6 b8_10 r1_9 b3_5 r7_11 b1_11 r4_9 r5_7 b6_9
                  · exact b910_555 G b0_2 r4_6 b8_10 r1_9 b3_5 r7_11 b1_11 r4_9 b5_7
                · exact Or.inr (fast10 57608405228065 0 1 11 10 8 9 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
            · rcases e5 G with r0_7|b0_7
              · rcases e38 G with r4_8|b4_8
                · rcases e45 G with r5_9|b5_9
                  · rcases e14 G with r1_6|b1_6
                    · rcases e19 G with r1_11|b1_11
                      · exact b910_556 G b0_2 r4_6 b8_10 r1_9 b3_5 b7_11 r0_7 r4_8 r5_9 r1_6 r1_11
                      · exact b910_557 G b0_2 r4_6 b8_10 r1_9 b3_5 b7_11 r0_7 r4_8 r5_9 r1_6 b1_11
                    · exact b910_558 G b0_2 r4_6 b8_10 r1_9 b3_5 b7_11 r0_7 r4_8 r5_9 b1_6
                  · exact b910_559 G b0_2 r4_6 b8_10 r1_9 b3_5 b7_11 r0_7 r4_8 b5_9
                · rcases e59 G with r9_11|b9_11
                  · exact b910_560 G b0_2 r4_6 b8_10 r1_9 b3_5 b7_11 r0_7 b4_8 r9_11
                  · rcases e4 G with r0_6|b0_6
                    · rcases e15 G with r1_7|b1_7
                      · rcases e18 G with r1_10|b1_10
                        · rcases e22 G with r2_6|b2_6
                          · rcases e44 G with r5_8|b5_8
                            · exact b910_561 G b0_2 r4_6 b8_10 r1_9 b3_5 b7_11 r0_7 b4_8 b9_11 r0_6 r1_7 r1_10 r2_6 r5_8
                            · exact b910_562 G b0_2 r4_6 b8_10 r1_9 b3_5 b7_11 r0_7 b4_8 b9_11 r0_6 r1_7 r1_10 r2_6 b5_8
                          · exact b910_563 G b0_2 r4_6 b8_10 r1_9 b3_5 b7_11 r0_7 b4_8 b9_11 r0_6 r1_7 r1_10 b2_6
                        · exact Or.inr (fast10 74036655135265 0 1 10 11 9 8 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
                      · exact Or.inr (fast10 70738925558305 0 1 7 11 9 8 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_11 (b11_9 G b9_11) (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
                    · exact Or.inr (fast10 141246882722305 0 2 3 5 4 8 9 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 (b5_4 G) b4_8 (b8_9 G) b9_11 (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
              · rcases e39 G with r4_9|b4_9
                · rcases e24 G with r2_8|b2_8
                  · rcases e14 G with r1_6|b1_6
                    · rcases e45 G with r5_9|b5_9
                      · rcases e38 G with r4_8|b4_8
                        · exact b910_564 G b0_2 r4_6 b8_10 r1_9 b3_5 b7_11 b0_7 r4_9 r2_8 r1_6 r5_9 r4_8
                        · exact b910_565 G b0_2 r4_6 b8_10 r1_9 b3_5 b7_11 b0_7 r4_9 r2_8 r1_6 r5_9 b4_8
                      · exact b910_566 G b0_2 r4_6 b8_10 r1_9 b3_5 b7_11 b0_7 r4_9 r2_8 r1_6 b5_9
                    · exact b910_567 G b0_2 r4_6 b8_10 r1_9 b3_5 b7_11 b0_7 r4_9 r2_8 b1_6
                  · rcases e12 G with r1_4|b1_4
                    · rcases e51 G with r6_11|b6_11
                      · rcases e58 G with r9_10|b9_10
                        · rcases e13 G with r1_5|b1_5
                          · rcases e40 G with r4_10|b4_10
                            · exact b910_568 G b0_2 r4_6 b8_10 r1_9 b3_5 b7_11 b0_7 r4_9 b2_8 r1_4 r6_11 r9_10 r1_5 r4_10
                            · exact b910_569 G b0_2 r4_6 b8_10 r1_9 b3_5 b7_11 b0_7 r4_9 b2_8 r1_4 r6_11 r9_10 r1_5 b4_10
                          · rcases e4 G with r0_6|b0_6
                            · rcases e28 G with r3_4|b3_4
                              · rcases e25 G with r2_9|b2_9
                                · exact Or.inl (fast9 148846537819425 0 1 4 3 2 9 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) (r3_2 G) r2_9 r9_10 (r10_11 G) (r11_6 G r6_11) (r6_0 G r0_6))
                                · exact Or.inr (fast10 167570836571425 0 1 5 3 2 9 8 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_3 G b3_5) (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_11 G) (b11_7 G b7_11) (b7_0 G b0_7))
                              · exact Or.inr (fast10 167158519977505 0 1 5 4 3 2 8 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_8 b8_10 (b10_11 G) (b11_7 G b7_11) (b7_0 G b0_7))
                            · exact Or.inr (fast10 148462426408225 0 1 5 3 2 8 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_3 G b3_5) (b3_2 G) b2_8 b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                        · exact b910_570 G b0_2 r4_6 b8_10 r1_9 b3_5 b7_11 b0_7 r4_9 b2_8 r1_4 r6_11 b9_10
                      · rcases e13 G with r1_5|b1_5
                        · rcases e45 G with r5_9|b5_9
                          · rcases e2 G with r0_4|b0_4
                            · rcases e58 G with r9_10|b9_10
                              · exact b910_571 G b0_2 r4_6 b8_10 r1_9 b3_5 b7_11 b0_7 r4_9 b2_8 r1_4 b6_11 r1_5 r5_9 r0_4 r9_10
                              · exact b910_572 G b0_2 r4_6 b8_10 r1_9 b3_5 b7_11 b0_7 r4_9 b2_8 r1_4 b6_11 r1_5 r5_9 r0_4 b9_10
                            · exact Or.inr (fast10 148462678197505 0 4 5 3 2 8 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_8 b8_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
                          · exact Or.inr (fast10 148806276493825 0 2 3 5 9 8 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
                        · exact Or.inr (fast10 148462678066465 0 1 5 3 2 8 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_3 G b3_5) (b3_2 G) b2_8 b8_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
                    · exact Or.inr (fast10 167158520960545 0 1 4 5 3 2 8 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_8 b8_10 (b10_11 G) (b11_7 G b7_11) (b7_0 G b0_7))
                · exact Or.inr (fast10 167570837942785 0 2 3 5 4 9 8 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 (b5_4 G) b4_9 (b9_8 G) b8_10 (b10_11 G) (b11_7 G b7_11) (b7_0 G b0_7))
        · rcases e35 G with r3_11|b3_11
          · rcases e29 G with r3_5|b3_5
            · rcases e55 G with r7_11|b7_11
              · rcases e31 G with r3_7|b3_7
                · rcases e58 G with r9_10|b9_10
                  · rcases e44 G with r5_8|b5_8
                    · exact Or.inl (fast9 167633166274560 3 7 6 4 5 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_8 (r8_9 G) r9_10 (r10_11 G) (r11_3 G r3_11))
                    · rcases e48 G with r6_8|b6_8
                      · exact Or.inl (fast9 148870346772480 3 5 4 6 8 9 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_5 (r5_4 G) r4_6 r6_8 (r8_9 G) r9_10 (r10_11 G) (r11_7 G r7_11) (r7_3 G r3_7))
                      · rcases e28 G with r3_4|b3_4
                        · rcases e24 G with r2_8|b2_8
                          · exact Or.inl (fast9 113839517671680 2 3 4 6 7 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 r4_6 (r6_7 G) r7_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_2 G r2_8))
                          · rcases e6 G with r0_8|b0_8
                            · exact b910_573 G b0_2 r4_6 b8_10 b1_9 r3_11 r3_5 r7_11 r3_7 r9_10 b5_8 b6_8 r3_4 b2_8 r0_8
                            · rcases e16 G with r1_8|b1_8
                              · exact b910_574 G b0_2 r4_6 b8_10 b1_9 r3_11 r3_5 r7_11 r3_7 r9_10 b5_8 b6_8 r3_4 b2_8 b0_8 r1_8
                              · rcases e43 G with r5_7|b5_7
                                · exact b910_575 G b0_2 r4_6 b8_10 b1_9 r3_11 r3_5 r7_11 r3_7 r9_10 b5_8 b6_8 r3_4 b2_8 b0_8 b1_8 r5_7
                                · exact b910_576 G b0_2 r4_6 b8_10 b1_9 r3_11 r3_5 r7_11 r3_7 r9_10 b5_8 b6_8 r3_4 b2_8 b0_8 b1_8 b5_7
                        · exact b910_577 G b0_2 r4_6 b8_10 b1_9 r3_11 r3_5 r7_11 r3_7 r9_10 b5_8 b6_8 b3_4
                  · rcases e47 G with r5_11|b5_11
                    · rcases e10 G with r1_2|b1_2
                      · rcases e8 G with r0_10|b0_10
                        · rcases e16 G with r1_8|b1_8
                          · rcases e39 G with r4_9|b4_9
                            · exact Or.inl (fast9 150920862461985 0 1 8 9 4 5 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) (r5_3 G r3_5) r3_11 (r11_10 G) (r10_0 G r0_10))
                            · rcases e49 G with r6_9|b6_9
                              · exact Or.inl (fast9 150920947433505 0 1 8 9 6 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_6 G r6_9) (r6_4 G r4_6) (r4_5 G) r5_11 (r11_10 G) (r10_0 G r0_10))
                              · rcases e45 G with r5_9|b5_9
                                · exact Or.inl (fast9 150922740129825 0 1 8 9 5 3 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_5 G r5_9) (r5_3 G r3_5) r3_7 r7_11 (r11_10 G) (r10_0 G r0_10))
                                · rcases e53 G with r7_9|b7_9
                                  · exact Or.inl (fast9 150922205356065 0 1 8 9 7 3 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_7 G r7_9) (r7_3 G r3_7) r3_5 r5_11 (r11_10 G) (r10_0 G r0_10))
                                  · rcases e38 G with r4_8|b4_8
                                    · exact Or.inl (fast9 150647862485025 0 1 8 4 5 3 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_4 G r4_8) (r4_5 G) (r5_3 G r3_5) r3_7 r7_11 (r11_10 G) (r10_0 G r0_10))
                                    · rcases e30 G with r3_6|b3_6
                                      · exact Or.inl (fast9 150633184641825 0 1 2 3 6 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_6 (r6_4 G r4_6) (r4_5 G) r5_11 (r11_10 G) (r10_0 G r0_10))
                                      · rcases e13 G with r1_5|b1_5
                                        · exact Or.inl (fast9 150634790940705 0 1 5 4 6 7 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_7 G) (r7_3 G r3_7) r3_11 (r11_10 G) (r10_0 G r0_10))
                                        · exact Or.inr (fast10 435808410145 0 1 5 4 8 9 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
                          · rcases e20 G with r2_4|b2_4
                            · exact Or.inl (fast9 150634977583905 0 1 2 4 5 3 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_4 (r4_5 G) (r5_3 G r3_5) r3_7 r7_11 (r11_10 G) (r10_0 G r0_10))
                            · rcases e51 G with r6_11|b6_11
                              · exact Or.inl (fast9 150633216099105 0 1 2 3 5 4 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 (r5_4 G) r4_6 r6_11 (r11_10 G) (r10_0 G r0_10))
                              · rcases e37 G with r4_7|b4_7
                                · exact Or.inl (fast9 150634977706785 0 1 2 3 5 4 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 (r5_4 G) r4_7 r7_11 (r11_10 G) (r10_0 G r0_10))
                                · exact Or.inr (fast10 111340702730785 0 1 8 9 10 11 6 7 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_4 G b4_7) (b4_2 G b2_4) (b2_0 G b0_2))
                        · exact b910_578 G b0_2 r4_6 b8_10 b1_9 r3_11 r3_5 r7_11 r3_7 b9_10 r5_11 r1_2 b0_10
                      · rcases e18 G with r1_10|b1_10
                        · exact b910_579 G b0_2 r4_6 b8_10 b1_9 r3_11 r3_5 r7_11 r3_7 b9_10 r5_11 b1_2 r1_10
                        · rcases e24 G with r2_8|b2_8
                          · exact b910_580 G b0_2 r4_6 b8_10 b1_9 r3_11 r3_5 r7_11 r3_7 b9_10 r5_11 b1_2 b1_10 r2_8
                          · rcases e3 G with r0_5|b0_5
                            · rcases e16 G with r1_8|b1_8
                              · exact b910_581 G b0_2 r4_6 b8_10 b1_9 r3_11 r3_5 r7_11 r3_7 b9_10 r5_11 b1_2 b1_10 b2_8 r0_5 r1_8
                              · rcases e20 G with r2_4|b2_4
                                · exact b910_582 G b0_2 r4_6 b8_10 b1_9 r3_11 r3_5 r7_11 r3_7 b9_10 r5_11 b1_2 b1_10 b2_8 r0_5 b1_8 r2_4
                                · rcases e50 G with r6_10|b6_10
                                  · exact b910_583 G b0_2 r4_6 b8_10 b1_9 r3_11 r3_5 r7_11 r3_7 b9_10 r5_11 b1_2 b1_10 b2_8 r0_5 b1_8 b2_4 r6_10
                                  · exact b910_584 G b0_2 r4_6 b8_10 b1_9 r3_11 r3_5 r7_11 r3_7 b9_10 r5_11 b1_2 b1_10 b2_8 r0_5 b1_8 b2_4 b6_10
                            · rcases e32 G with r3_8|b3_8
                              · rcases e53 G with r7_9|b7_9
                                · exact b910_585 G b0_2 r4_6 b8_10 b1_9 r3_11 r3_5 r7_11 r3_7 b9_10 r5_11 b1_2 b1_10 b2_8 b0_5 r3_8 r7_9
                                · rcases e40 G with r4_10|b4_10
                                  · exact b910_586 G b0_2 r4_6 b8_10 b1_9 r3_11 r3_5 r7_11 r3_7 b9_10 r5_11 b1_2 b1_10 b2_8 b0_5 r3_8 b7_9 r4_10
                                  · exact b910_587 G b0_2 r4_6 b8_10 b1_9 r3_11 r3_5 r7_11 r3_7 b9_10 r5_11 b1_2 b1_10 b2_8 b0_5 r3_8 b7_9 b4_10
                              · exact b910_588 G b0_2 r4_6 b8_10 b1_9 r3_11 r3_5 r7_11 r3_7 b9_10 r5_11 b1_2 b1_10 b2_8 b0_5 b3_8
                    · rcases e22 G with r2_6|b2_6
                      · rcases e2 G with r0_4|b0_4
                        · exact b910_589 G b0_2 r4_6 b8_10 b1_9 r3_11 r3_5 r7_11 r3_7 b9_10 b5_11 r2_6 r0_4
                        · exact b910_590 G b0_2 r4_6 b8_10 b1_9 r3_11 r3_5 r7_11 r3_7 b9_10 b5_11 r2_6 b0_4
                      · exact b910_591 G b0_2 r4_6 b8_10 b1_9 r3_11 r3_5 r7_11 r3_7 b9_10 b5_11 b2_6
                · rcases e51 G with r6_11|b6_11
                  · rcases e43 G with r5_7|b5_7
                    · rcases e10 G with r1_2|b1_2
                      · exact b910_592 G b0_2 r4_6 b8_10 b1_9 r3_11 r3_5 r7_11 b3_7 r6_11 r5_7 r1_2
                      · rcases e49 G with r6_9|b6_9
                        · rcases e24 G with r2_8|b2_8
                          · exact Or.inl (fast9 53366165479680 2 3 11 7 5 4 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_7 G r7_11) (r7_5 G r5_7) (r5_4 G) r4_6 r6_9 (r9_8 G) (r8_2 G r2_8))
                          · rcases e9 G with r0_11|b0_11
                            · rcases e16 G with r1_8|b1_8
                              · exact Or.inl (fast9 158617528860705 0 1 8 9 6 4 5 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_6 G r6_9) (r6_4 G r4_6) (r4_5 G) (r5_3 G r3_5) r3_11 (r11_0 G r0_11))
                              · rcases e6 G with r0_8|b0_8
                                · exact b910_593 G b0_2 r4_6 b8_10 b1_9 r3_11 r3_5 r7_11 b3_7 r6_11 r5_7 b1_2 r6_9 b2_8 r0_11 b1_8 r0_8
                                · rcases e50 G with r6_10|b6_10
                                  · rcases e12 G with r1_4|b1_4
                                    · exact b910_594 G b0_2 r4_6 b8_10 b1_9 r3_11 r3_5 r7_11 b3_7 r6_11 r5_7 b1_2 r6_9 b2_8 r0_11 b1_8 b0_8 r6_10 r1_4
                                    · exact b910_595 G b0_2 r4_6 b8_10 b1_9 r3_11 r3_5 r7_11 b3_7 r6_11 r5_7 b1_2 r6_9 b2_8 r0_11 b1_8 b0_8 r6_10 b1_4
                                  · rcases e12 G with r1_4|b1_4
                                    · rcases e59 G with r9_11|b9_11
                                      · rcases e44 G with r5_8|b5_8
                                        · exact Or.inl (fast9 158765735411745 0 1 4 5 8 9 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) r7_11 (r11_0 G r0_11))
                                        · rcases e40 G with r4_10|b4_10
                                          · rcases e25 G with r2_9|b2_9
                                            · exact Or.inl (fast9 158810849367585 0 1 4 5 3 2 9 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_9 (r9_6 G r6_9) r6_11 (r11_0 G r0_11))
                                            · rcases e32 G with r3_8|b3_8
                                              · exact Or.inl (fast9 158836619169825 0 1 4 5 3 8 9 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) r3_8 (r8_9 G) (r9_6 G r6_9) r6_11 (r11_0 G r0_11))
                                              · rcases e57 G with r8_11|b8_11
                                                · exact Or.inl (fast9 158846517706785 0 1 4 5 7 6 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_7 (r7_6 G) r6_9 (r9_8 G) r8_11 (r11_0 G r0_11))
                                                · exact Or.inr (fast10 167376603599905 0 1 9 2 3 7 6 10 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_2 G b2_9) (b2_3 G) b3_7 (b7_6 G) b6_10 (b10_11 G) (b11_8 G b8_11) (b8_0 G b0_8))
                                          · exact Or.inr (fast10 7740983886625 0 1 2 3 7 6 10 4 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 (b7_6 G) b6_10 (b10_4 G b4_10) (b4_5 G) b5_8 (b8_0 G b0_8))
                                      · exact Or.inr (fast10 149096937571105 0 1 2 3 7 6 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 (b7_6 G) b6_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_0 G b0_8))
                                    · rcases e44 G with r5_8|b5_8
                                      · rcases e39 G with r4_9|b4_9
                                        · rcases e46 G with r5_10|b5_10
                                          · rcases e20 G with r2_4|b2_4
                                            · exact Or.inl (fast9 92910464344320 2 3 5 10 11 7 6 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 r5_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) r6_9 (r9_4 G r4_9) (r4_2 G r2_4))
                                            · rcases e57 G with r8_11|b8_11
                                              · rcases e23 G with r2_7|b2_7
                                                · exact Or.inl (fast9 141182373208320 2 3 5 4 6 9 8 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_6 r6_9 (r9_8 G) r8_11 (r11_7 G r7_11) (r7_2 G r2_7))
                                                · rcases e13 G with r1_5|b1_5
                                                  · exact Or.inl (fast9 158846231642145 0 1 5 7 6 4 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_7 (r7_6 G) (r6_4 G r4_6) r4_9 (r9_8 G) r8_11 (r11_0 G r0_11))
                                                  · exact Or.inr (fast10 9940571022625 0 1 5 4 2 3 7 6 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_7 (b7_6 G) b6_10 (b10_8 G b8_10) (b8_0 G b0_8))
                                              · exact Or.inr (fast10 167170445366305 0 1 4 2 3 7 6 10 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_2 G b2_4) (b2_3 G) b3_7 (b7_6 G) b6_10 (b10_11 G) (b11_8 G b8_11) (b8_0 G b0_8))
                                          · exact Or.inr (fast10 5542491949345 0 1 4 5 10 6 7 3 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_10 (b10_6 G b6_10) (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_8 (b8_0 G b0_8))
                                        · exact Or.inr (fast10 6895687670305 0 1 4 9 8 10 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_9 (b9_8 G) b8_10 (b10_6 G b6_10) (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
                                      · exact Or.inr (fast10 6620813957665 0 1 4 5 8 10 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 b8_10 (b10_6 G b6_10) (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
                            · exact b910_596 G b0_2 r4_6 b8_10 b1_9 r3_11 r3_5 r7_11 b3_7 r6_11 r5_7 b1_2 r6_9 b2_8 b0_11
                        · exact b910_597 G b0_2 r4_6 b8_10 b1_9 r3_11 r3_5 r7_11 b3_7 r6_11 r5_7 b1_2 b6_9
                    · rcases e40 G with r4_10|b4_10
                      · rcases e48 G with r6_8|b6_8
                        · exact b910_598 G b0_2 r4_6 b8_10 b1_9 r3_11 r3_5 r7_11 b3_7 r6_11 b5_7 r4_10 r6_8
                        · exact b910_599 G b0_2 r4_6 b8_10 b1_9 r3_11 r3_5 r7_11 b3_7 r6_11 b5_7 r4_10 b6_8
                      · exact Or.inr (fast10 5723051694625 0 1 9 8 10 4 5 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_4 G b4_10) (b4_5 G) b5_7 (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
                  · exact Or.inr (fast10 111276277668385 0 1 9 8 10 11 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
              · rcases e30 G with r3_6|b3_6
                · rcases e21 G with r2_5|b2_5
                  · rcases e4 G with r0_6|b0_6
                    · rcases e18 G with r1_10|b1_10
                      · exact Or.inl (fast9 73667437942305 0 1 10 11 3 2 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_5 (r5_4 G) r4_6 (r6_0 G r0_6))
                      · rcases e43 G with r5_7|b5_7
                        · rcases e58 G with r9_10|b9_10
                          · rcases e6 G with r0_8|b0_8
                            · exact Or.inl (fast9 113838146146305 0 6 4 5 3 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_4 G r4_6) (r4_5 G) (r5_3 G r3_5) r3_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_0 G r0_8))
                            · rcases e38 G with r4_8|b4_8
                              · exact Or.inl (fast9 167633448407040 3 5 7 6 4 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_5 r5_7 (r7_6 G) (r6_4 G r4_6) r4_8 (r8_9 G) r9_10 (r10_11 G) (r11_3 G r3_11))
                              · rcases e28 G with r3_4|b3_4
                                · rcases e16 G with r1_8|b1_8
                                  · exact Or.inl (fast9 111338588762145 0 1 8 9 10 11 3 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) r9_10 (r10_11 G) (r11_3 G r3_11) r3_4 r4_6 (r6_0 G r0_6))
                                  · rcases e7 G with r0_9|b0_9
                                    · exact Or.inl (fast9 132559908594945 0 6 4 5 2 3 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_11 (r11_10 G) (r10_9 G r9_10) (r9_0 G r0_9))
                                    · rcases e48 G with r6_8|b6_8
                                      · exact Or.inl (fast9 57544099242240 2 3 11 10 9 8 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_6 G r6_8) (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5))
                                      · rcases e45 G with r5_9|b5_9
                                        · rcases e11 G with r1_3|b1_3
                                          · exact Or.inl (fast9 76278778048545 0 1 3 11 10 9 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_11 (r11_10 G) (r10_9 G r9_10) (r9_5 G r5_9) (r5_4 G) r4_6 (r6_0 G r0_6))
                                          · exact Or.inr (fast10 111778537157185 0 2 3 1 10 11 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) (b3_1 G b1_3) b1_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) b6_8 (b8_9 G) (b9_0 G b0_9))
                                        · exact Or.inr (fast10 74385991401505 0 1 10 11 7 6 8 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) b6_8 (b8_4 G b4_8) (b4_5 G) b5_9 (b9_0 G b0_9))
                                · rcases e48 G with r6_8|b6_8
                                  · exact Or.inl (fast9 57544099242240 2 3 11 10 9 8 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_6 G r6_8) (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5))
                                  · exact Or.inr (fast10 73698787236385 0 1 10 11 7 6 8 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) b6_8 (b8_4 G b4_8) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
                          · rcases e32 G with r3_8|b3_8
                            · rcases e59 G with r9_11|b9_11
                              · exact b910_600 G b0_2 r4_6 b8_10 b1_9 r3_11 r3_5 b7_11 r3_6 r2_5 r0_6 b1_10 r5_7 b9_10 r3_8 r9_11
                              · exact b910_601 G b0_2 r4_6 b8_10 b1_9 r3_11 r3_5 b7_11 r3_6 r2_5 r0_6 b1_10 r5_7 b9_10 r3_8 b9_11
                            · exact b910_602 G b0_2 r4_6 b8_10 b1_9 r3_11 r3_5 b7_11 r3_6 r2_5 r0_6 b1_10 r5_7 b9_10 b3_8
                        · exact b910_603 G b0_2 r4_6 b8_10 b1_9 r3_11 r3_5 b7_11 r3_6 r2_5 r0_6 b1_10 b5_7
                    · rcases e11 G with r1_3|b1_3
                      · rcases e44 G with r5_8|b5_8
                        · rcases e58 G with r9_10|b9_10
                          · rcases e53 G with r7_9|b7_9
                            · exact Or.inl (fast9 57519940051200 2 3 11 10 9 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_10 G) (r10_9 G r9_10) (r9_7 G r7_9) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5))
                            · rcases e41 G with r4_11|b4_11
                              · exact Or.inl (fast9 95073456103680 2 3 6 4 11 10 9 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_4 G r4_6) r4_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_5 G r5_8) (r5_2 G r2_5))
                              · rcases e43 G with r5_7|b5_7
                                · rcases e28 G with r3_4|b3_4
                                  · exact Or.inl (fast9 167633703014400 3 4 6 7 5 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_4 r4_6 (r6_7 G) (r7_5 G r5_7) r5_8 (r8_9 G) r9_10 (r10_11 G) (r11_3 G r3_11))
                                  · exact Or.inr (fast10 95140404539905 0 2 3 4 11 10 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_4 b4_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_0 G b0_6))
                                · exact Or.inr (fast10 111276605243425 0 1 9 8 10 11 4 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_7 (b7_6 G) (b6_0 G b0_6))
                          · rcases e20 G with r2_4|b2_4
                            · rcases e7 G with r0_9|b0_9
                              · rcases e5 G with r0_7|b0_7
                                · exact Or.inl (fast9 653429982465 0 7 6 3 2 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_4 (r4_5 G) r5_8 (r8_9 G) (r9_0 G r0_9))
                                · rcases e15 G with r1_7|b1_7
                                  · exact Or.inl (fast9 653714806305 0 1 7 6 3 2 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_5 r5_8 (r8_9 G) (r9_0 G r0_9))
                                  · rcases e52 G with r7_8|b7_8
                                    · exact Or.inl (fast9 654815081505 0 1 3 2 4 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_4 r4_6 (r6_7 G) r7_8 (r8_9 G) (r9_0 G r0_9))
                                    · rcases e42 G with r5_6|b5_6
                                      · exact Or.inl (fast9 652943373345 0 1 3 2 4 6 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_4 r4_6 (r6_5 G r5_6) r5_8 (r8_9 G) (r9_0 G r0_9))
                                      · rcases e40 G with r4_10|b4_10
                                        · exact Or.inl (fast9 76519145091105 0 1 3 11 10 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) r5_8 (r8_9 G) (r9_0 G r0_9))
                                        · exact Or.inr (fast10 113474555871265 0 1 9 8 7 11 10 4 5 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_7 G b7_8) b7_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_6 (b6_0 G b0_6))
                              · rcases e54 G with r7_10|b7_10
                                · rcases e59 G with r9_11|b9_11
                                  · exact Or.inl (fast9 111567204000000 2 3 6 7 10 11 9 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_7 G) r7_10 (r10_11 G) (r11_9 G r9_11) (r9_8 G) (r8_5 G r5_8) (r5_2 G r2_5))
                                  · rcases e53 G with r7_9|b7_9
                                    · exact Or.inl (fast9 57618337440000 2 3 11 10 7 9 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_10 G) (r10_7 G r7_10) r7_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) (r4_2 G r2_4))
                                    · rcases e32 G with r3_8|b3_8
                                      · rcases e57 G with r8_11|b8_11
                                        · exact Or.inl (fast9 94577196867840 2 3 5 8 11 10 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 r5_8 r8_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_4 G r4_6) (r4_2 G r2_4))
                                        · rcases e13 G with r1_5|b1_5
                                          · rcases e9 G with r0_11|b0_11
                                            · exact Or.inl (fast9 167127747474465 0 1 3 2 4 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_4 r4_6 (r6_7 G) r7_10 (r10_11 G) (r11_0 G r0_11))
                                            · rcases e8 G with r0_10|b0_10
                                              · exact Or.inl (fast9 9897875223585 0 1 3 2 5 4 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_5 (r5_4 G) r4_6 (r6_7 G) r7_10 (r10_0 G r0_10))
                                              · rcases e5 G with r0_7|b0_7
                                                · exact Or.inl (fast9 131943814685985 0 1 5 4 2 3 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_11 (r11_10 G) (r10_7 G r7_10) (r7_0 G r0_7))
                                                · rcases e12 G with r1_4|b1_4
                                                  · exact Or.inl (fast9 111051808077840 1 4 6 7 10 11 3 2 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 r4_6 (r6_7 G) r7_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_5 (r5_1 G r1_5))
                                                  · rcases e47 G with r5_11|b5_11
                                                    · exact Or.inl (fast9 148435773956880 1 3 2 4 6 7 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_4 r4_6 (r6_7 G) r7_10 (r10_11 G) (r11_5 G r5_11) (r5_1 G r1_5))
                                                    · exact Or.inr (fast10 95140408655905 0 1 4 5 11 10 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_0 G b0_6))
                                          · rcases e38 G with r4_8|b4_8
                                            · exact Or.inl (fast9 57210417127680 2 3 11 10 7 6 4 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_4 G r4_6) r4_8 (r8_5 G r5_8) (r5_2 G r2_5))
                                            · exact Or.inr (fast10 148870448545825 0 1 5 4 8 9 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_9 G) b9_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                                      · rcases e10 G with r1_2|b1_2
                                        · exact Or.inl (fast9 148435767693840 1 2 5 4 6 7 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 r2_5 (r5_4 G) r4_6 (r6_7 G) r7_10 (r10_11 G) (r11_3 G r3_11) (r3_1 G r1_3))
                                        · exact Or.inr (fast10 148870445155105 0 1 2 3 8 9 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 (b8_9 G) b9_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                                · rcases e47 G with r5_11|b5_11
                                  · exact b910_604 G b0_2 r4_6 b8_10 b1_9 r3_11 r3_5 b7_11 r3_6 r2_5 b0_6 r1_3 r5_8 b9_10 r2_4 b0_9 b7_10 r5_11
                                  · exact b910_605 G b0_2 r4_6 b8_10 b1_9 r3_11 r3_5 b7_11 r3_6 r2_5 b0_6 r1_3 r5_8 b9_10 r2_4 b0_9 b7_10 b5_11
                            · exact b910_606 G b0_2 r4_6 b8_10 b1_9 r3_11 r3_5 b7_11 r3_6 r2_5 b0_6 r1_3 r5_8 b9_10 b2_4
                        · exact b910_607 G b0_2 r4_6 b8_10 b1_9 r3_11 r3_5 b7_11 r3_6 r2_5 b0_6 r1_3 b5_8
                      · exact Or.inr (fast10 148806020641345 0 2 3 1 9 8 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) (b3_1 G b1_3) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                  · exact b910_608 G b0_2 r4_6 b8_10 b1_9 r3_11 r3_5 b7_11 r3_6 b2_5
                · exact Or.inr (fast10 111276026010145 0 1 9 8 10 11 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
            · rcases e41 G with r4_11|b4_11
              · rcases e54 G with r7_10|b7_10
                · rcases e43 G with r5_7|b5_7
                  · rcases e38 G with r4_8|b4_8
                    · rcases e25 G with r2_9|b2_9
                      · exact Or.inl (fast9 57828788609280 2 3 11 10 7 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_10 G) (r10_7 G r7_10) (r7_5 G r5_7) (r5_4 G) r4_8 (r8_9 G) (r9_2 G r2_9))
                      · rcases e51 G with r6_11|b6_11
                        · exact b910_609 G b0_2 r4_6 b8_10 b1_9 r3_11 b3_5 r4_11 r7_10 r5_7 r4_8 b2_9 r6_11
                        · exact b910_610 G b0_2 r4_6 b8_10 b1_9 r3_11 b3_5 r4_11 r7_10 r5_7 r4_8 b2_9 b6_11
                    · exact b910_611 G b0_2 r4_6 b8_10 b1_9 r3_11 b3_5 r4_11 r7_10 r5_7 b4_8
                  · rcases e49 G with r6_9|b6_9
                    · rcases e38 G with r4_8|b4_8
                      · exact b910_612 G b0_2 r4_6 b8_10 b1_9 r3_11 b3_5 r4_11 r7_10 b5_7 r6_9 r4_8
                      · rcases e19 G with r1_11|b1_11
                        · exact b910_613 G b0_2 r4_6 b8_10 b1_9 r3_11 b3_5 r4_11 r7_10 b5_7 r6_9 b4_8 r1_11
                        · rcases e22 G with r2_6|b2_6
                          · rcases e8 G with r0_10|b0_10
                            · rcases e31 G with r3_7|b3_7
                              · rcases e16 G with r1_8|b1_8
                                · exact Or.inl (fast9 10185598858785 0 1 8 9 6 2 3 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_6 G r6_9) (r6_2 G r2_6) (r2_3 G) r3_7 r7_10 (r10_0 G r0_10))
                                · rcases e39 G with r4_9|b4_9
                                  · rcases e48 G with r6_8|b6_8
                                    · exact Or.inl (fast9 92875329511680 2 3 7 10 11 4 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 r7_10 (r10_11 G) (r11_4 G r4_11) r4_9 (r9_8 G) (r8_6 G r6_8) (r6_2 G r2_6))
                                    · exact Or.inr (fast10 57198067620385 0 1 11 10 8 6 7 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_6 G b6_8) (b6_7 G) (b7_5 G b5_7) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
                                  · exact Or.inr (fast10 57608405228065 0 1 11 10 8 9 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
                              · exact Or.inr (fast10 57198234737185 0 1 11 10 8 4 5 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_4 G b4_8) (b4_5 G) b5_7 (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
                            · exact Or.inr (fast10 169831601353345 0 2 3 5 4 8 9 1 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 (b5_4 G) b4_8 (b8_9 G) (b9_1 G b1_9) b1_11 (b11_10 G) (b10_0 G b0_10))
                          · exact Or.inr (fast10 57198385695265 0 1 11 10 8 4 5 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_4 G b4_8) (b4_5 G) b5_7 (b7_6 G) (b6_2 G b2_6) (b2_0 G b0_2))
                    · rcases e9 G with r0_11|b0_11
                      · rcases e18 G with r1_10|b1_10
                        · rcases e20 G with r2_4|b2_4
                          · exact Or.inl (fast9 161629367338785 0 1 10 7 6 4 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_7 G r7_10) (r7_6 G) (r6_4 G r4_6) (r4_2 G r2_4) (r2_3 G) r3_11 (r11_0 G r0_11))
                          · rcases e1 G with r0_3|b0_3
                            · rcases e27 G with r2_11|b2_11
                              · exact Or.inl (fast9 126444995254305 0 1 10 7 6 4 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_7 G r7_10) (r7_6 G) (r6_4 G r4_6) r4_11 (r11_2 G r2_11) (r2_3 G) (r3_0 G r0_3))
                              · rcases e13 G with r1_5|b1_5
                                · exact Or.inl (fast9 148435767693345 0 1 5 4 6 7 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_7 G) r7_10 (r10_11 G) (r11_3 G r3_11) (r3_0 G r0_3))
                                · exact Or.inr (fast10 167569309829665 0 1 5 7 6 9 8 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_7 (b7_6 G) b6_9 (b9_8 G) b8_10 (b10_11 G) (b11_2 G b2_11) (b2_0 G b0_2))
                            · rcases e16 G with r1_8|b1_8
                              · rcases e48 G with r6_8|b6_8
                                · rcases e47 G with r5_11|b5_11
                                  · rcases e27 G with r2_11|b2_11
                                    · rcases e21 G with r2_5|b2_5
                                      · exact Or.inl (fast9 158342633064225 0 1 8 6 4 5 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_6 G r6_8) (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_11 (r11_0 G r0_11))
                                      · rcases e40 G with r4_10|b4_10
                                        · exact Or.inl (fast9 164941047201825 0 1 8 6 7 10 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_6 G r6_8) (r6_7 G) r7_10 (r10_4 G r4_10) (r4_5 G) r5_11 (r11_0 G r0_11))
                                        · rcases e15 G with r1_7|b1_7
                                          · rcases e5 G with r0_7|b0_7
                                            · exact Or.inl (fast9 131956769882145 0 1 8 6 4 5 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_6 G r6_8) (r6_4 G r4_6) (r4_5 G) r5_11 (r11_10 G) (r10_7 G r7_10) (r7_0 G r0_7))
                                            · exact Or.inr (fast10 7179730235905 0 2 3 5 4 10 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 (b5_4 G) b4_10 (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
                                          · exact Or.inr (fast10 8066821564705 0 1 7 6 9 8 10 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_9 (b9_8 G) b8_10 (b10_4 G b4_10) (b4_2 G b2_4) (b2_3 G) (b3_0 G b0_3))
                                    · exact Or.inr (fast10 111274022709025 0 1 9 8 10 11 2 4 5 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_2 G b2_11) b2_4 (b4_5 G) (b5_3 G b3_5) (b3_0 G b0_3))
                                  · exact Or.inr (fast10 111274020612385 0 1 9 8 10 11 5 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_2 G b2_4) (b2_3 G) (b3_0 G b0_3))
                                · exact Or.inr (fast10 225040705825 0 1 9 8 6 7 5 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_5 G b5_7) (b5_4 G) (b4_2 G b2_4) (b2_3 G) (b3_0 G b0_3))
                              · exact Or.inr (fast10 289465215265 0 1 8 9 6 7 5 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_5 G b5_7) (b5_4 G) (b4_2 G b2_4) (b2_3 G) (b3_0 G b0_3))
                        · exact Or.inr (fast10 3661300275745 0 1 10 8 9 6 7 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_5 G b5_7) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
                      · exact Or.inr (fast10 186334308217345 0 2 3 5 7 6 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 b5_7 (b7_6 G) b6_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                · rcases e42 G with r5_6|b5_6
                  · rcases e37 G with r4_7|b4_7
                    · rcases e22 G with r2_6|b2_6
                      · exact b910_614 G b0_2 r4_6 b8_10 b1_9 r3_11 b3_5 r4_11 b7_10 r5_6 r4_7 r2_6
                      · exact b910_615 G b0_2 r4_6 b8_10 b1_9 r3_11 b3_5 r4_11 b7_10 r5_6 r4_7 b2_6
                    · exact Or.inr (fast10 5722515937825 0 1 9 8 10 7 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_7 G b7_10) (b7_4 G b4_7) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
                  · exact Or.inr (fast10 5722632919585 0 1 9 8 10 7 6 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_7 G b7_10) (b7_6 G) (b6_5 G b5_6) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
              · exact Or.inr (fast10 111274021591585 0 1 9 8 10 11 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
          · rcases e43 G with r5_7|b5_7
            · rcases e2 G with r0_4|b0_4
              · rcases e48 G with r6_8|b6_8
                · rcases e29 G with r3_5|b3_5
                  · rcases e15 G with r1_7|b1_7
                    · rcases e25 G with r2_9|b2_9
                      · rcases e1 G with r0_3|b0_3
                        · exact Or.inl (fast9 298341442305 0 3 2 9 8 6 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_5 G r5_7) (r5_4 G) (r4_0 G r0_4))
                        · rcases e27 G with r2_11|b2_11
                          · rcases e8 G with r0_10|b0_10
                            · exact Or.inl (fast9 151067757119265 0 1 7 6 8 9 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_8 (r8_9 G) (r9_2 G r2_9) r2_11 (r11_10 G) (r10_0 G r0_10))
                            · rcases e18 G with r1_10|b1_10
                              · exact Or.inl (fast9 74109795501345 0 1 10 11 2 9 8 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_2 G r2_11) r2_9 (r9_8 G) (r8_6 G r6_8) (r6_4 G r4_6) (r4_0 G r0_4))
                              · rcases e40 G with r4_10|b4_10
                                · exact Or.inl (fast9 131942205445665 0 1 7 5 3 2 11 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) (r5_3 G r3_5) (r3_2 G) r2_11 (r11_10 G) (r10_4 G r4_10) (r4_0 G r0_4))
                                · rcases e44 G with r5_8|b5_8
                                  · rcases e54 G with r7_10|b7_10
                                    · exact Or.inl (fast9 92359791048225 0 1 7 10 11 2 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) r3_5 (r5_4 G) (r4_0 G r0_4))
                                    · rcases e51 G with r6_11|b6_11
                                      · exact Or.inl (fast9 87961811645985 0 1 7 6 11 2 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_11 (r11_2 G r2_11) (r2_3 G) r3_5 (r5_4 G) (r4_0 G r0_4))
                                      · exact Or.inr (fast10 146460112886305 0 1 9 8 10 7 6 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_7 G b7_10) (b7_6 G) b6_11 (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                                  · exact Or.inr (fast10 148657413724705 0 1 9 8 5 4 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                          · rcases e14 G with r1_6|b1_6
                            · exact Or.inl (fast9 360836593185 0 1 6 8 9 2 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_5 (r5_4 G) (r4_0 G r0_4))
                            · rcases e5 G with r0_7|b0_7
                              · exact Or.inl (fast9 444935062785 0 4 5 3 2 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_0 G r0_7))
                              · exact Or.inr (fast10 76375943819905 0 2 3 11 10 8 9 1 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_1 G b1_9) b1_6 (b6_7 G) (b7_0 G b0_7))
                      · rcases e24 G with r2_8|b2_8
                        · exact Or.inl (fast9 22356260385 0 1 7 6 8 2 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_8 (r8_2 G r2_8) (r2_3 G) r3_5 (r5_4 G) (r4_0 G r0_4))
                        · rcases e40 G with r4_10|b4_10
                          · exact b910_616 G b0_2 r4_6 b8_10 b1_9 b3_11 r5_7 r0_4 r6_8 r3_5 r1_7 b2_9 b2_8 r4_10
                          · exact b910_617 G b0_2 r4_6 b8_10 b1_9 b3_11 r5_7 r0_4 r6_8 r3_5 r1_7 b2_9 b2_8 b4_10
                    · rcases e49 G with r6_9|b6_9
                      · rcases e4 G with r0_6|b0_6
                        · rcases e10 G with r1_2|b1_2
                          · rcases e39 G with r4_9|b4_9
                            · exact Or.inl (fast9 515552723745 0 1 2 3 5 4 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 (r5_4 G) r4_9 (r9_8 G) (r8_6 G r6_8) (r6_0 G r0_6))
                            · rcases e44 G with r5_8|b5_8
                              · exact Or.inl (fast9 506946208545 0 1 2 3 5 8 9 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 r5_8 (r8_9 G) (r9_6 G r6_9) (r6_4 G r4_6) (r4_0 G r0_4))
                              · exact Or.inr (fast10 148666003528225 0 1 9 4 5 8 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_4 G b4_9) (b4_5 G) b5_8 b8_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                          · rcases e39 G with r4_9|b4_9
                            · exact b910_618 G b0_2 r4_6 b8_10 b1_9 b3_11 r5_7 r0_4 r6_8 r3_5 b1_7 r6_9 r0_6 b1_2 r4_9
                            · exact b910_619 G b0_2 r4_6 b8_10 b1_9 b3_11 r5_7 r0_4 r6_8 r3_5 b1_7 r6_9 r0_6 b1_2 b4_9
                        · exact Or.inr (fast10 76375692161665 0 2 3 11 10 8 9 1 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_1 G b1_9) b1_7 (b7_6 G) (b6_0 G b0_6))
                      · exact Or.inr (fast10 148804309391905 0 1 7 6 9 8 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_9 (b9_8 G) b8_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                  · rcases e41 G with r4_11|b4_11
                    · rcases e14 G with r1_6|b1_6
                      · rcases e20 G with r2_4|b2_4
                        · rcases e58 G with r9_10|b9_10
                          · rcases e34 G with r3_10|b3_10
                            · exact Or.inl (fast9 6957897971745 0 1 6 8 9 10 3 2 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_8 (r8_9 G) r9_10 (r10_3 G r3_10) (r3_2 G) r2_4 (r4_0 G r0_4))
                            · rcases e15 G with r1_7|b1_7
                              · exact Or.inl (fast9 148868734451745 0 1 7 6 8 9 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_8 (r8_9 G) r9_10 (r10_11 G) (r11_4 G r4_11) (r4_0 G r0_4))
                              · rcases e49 G with r6_9|b6_9
                                · rcases e27 G with r2_11|b2_11
                                  · exact Or.inl (fast9 130103200253985 0 1 6 8 9 10 11 2 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_8 (r8_9 G) r9_10 (r10_11 G) (r11_2 G r2_11) r2_4 (r4_0 G r0_4))
                                  · rcases e38 G with r4_8|b4_8
                                    · rcases e9 G with r0_11|b0_11
                                      · exact Or.inl (fast9 167633734467585 0 4 5 7 6 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) r5_7 (r7_6 G) r6_8 (r8_9 G) r9_10 (r10_11 G) (r11_0 G r0_11))
                                      · rcases e30 G with r3_6|b3_6
                                        · rcases e19 G with r1_11|b1_11
                                          · exact Or.inl (fast9 57518303311905 0 1 11 10 9 6 3 2 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_9 G r9_10) (r9_6 G r6_9) (r6_3 G r3_6) (r3_2 G) r2_4 (r4_0 G r0_4))
                                          · rcases e52 G with r7_8|b7_8
                                            · exact Or.inl (fast9 148868986109985 0 1 6 7 8 9 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_8 (r8_9 G) r9_10 (r10_11 G) (r11_4 G r4_11) (r4_0 G r0_4))
                                            · rcases e45 G with r5_9|b5_9
                                              · exact Or.inl (fast9 148847516516385 0 1 6 7 5 9 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_5 G r5_7) r5_9 r9_10 (r10_11 G) (r11_4 G r4_11) (r4_0 G r0_4))
                                              · rcases e23 G with r2_7|b2_7
                                                · exact Or.inl (fast9 111328027418880 2 3 6 9 10 11 4 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 r6_9 r9_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) r5_7 (r7_2 G r2_7))
                                                · exact Or.inr (fast10 186333672789025 0 1 7 2 3 5 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_2 G b2_7) (b2_3 G) b3_5 b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                                        · exact Or.inr (fast10 186334270468705 0 2 3 6 7 1 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_6 (b6_7 G) (b7_1 G b1_7) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                                    · exact Or.inr (fast10 167349112371745 0 1 9 8 4 5 3 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_3 G b3_5) b3_10 (b10_11 G) (b11_2 G b2_11) (b2_0 G b0_2))
                                · exact Or.inr (fast10 148804309391905 0 1 7 6 9 8 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_9 (b9_8 G) b8_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                          · rcases e55 G with r7_11|b7_11
                            · exact b910_620 G b0_2 r4_6 b8_10 b1_9 b3_11 r5_7 r0_4 r6_8 b3_5 r4_11 r1_6 r2_4 b9_10 r7_11
                            · rcases e30 G with r3_6|b3_6
                              · rcases e50 G with r6_10|b6_10
                                · rcases e38 G with r4_8|b4_8
                                  · rcases e7 G with r0_9|b0_9
                                    · rcases e57 G with r8_11|b8_11
                                      · exact Or.inl (fast9 123798188082465 0 1 6 3 2 4 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_3 G r3_6) (r3_2 G) r2_4 r4_11 (r11_8 G r8_11) (r8_9 G) (r9_0 G r0_9))
                                      · rcases e44 G with r5_8|b5_8
                                        · exact Or.inl (fast9 652893111585 0 1 6 3 2 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_3 G r3_6) (r3_2 G) r2_4 (r4_5 G) r5_8 (r8_9 G) (r9_0 G r0_9))
                                        · rcases e15 G with r1_7|b1_7
                                          · exact Or.inl (fast9 653707925025 0 1 7 6 3 2 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_4 r4_8 (r8_9 G) (r9_0 G r0_9))
                                          · exact Or.inr (fast10 76309497682465 0 1 7 11 10 9 8 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_5 G b5_8) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
                                    · rcases e59 G with r9_11|b9_11
                                      · rcases e37 G with r4_7|b4_7
                                        · rcases e18 G with r1_10|b1_10
                                          · exact Or.inl (fast9 74038911762465 0 1 10 11 9 8 6 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_9 G r9_11) (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_4 G r4_7) (r4_0 G r0_4))
                                          · rcases e24 G with r2_8|b2_8
                                            · exact Or.inl (fast9 141244345435425 0 1 6 3 2 8 9 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_3 G r3_6) (r3_2 G) r2_8 (r8_9 G) r9_11 (r11_4 G r4_11) (r4_0 G r0_4))
                                            · rcases e12 G with r1_4|b1_4
                                              · rcases e8 G with r0_10|b0_10
                                                · exact Or.inl (fast9 151141056970785 0 1 4 7 6 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_7 (r7_6 G) r6_8 (r8_9 G) r9_11 (r11_10 G) (r10_0 G r0_10))
                                                · rcases e6 G with r0_8|b0_8
                                                  · exact Or.inl (fast9 130331940421665 0 1 4 7 6 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_7 (r7_6 G) r6_10 (r10_11 G) (r11_9 G r9_11) (r9_8 G) (r8_0 G r0_8))
                                                  · rcases e42 G with r5_6|b5_6
                                                    · rcases e26 G with r2_10|b2_10
                                                      · exact Or.inl (fast9 113610525837345 0 1 6 8 9 11 10 2 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_8 (r8_9 G) r9_11 (r11_10 G) (r10_2 G r2_10) r2_4 (r4_0 G r0_4))
                                                      · rcases e4 G with r0_6|b0_6
                                                        · rcases e34 G with r3_10|b3_10
                                                          · exact Or.inl (fast9 113610626138145 0 1 4 8 9 11 10 3 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_8 (r8_9 G) r9_11 (r11_10 G) (r10_3 G r3_10) r3_6 (r6_0 G r0_6))
                                                          · rcases e46 G with r5_10|b5_10
                                                            · exact Or.inl (fast9 111566225866785 0 1 4 5 10 11 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_10 (r10_11 G) (r11_9 G r9_11) (r9_8 G) (r8_6 G r6_8) (r6_0 G r0_6))
                                                            · rcases e15 G with r1_7|b1_7
                                                              · exact Or.inl (fast9 132376143593505 0 1 7 4 8 9 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_4 G r4_7) r4_8 (r8_9 G) r9_11 (r11_10 G) (r10_6 G r6_10) (r6_0 G r0_6))
                                                              · exact Or.inr (fast10 76592963418145 0 1 7 11 10 5 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_11 (b11_10 G) (b10_5 G b5_10) (b5_3 G b3_5) (b3_2 G) b2_8 (b8_9 G) (b9_0 G b0_9))
                                                        · exact Or.inr (fast10 146460968515105 0 1 9 8 10 2 3 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_2 G b2_10) (b2_3 G) b3_11 (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                                                    · exact Or.inr (fast10 92566871644705 0 1 9 10 11 7 6 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 b9_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_5 G b5_6) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
                                              · exact Or.inr (fast10 113838112594465 0 1 4 5 3 11 10 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) b3_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_2 G b2_8) (b2_0 G b0_2))
                                        · exact Or.inr (fast10 92566754662945 0 1 9 10 11 7 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 b9_10 (b10_11 G) (b11_7 G b7_11) (b7_4 G b4_7) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
                                      · rcases e16 G with r1_8|b1_8
                                        · rcases e33 G with r3_9|b3_9
                                          · exact Or.inl (fast9 289751519265 0 1 8 9 3 6 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_3 G r3_9) r3_6 (r6_7 G) (r7_5 G r5_7) (r5_4 G) (r4_0 G r0_4))
                                          · rcases e53 G with r7_9|b7_9
                                            · exact Or.inl (fast9 289206269985 0 1 8 9 7 6 3 2 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_4 (r4_0 G r0_4))
                                            · rcases e25 G with r2_9|b2_9
                                              · rcases e12 G with r1_4|b1_4
                                                · exact Or.inl (fast9 589571450640 1 4 5 7 6 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) r5_7 (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_9 (r9_8 G) (r8_1 G r1_8))
                                                · rcases e44 G with r5_8|b5_8
                                                  · exact Or.inl (fast9 442440959265 0 1 6 3 2 9 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_3 G r3_6) (r3_2 G) r2_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) (r4_0 G r0_4))
                                                  · exact Or.inr (fast10 141173163530785 0 1 4 5 8 9 7 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 (b8_9 G) (b9_7 G b7_9) b7_11 (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                                              · rcases e13 G with r1_5|b1_5
                                                · rcases e9 G with r0_11|b0_11
                                                  · exact Or.inl (fast9 167125888296225 0 1 5 4 2 3 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_6 r6_10 (r10_11 G) (r11_0 G r0_11))
                                                  · rcases e24 G with r2_8|b2_8
                                                    · exact Or.inl (fast9 35521128225 0 1 5 7 6 3 2 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_7 (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_8 (r8_4 G r4_8) (r4_0 G r0_4))
                                                    · rcases e12 G with r1_4|b1_4
                                                      · rcases e39 G with r4_9|b4_9
                                                        · exact Or.inl (fast9 589285512720 1 5 7 6 3 2 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 r5_7 (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_4 r4_9 (r9_8 G) (r8_1 G r1_8))
                                                        · exact Or.inr (fast10 186057988794145 0 1 9 4 5 3 2 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_4 G b4_9) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_8 b8_10 (b10_11 G) (b11_0 G b0_11))
                                                      · exact Or.inr (fast10 176504101361185 0 1 4 5 3 2 8 9 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_8 (b8_9 G) (b9_7 G b7_9) b7_11 (b11_0 G b0_11))
                                                · rcases e5 G with r0_7|b0_7
                                                  · exact Or.inl (fast9 15376799265 0 1 8 6 3 2 4 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_6 G r6_8) (r6_3 G r3_6) (r3_2 G) r2_4 (r4_5 G) r5_7 (r7_0 G r0_7))
                                                  · exact Or.inr (fast10 167570836571425 0 1 5 3 2 9 8 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_3 G b3_5) (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_11 G) (b11_7 G b7_11) (b7_0 G b0_7))
                                        · rcases e39 G with r4_9|b4_9
                                          · rcases e10 G with r1_2|b1_2
                                            · rcases e34 G with r3_10|b3_10
                                              · exact Or.inl (fast9 5499546845985 0 1 2 3 10 6 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_10 (r10_6 G r6_10) (r6_7 G) (r7_5 G r5_7) (r5_4 G) (r4_0 G r0_4))
                                              · rcases e3 G with r0_5|b0_5
                                                · exact Or.inl (fast9 506900005665 0 1 2 3 6 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_6 r6_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) (r5_0 G r0_5))
                                                · rcases e23 G with r2_7|b2_7
                                                  · rcases e49 G with r6_9|b6_9
                                                    · rcases e9 G with r0_11|b0_11
                                                      · exact Or.inl (fast9 158331376780065 0 1 2 3 6 7 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_6 (r6_7 G) (r7_5 G r5_7) (r5_4 G) r4_11 (r11_0 G r0_11))
                                                      · rcases e32 G with r3_8|b3_8
                                                        · exact Or.inl (fast9 23463543585 0 1 2 3 8 6 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_8 (r8_6 G r6_8) (r6_7 G) (r7_5 G r5_7) (r5_4 G) (r4_0 G r0_4))
                                                        · rcases e22 G with r2_6|b2_6
                                                          · rcases e6 G with r0_8|b0_8
                                                            · exact Or.inl (fast9 40357085985 0 1 2 3 6 7 5 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_6 (r6_7 G) (r7_5 G r5_7) (r5_4 G) r4_8 (r8_0 G r0_8))
                                                            · rcases e33 G with r3_9|b3_9
                                                              · exact Or.inl (fast9 345586090785 0 1 2 3 9 6 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_9 (r9_6 G r6_9) (r6_7 G) (r7_5 G r5_7) (r5_4 G) (r4_0 G r0_4))
                                                              · rcases e4 G with r0_6|b0_6
                                                                · exact Or.inl (fast9 581050958625 0 1 2 7 5 4 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_7 (r7_5 G r5_7) (r5_4 G) r4_8 (r8_9 G) (r9_6 G r6_9) (r6_0 G r0_6))
                                                                · rcases e21 G with r2_5|b2_5
                                                                  · exact Or.inl (fast9 581268210465 0 1 2 5 7 6 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_5 r5_7 (r7_6 G) r6_8 (r8_9 G) (r9_4 G r4_9) (r4_0 G r0_4))
                                                                  · exact Or.inr (fast10 148870447252225 0 5 2 3 8 9 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_2 G b2_5) (b2_3 G) b3_8 (b8_9 G) b9_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                                                          · exact Or.inr (fast10 151335152403745 0 1 8 3 2 6 7 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_3 G b3_8) (b3_2 G) b2_6 (b6_7 G) b7_11 (b11_10 G) (b10_9 G b9_10) (b9_0 G b0_9))
                                                    · exact Or.inr (fast10 132230852680225 0 1 8 9 6 7 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) b7_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
                                                  · exact Or.inr (fast10 111340326787105 0 1 8 9 10 11 7 2 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_10 (b10_11 G) (b11_7 G b7_11) (b7_2 G b2_7) (b2_3 G) b3_5 (b5_0 G b0_5))
                                            · rcases e37 G with r4_7|b4_7
                                              · exact b910_621 G b0_2 r4_6 b8_10 b1_9 b3_11 r5_7 r0_4 r6_8 b3_5 r4_11 r1_6 r2_4 b9_10 b7_11 r3_6 r6_10 r4_8 b0_9 b9_11 b1_8 r4_9 b1_2 r4_7
                                              · exact Or.inr (fast10 151322172474145 0 1 2 3 5 4 7 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 (b5_4 G) b4_7 b7_11 (b11_10 G) (b10_9 G b9_10) (b9_0 G b0_9))
                                          · exact Or.inr (fast10 92784187382305 0 1 8 10 11 9 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 b8_10 (b10_11 G) (b11_9 G b9_11) (b9_4 G b4_9) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
                                  · rcases e15 G with r1_7|b1_7
                                    · rcases e26 G with r2_10|b2_10
                                      · exact Or.inl (fast9 148434942776865 0 1 7 6 3 2 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_10 (r10_11 G) (r11_4 G r4_11) (r4_0 G r0_4))
                                      · exact Or.inr (fast10 150856437955105 0 1 9 8 4 5 3 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_3 G b3_5) b3_11 (b11_10 G) (b10_2 G b2_10) (b2_0 G b0_2))
                                    · exact Or.inr (fast10 75892886313505 0 1 7 11 10 8 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_11 (b11_10 G) (b10_8 G b8_10) (b8_4 G b4_8) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
                                · exact Or.inr (fast10 146460364544545 0 1 9 8 10 6 7 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_6 G b6_10) (b6_7 G) b7_11 (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                              · exact Or.inr (fast10 111276026010145 0 1 9 8 10 11 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
                        · exact Or.inr (fast10 111274021714465 0 1 9 8 10 11 3 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_3 G b3_11) b3_5 (b5_4 G) (b4_2 G b2_4) (b2_0 G b0_2))
                      · exact b910_622 G b0_2 r4_6 b8_10 b1_9 b3_11 r5_7 r0_4 r6_8 b3_5 r4_11 b1_6
                    · exact Or.inr (fast10 111274021591585 0 1 9 8 10 11 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
                · rcases e54 G with r7_10|b7_10
                  · rcases e29 G with r3_5|b3_5
                    · rcases e53 G with r7_9|b7_9
                      · rcases e27 G with r2_11|b2_11
                        · exact b910_623 G b0_2 r4_6 b8_10 b1_9 b3_11 r5_7 r0_4 b6_8 r7_10 r3_5 r7_9 r2_11
                        · rcases e13 G with r1_5|b1_5
                          · exact b910_624 G b0_2 r4_6 b8_10 b1_9 b3_11 r5_7 r0_4 b6_8 r7_10 r3_5 r7_9 b2_11 r1_5
                          · exact b910_625 G b0_2 r4_6 b8_10 b1_9 b3_11 r5_7 r0_4 b6_8 r7_10 r3_5 r7_9 b2_11 b1_5
                      · exact Or.inr (fast10 148667155651105 0 1 9 7 6 8 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_7 G b7_9) (b7_6 G) b6_8 b8_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                    · rcases e37 G with r4_7|b4_7
                      · rcases e41 G with r4_11|b4_11
                        · rcases e53 G with r7_9|b7_9
                          · rcases e20 G with r2_4|b2_4
                            · rcases e16 G with r1_8|b1_8
                              · rcases e8 G with r0_10|b0_10
                                · exact Or.inl (fast9 150922204741665 0 1 8 9 7 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_7 G r7_9) (r7_5 G r5_7) (r5_4 G) r4_11 (r11_10 G) (r10_0 G r0_10))
                                · rcases e23 G with r2_7|b2_7
                                  · rcases e11 G with r1_3|b1_3
                                    · exact Or.inl (fast9 95148289827600 1 3 2 4 11 10 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_4 r4_11 (r11_10 G) (r10_7 G r7_10) r7_9 (r9_8 G) (r8_1 G r1_8))
                                    · rcases e55 G with r7_11|b7_11
                                      · rcases e1 G with r0_3|b0_3
                                        · exact Or.inl (fast9 289111775265 0 1 8 9 7 5 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_7 G r7_9) (r7_5 G r5_7) (r5_4 G) (r4_2 G r2_4) (r2_3 G) (r3_0 G r0_3))
                                        · rcases e33 G with r3_9|b3_9
                                          · exact Or.inl (fast9 289650857505 0 1 8 9 3 2 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_7 (r7_5 G r5_7) (r5_4 G) (r4_0 G r0_4))
                                          · rcases e32 G with r3_8|b3_8
                                            · exact Or.inl (fast9 148448565871905 0 1 8 3 2 7 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_3 G r3_8) (r3_2 G) r2_7 r7_10 (r10_11 G) (r11_4 G r4_11) (r4_0 G r0_4))
                                            · rcases e51 G with r6_11|b6_11
                                              · exact Or.inl (fast9 130031611871265 0 1 8 9 7 10 11 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_7 G r7_9) r7_10 (r10_11 G) (r11_6 G r6_11) (r6_4 G r4_6) (r4_0 G r0_4))
                                              · rcases e46 G with r5_10|b5_10
                                                · exact Or.inl (fast9 148723181617185 0 1 8 9 7 5 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_7 G r7_9) (r7_5 G r5_7) r5_10 (r10_11 G) (r11_4 G r4_11) (r4_0 G r0_4))
                                                · exact Or.inr (fast10 113473128274465 0 1 9 8 6 11 10 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_6 G b6_8) b6_11 (b11_10 G) (b10_5 G b5_10) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
                                      · exact Or.inr (fast10 169696422801985 0 2 3 1 9 8 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) (b3_1 G b1_3) b1_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
                                  · exact Or.inr (fast10 169549823510305 0 1 9 8 6 7 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_11 (b11_10 G) (b10_0 G b0_10))
                              · rcases e42 G with r5_6|b5_6
                                · exact b910_626 G b0_2 r4_6 b8_10 b1_9 b3_11 r5_7 r0_4 b6_8 r7_10 b3_5 r4_7 r4_11 r7_9 r2_4 b1_8 r5_6
                                · exact b910_627 G b0_2 r4_6 b8_10 b1_9 b3_11 r5_7 r0_4 b6_8 r7_10 b3_5 r4_7 r4_11 r7_9 r2_4 b1_8 b5_6
                            · exact Or.inr (fast10 111274021714465 0 1 9 8 10 11 3 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_3 G b3_11) b3_5 (b5_4 G) (b4_2 G b2_4) (b2_0 G b0_2))
                          · exact Or.inr (fast10 148667155651105 0 1 9 7 6 8 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_7 G b7_9) (b7_6 G) b6_8 b8_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                        · exact Or.inr (fast10 111274021591585 0 1 9 8 10 11 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
                      · exact Or.inr (fast10 225041685025 0 1 9 8 6 7 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_4 G b4_7) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
                  · exact Or.inr (fast10 148659102587425 0 1 9 8 6 7 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) b7_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
              · rcases e21 G with r2_5|b2_5
                · rcases e13 G with r1_5|b1_5
                  · rcases e52 G with r7_8|b7_8
                    · rcases e30 G with r3_6|b3_6
                      · exact b910_628 G b0_2 r4_6 b8_10 b1_9 b3_11 r5_7 b0_4 r2_5 r1_5 r7_8 r3_6
                      · rcases e55 G with r7_11|b7_11
                        · rcases e46 G with r5_10|b5_10
                          · rcases e23 G with r2_7|b2_7
                            · exact b910_629 G b0_2 r4_6 b8_10 b1_9 b3_11 r5_7 b0_4 r2_5 r1_5 r7_8 b3_6 r7_11 r5_10 r2_7
                            · exact Or.inr (fast10 111276562872865 0 1 9 8 10 11 3 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_3 G b3_11) b3_6 (b6_7 G) (b7_2 G b2_7) (b2_0 G b0_2))
                          · exact b910_630 G b0_2 r4_6 b8_10 b1_9 b3_11 r5_7 b0_4 r2_5 r1_5 r7_8 b3_6 r7_11 b5_10
                        · exact Or.inr (fast10 111276026010145 0 1 9 8 10 11 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
                    · rcases e50 G with r6_10|b6_10
                      · rcases e49 G with r6_9|b6_9
                        · rcases e30 G with r3_6|b3_6
                          · rcases e47 G with r5_11|b5_11
                            · exact b910_631 G b0_2 r4_6 b8_10 b1_9 b3_11 r5_7 b0_4 r2_5 r1_5 b7_8 r6_10 r6_9 r3_6 r5_11
                            · exact b910_632 G b0_2 r4_6 b8_10 b1_9 b3_11 r5_7 b0_4 r2_5 r1_5 b7_8 r6_10 r6_9 r3_6 b5_11
                          · exact b910_633 G b0_2 r4_6 b8_10 b1_9 b3_11 r5_7 b0_4 r2_5 r1_5 b7_8 r6_10 r6_9 b3_6
                        · exact Or.inr (fast10 148667407309345 0 1 9 6 7 8 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_6 G b6_9) (b6_7 G) b7_8 b8_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                      · exact Or.inr (fast10 148658850929185 0 1 9 8 7 6 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) b6_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                  · exact Or.inr (fast10 76373118562945 0 2 3 11 10 8 9 1 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_1 G b1_9) b1_5 (b5_4 G) (b4_0 G b0_4))
                · exact Or.inr (fast10 111274022828065 0 1 9 8 10 11 3 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_5 (b5_4 G) (b4_0 G b0_4))
            · exact b910_634 G b0_2 r4_6 b8_10 b1_9 b3_11 b5_7
    · rcases e56 G with r8_10|b8_10
      · rcases e13 G with r1_5|b1_5
        · rcases e33 G with r3_9|b3_9
          · rcases e9 G with r0_11|b0_11
            · rcases e21 G with r2_5|b2_5
              · exact Or.inl (fast9 167568152220705 0 1 5 2 3 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
              · rcases e28 G with r3_4|b3_4
                · exact Or.inl (fast9 167568152481825 0 1 5 4 3 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_3 G r3_4) r3_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                · rcases e53 G with r7_9|b7_9
                  · rcases e42 G with r5_6|b5_6
                    · exact Or.inl (fast9 167569561485345 0 1 5 6 7 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_6 (r6_7 G) r7_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                    · rcases e15 G with r1_7|b1_7
                      · rcases e20 G with r2_4|b2_4
                        · rcases e54 G with r7_10|b7_10
                          · exact Or.inl (fast9 9240892888080 1 5 4 2 3 9 8 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_9 (r9_8 G) r8_10 (r10_7 G r7_10) (r7_1 G r1_7))
                          · rcases e19 G with r1_11|b1_11
                            · exact Or.inl (fast9 167568151368720 1 5 4 2 3 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_9 (r9_8 G) r8_10 (r10_11 G) (r11_1 G r1_11))
                            · exact Or.inr (fast10 57176055388705 0 1 11 10 7 6 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_5 G b5_6) (b5_4 G) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
                        · rcases e54 G with r7_10|b7_10
                          · exact b910_635 G b0_2 b4_6 r8_10 r1_5 r3_9 r0_11 b2_5 b3_4 r7_9 b5_6 r1_7 b2_4 r7_10
                          · exact b910_636 G b0_2 b4_6 r8_10 r1_5 r3_9 r0_11 b2_5 b3_4 r7_9 b5_6 r1_7 b2_4 b7_10
                      · exact b910_637 G b0_2 b4_6 r8_10 r1_5 r3_9 r0_11 b2_5 b3_4 r7_9 b5_6 b1_7
                  · rcases e57 G with r8_11|b8_11
                    · rcases e18 G with r1_10|b1_10
                      · rcases e20 G with r2_4|b2_4
                        · exact Or.inl (fast9 158845073909025 0 1 5 4 2 3 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_9 (r9_8 G) r8_11 (r11_0 G r0_11))
                        · rcases e14 G with r1_6|b1_6
                          · exact b910_638 G b0_2 b4_6 r8_10 r1_5 r3_9 r0_11 b2_5 b3_4 b7_9 r8_11 r1_10 b2_4 r1_6
                          · exact b910_639 G b0_2 b4_6 r8_10 r1_5 r3_9 r0_11 b2_5 b3_4 b7_9 r8_11 r1_10 b2_4 b1_6
                      · exact b910_640 G b0_2 b4_6 r8_10 r1_5 r3_9 r0_11 b2_5 b3_4 b7_9 r8_11 b1_10
                    · exact b910_641 G b0_2 b4_6 r8_10 r1_5 r3_9 r0_11 b2_5 b3_4 b7_9 b8_11
            · rcases e29 G with r3_5|b3_5
              · rcases e55 G with r7_11|b7_11
                · rcases e5 G with r0_7|b0_7
                  · exact Or.inl (fast9 148805856018465 0 1 5 3 9 8 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) r3_9 (r9_8 G) r8_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
                  · rcases e14 G with r1_6|b1_6
                    · exact Or.inl (fast9 130041025409040 1 5 3 9 8 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_3 G r3_5) r3_9 (r9_8 G) r8_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_1 G r1_6))
                    · rcases e45 G with r5_9|b5_9
                      · rcases e4 G with r0_6|b0_6
                        · exact Or.inl (fast9 130041026445345 0 1 5 9 8 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_8 G) r8_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
                        · rcases e22 G with r2_6|b2_6
                          · exact Or.inl (fast9 130041026453760 2 3 5 9 8 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 r5_9 (r9_8 G) r8_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_2 G r2_6))
                          · rcases e34 G with r3_10|b3_10
                            · exact b910_642 G b0_2 b4_6 r8_10 r1_5 r3_9 b0_11 r3_5 r7_11 b0_7 b1_6 r5_9 b0_6 b2_6 r3_10
                            · exact b910_643 G b0_2 b4_6 r8_10 r1_5 r3_9 b0_11 r3_5 r7_11 b0_7 b1_6 r5_9 b0_6 b2_6 b3_10
                      · exact b910_644 G b0_2 b4_6 r8_10 r1_5 r3_9 b0_11 r3_5 r7_11 b0_7 b1_6 b5_9
                · rcases e16 G with r1_8|b1_8
                  · rcases e41 G with r4_11|b4_11
                    · exact b910_645 G b0_2 b4_6 r8_10 r1_5 r3_9 b0_11 r3_5 b7_11 r1_8 r4_11
                    · rcases e45 G with r5_9|b5_9
                      · rcases e27 G with r2_11|b2_11
                        · exact b910_646 G b0_2 b4_6 r8_10 r1_5 r3_9 b0_11 r3_5 b7_11 r1_8 b4_11 r5_9 r2_11
                        · rcases e51 G with r6_11|b6_11
                          · exact b910_647 G b0_2 b4_6 r8_10 r1_5 r3_9 b0_11 r3_5 b7_11 r1_8 b4_11 r5_9 b2_11 r6_11
                          · rcases e18 G with r1_10|b1_10
                            · rcases e23 G with r2_7|b2_7
                              · exact b910_648 G b0_2 b4_6 r8_10 r1_5 r3_9 b0_11 r3_5 b7_11 r1_8 b4_11 r5_9 b2_11 b6_11 r1_10 r2_7
                              · rcases e7 G with r0_9|b0_9
                                · rcases e22 G with r2_6|b2_6
                                  · exact b910_649 G b0_2 b4_6 r8_10 r1_5 r3_9 b0_11 r3_5 b7_11 r1_8 b4_11 r5_9 b2_11 b6_11 r1_10 b2_7 r0_9 r2_6
                                  · exact b910_650 G b0_2 b4_6 r8_10 r1_5 r3_9 b0_11 r3_5 b7_11 r1_8 b4_11 r5_9 b2_11 b6_11 r1_10 b2_7 r0_9 b2_6
                                · rcases e44 G with r5_8|b5_8
                                  · rcases e52 G with r7_8|b7_8
                                    · exact b910_651 G b0_2 b4_6 r8_10 r1_5 r3_9 b0_11 r3_5 b7_11 r1_8 b4_11 r5_9 b2_11 b6_11 r1_10 b2_7 b0_9 r5_8 r7_8
                                    · exact b910_652 G b0_2 b4_6 r8_10 r1_5 r3_9 b0_11 r3_5 b7_11 r1_8 b4_11 r5_9 b2_11 b6_11 r1_10 b2_7 b0_9 r5_8 b7_8
                                  · rcases e35 G with r3_11|b3_11
                                    · rcases e54 G with r7_10|b7_10
                                      · rcases e10 G with r1_2|b1_2
                                        · rcases e14 G with r1_6|b1_6
                                          · exact Or.inl (fast9 8068251267600 1 2 3 5 9 8 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_5 r5_9 (r9_8 G) r8_10 (r10_7 G r7_10) (r7_6 G) (r6_1 G r1_6))
                                          · exact Or.inr (fast10 106280098661665 0 1 6 7 2 11 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_2 G b2_7) b2_11 (b11_4 G b4_11) (b4_5 G) b5_8 (b8_9 G) (b9_0 G b0_9))
                                        · exact Or.inr (fast10 106280132215585 0 1 2 7 6 11 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_7 (b7_6 G) b6_11 (b11_4 G b4_11) (b4_5 G) b5_8 (b8_9 G) (b9_0 G b0_9))
                                      · exact Or.inr (fast10 57901905805825 0 2 11 10 7 6 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 b2_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_8 (b8_9 G) (b9_0 G b0_9))
                                    · exact Or.inr (fast10 71096045351425 0 2 3 11 7 6 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_11 (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_8 (b8_9 G) (b9_0 G b0_9))
                            · rcases e31 G with r3_7|b3_7
                              · exact b910_653 G b0_2 b4_6 r8_10 r1_5 r3_9 b0_11 r3_5 b7_11 r1_8 b4_11 r5_9 b2_11 b6_11 b1_10 r3_7
                              · exact b910_654 G b0_2 b4_6 r8_10 r1_5 r3_9 b0_11 r3_5 b7_11 r1_8 b4_11 r5_9 b2_11 b6_11 b1_10 b3_7
                      · rcases e31 G with r3_7|b3_7
                        · exact b910_655 G b0_2 b4_6 r8_10 r1_5 r3_9 b0_11 r3_5 b7_11 r1_8 b4_11 b5_9 r3_7
                        · exact b910_656 G b0_2 b4_6 r8_10 r1_5 r3_9 b0_11 r3_5 b7_11 r1_8 b4_11 b5_9 b3_7
                  · rcases e39 G with r4_9|b4_9
                    · rcases e21 G with r2_5|b2_5
                      · rcases e34 G with r3_10|b3_10
                        · exact b910_657 G b0_2 b4_6 r8_10 r1_5 r3_9 b0_11 r3_5 b7_11 b1_8 r4_9 r2_5 r3_10
                        · exact b910_658 G b0_2 b4_6 r8_10 r1_5 r3_9 b0_11 r3_5 b7_11 b1_8 r4_9 r2_5 b3_10
                      · exact b910_659 G b0_2 b4_6 r8_10 r1_5 r3_9 b0_11 r3_5 b7_11 b1_8 r4_9 b2_5
                    · exact b910_660 G b0_2 b4_6 r8_10 r1_5 r3_9 b0_11 r3_5 b7_11 b1_8 b4_9
              · rcases e15 G with r1_7|b1_7
                · rcases e54 G with r7_10|b7_10
                  · rcases e20 G with r2_4|b2_4
                    · exact Or.inl (fast9 9240892888080 1 5 4 2 3 9 8 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_9 (r9_8 G) r8_10 (r10_7 G r7_10) (r7_1 G r1_7))
                    · rcases e16 G with r1_8|b1_8
                      · rcases e58 G with r9_10|b9_10
                        · rcases e22 G with r2_6|b2_6
                          · exact b910_661 G b0_2 b4_6 r8_10 r1_5 r3_9 b0_11 b3_5 r1_7 r7_10 b2_4 r1_8 r9_10 r2_6
                          · rcases e41 G with r4_11|b4_11
                            · exact b910_662 G b0_2 b4_6 r8_10 r1_5 r3_9 b0_11 b3_5 r1_7 r7_10 b2_4 r1_8 r9_10 b2_6 r4_11
                            · exact b910_663 G b0_2 b4_6 r8_10 r1_5 r3_9 b0_11 b3_5 r1_7 r7_10 b2_4 r1_8 r9_10 b2_6 b4_11
                        · exact b910_664 G b0_2 b4_6 r8_10 r1_5 r3_9 b0_11 b3_5 r1_7 r7_10 b2_4 r1_8 b9_10
                      · exact b910_665 G b0_2 b4_6 r8_10 r1_5 r3_9 b0_11 b3_5 r1_7 r7_10 b2_4 b1_8
                  · exact b910_666 G b0_2 b4_6 r8_10 r1_5 r3_9 b0_11 b3_5 r1_7 b7_10
                · exact b910_667 G b0_2 b4_6 r8_10 r1_5 r3_9 b0_11 b3_5 b1_7
          · rcases e55 G with r7_11|b7_11
            · rcases e15 G with r1_7|b1_7
              · rcases e39 G with r4_9|b4_9
                · exact b910_668 G b0_2 b4_6 r8_10 r1_5 b3_9 r7_11 r1_7 r4_9
                · rcases e46 G with r5_10|b5_10
                  · rcases e7 G with r0_9|b0_9
                    · exact b910_669 G b0_2 b4_6 r8_10 r1_5 b3_9 r7_11 r1_7 b4_9 r5_10 r0_9
                    · rcases e19 G with r1_11|b1_11
                      · rcases e49 G with r6_9|b6_9
                        · exact b910_670 G b0_2 b4_6 r8_10 r1_5 b3_9 r7_11 r1_7 b4_9 r5_10 b0_9 r1_11 r6_9
                        · rcases e25 G with r2_9|b2_9
                          · exact b910_671 G b0_2 b4_6 r8_10 r1_5 b3_9 r7_11 r1_7 b4_9 r5_10 b0_9 r1_11 b6_9 r2_9
                          · rcases e44 G with r5_8|b5_8
                            · rcases e30 G with r3_6|b3_6
                              · exact b910_672 G b0_2 b4_6 r8_10 r1_5 b3_9 r7_11 r1_7 b4_9 r5_10 b0_9 r1_11 b6_9 b2_9 r5_8 r3_6
                              · rcases e41 G with r4_11|b4_11
                                · rcases e22 G with r2_6|b2_6
                                  · exact b910_673 G b0_2 b4_6 r8_10 r1_5 b3_9 r7_11 r1_7 b4_9 r5_10 b0_9 r1_11 b6_9 b2_9 r5_8 b3_6 r4_11 r2_6
                                  · exact b910_674 G b0_2 b4_6 r8_10 r1_5 b3_9 r7_11 r1_7 b4_9 r5_10 b0_9 r1_11 b6_9 b2_9 r5_8 b3_6 r4_11 b2_6
                                · rcases e18 G with r1_10|b1_10
                                  · rcases e34 G with r3_10|b3_10
                                    · exact b910_675 G b0_2 b4_6 r8_10 r1_5 b3_9 r7_11 r1_7 b4_9 r5_10 b0_9 r1_11 b6_9 b2_9 r5_8 b3_6 b4_11 r1_10 r3_10
                                    · exact b910_676 G b0_2 b4_6 r8_10 r1_5 b3_9 r7_11 r1_7 b4_9 r5_10 b0_9 r1_11 b6_9 b2_9 r5_8 b3_6 b4_11 r1_10 b3_10
                                  · rcases e53 G with r7_9|b7_9
                                    · rcases e32 G with r3_8|b3_8
                                      · rcases e42 G with r5_6|b5_6
                                        · rcases e21 G with r2_5|b2_5
                                          · exact Or.inl (fast9 167156423615760 1 7 6 5 2 3 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_7 (r7_6 G) (r6_5 G r5_6) (r5_2 G r2_5) (r2_3 G) r3_8 r8_10 (r10_11 G) (r11_1 G r1_11))
                                          · exact Or.inr (fast10 74354631477025 0 1 10 11 4 5 2 3 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_6 b6_9 (b9_0 G b0_9))
                                        · exact Or.inr (fast10 74354597923105 0 1 10 11 4 5 6 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_6 (b6_3 G b3_6) (b3_2 G) b2_9 (b9_0 G b0_9))
                                      · exact Or.inr (fast10 74182776166945 0 1 10 11 4 6 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_4 G b4_11) b4_6 b6_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                                    · exact Or.inr (fast10 74219014953505 0 1 10 11 4 6 7 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_4 G b4_11) b4_6 (b6_7 G) b7_9 (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                            · rcases e31 G with r3_7|b3_7
                              · exact b910_677 G b0_2 b4_6 r8_10 r1_5 b3_9 r7_11 r1_7 b4_9 r5_10 b0_9 r1_11 b6_9 b2_9 b5_8 r3_7
                              · exact b910_678 G b0_2 b4_6 r8_10 r1_5 b3_9 r7_11 r1_7 b4_9 r5_10 b0_9 r1_11 b6_9 b2_9 b5_8 b3_7
                      · rcases e31 G with r3_7|b3_7
                        · exact b910_679 G b0_2 b4_6 r8_10 r1_5 b3_9 r7_11 r1_7 b4_9 r5_10 b0_9 b1_11 r3_7
                        · exact b910_680 G b0_2 b4_6 r8_10 r1_5 b3_9 r7_11 r1_7 b4_9 r5_10 b0_9 b1_11 b3_7
                  · rcases e9 G with r0_11|b0_11
                    · rcases e14 G with r1_6|b1_6
                      · rcases e52 G with r7_8|b7_8
                        · exact b910_681 G b0_2 b4_6 r8_10 r1_5 b3_9 r7_11 r1_7 b4_9 b5_10 r0_11 r1_6 r7_8
                        · exact b910_682 G b0_2 b4_6 r8_10 r1_5 b3_9 r7_11 r1_7 b4_9 b5_10 r0_11 r1_6 b7_8
                      · exact b910_683 G b0_2 b4_6 r8_10 r1_5 b3_9 r7_11 r1_7 b4_9 b5_10 r0_11 b1_6
                    · exact b910_684 G b0_2 b4_6 r8_10 r1_5 b3_9 r7_11 r1_7 b4_9 b5_10 b0_11
              · rcases e44 G with r5_8|b5_8
                · rcases e59 G with r9_11|b9_11
                  · rcases e46 G with r5_10|b5_10
                    · rcases e4 G with r0_6|b0_6
                      · exact Or.inl (fast9 127979442143265 0 1 5 10 8 9 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_10 (r10_8 G r8_10) (r8_9 G) r9_11 (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
                      · rcases e1 G with r0_3|b0_3
                        · exact b910_685 G b0_2 b4_6 r8_10 r1_5 b3_9 r7_11 b1_7 r5_8 r9_11 r5_10 b0_6 r0_3
                        · rcases e21 G with r2_5|b2_5
                          · rcases e30 G with r3_6|b3_6
                            · exact Or.inl (fast9 97200538394880 2 3 6 7 11 9 8 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_7 G) r7_11 (r11_9 G r9_11) (r9_8 G) r8_10 (r10_5 G r5_10) (r5_2 G r2_5))
                            · rcases e40 G with r4_10|b4_10
                              · exact b910_686 G b0_2 b4_6 r8_10 r1_5 b3_9 r7_11 b1_7 r5_8 r9_11 r5_10 b0_6 b0_3 r2_5 b3_6 r4_10
                              · exact b910_687 G b0_2 b4_6 r8_10 r1_5 b3_9 r7_11 b1_7 r5_8 r9_11 r5_10 b0_6 b0_3 r2_5 b3_6 b4_10
                          · exact b910_688 G b0_2 b4_6 r8_10 r1_5 b3_9 r7_11 b1_7 r5_8 r9_11 r5_10 b0_6 b0_3 b2_5
                    · exact b910_689 G b0_2 b4_6 r8_10 r1_5 b3_9 r7_11 b1_7 r5_8 r9_11 b5_10
                  · exact b910_690 G b0_2 b4_6 r8_10 r1_5 b3_9 r7_11 b1_7 r5_8 b9_11
                · exact Or.inr (fast10 580699658785 0 1 7 6 4 5 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
            · rcases e9 G with r0_11|b0_11
              · rcases e38 G with r4_8|b4_8
                · rcases e45 G with r5_9|b5_9
                  · rcases e18 G with r1_10|b1_10
                    · rcases e15 G with r1_7|b1_7
                      · exact b910_691 G b0_2 b4_6 r8_10 r1_5 b3_9 b7_11 r0_11 r4_8 r5_9 r1_10 r1_7
                      · exact b910_692 G b0_2 b4_6 r8_10 r1_5 b3_9 b7_11 r0_11 r4_8 r5_9 r1_10 b1_7
                    · exact b910_693 G b0_2 b4_6 r8_10 r1_5 b3_9 b7_11 r0_11 r4_8 r5_9 b1_10
                  · exact b910_694 G b0_2 b4_6 r8_10 r1_5 b3_9 b7_11 r0_11 r4_8 b5_9
                · rcases e43 G with r5_7|b5_7
                  · exact b910_695 G b0_2 b4_6 r8_10 r1_5 b3_9 b7_11 r0_11 b4_8 r5_7
                  · rcases e8 G with r0_10|b0_10
                    · rcases e19 G with r1_11|b1_11
                      · rcases e14 G with r1_6|b1_6
                        · rcases e26 G with r2_10|b2_10
                          · rcases e39 G with r4_9|b4_9
                            · exact b910_696 G b0_2 b4_6 r8_10 r1_5 b3_9 b7_11 r0_11 b4_8 b5_7 r0_10 r1_11 r1_6 r2_10 r4_9
                            · exact b910_697 G b0_2 b4_6 r8_10 r1_5 b3_9 b7_11 r0_11 b4_8 b5_7 r0_10 r1_11 r1_6 r2_10 b4_9
                          · exact b910_698 G b0_2 b4_6 r8_10 r1_5 b3_9 b7_11 r0_11 b4_8 b5_7 r0_10 r1_11 r1_6 b2_10
                        · exact Or.inr (fast10 580950333985 0 1 6 7 5 4 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                      · exact Or.inr (fast10 53357458135585 0 1 11 7 5 4 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_7 G b7_11) (b7_5 G b5_7) (b5_4 G) b4_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                    · exact Or.inr (fast10 169623298650625 0 2 3 9 8 4 5 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_7 b7_11 (b11_10 G) (b10_0 G b0_10))
              · rcases e44 G with r5_8|b5_8
                · rcases e20 G with r2_4|b2_4
                  · rcases e18 G with r1_10|b1_10
                    · rcases e45 G with r5_9|b5_9
                      · rcases e38 G with r4_8|b4_8
                        · exact b910_699 G b0_2 b4_6 r8_10 r1_5 b3_9 b7_11 b0_11 r5_8 r2_4 r1_10 r5_9 r4_8
                        · exact b910_700 G b0_2 b4_6 r8_10 r1_5 b3_9 b7_11 b0_11 r5_8 r2_4 r1_10 r5_9 b4_8
                      · exact b910_701 G b0_2 b4_6 r8_10 r1_5 b3_9 b7_11 b0_11 r5_8 r2_4 r1_10 b5_9
                    · exact b910_702 G b0_2 b4_6 r8_10 r1_5 b3_9 b7_11 b0_11 r5_8 r2_4 b1_10
                  · rcases e16 G with r1_8|b1_8
                    · rcases e54 G with r7_10|b7_10
                      · rcases e42 G with r5_6|b5_6
                        · rcases e17 G with r1_9|b1_9
                          · rcases e48 G with r6_8|b6_8
                            · exact b910_703 G b0_2 b4_6 r8_10 r1_5 b3_9 b7_11 b0_11 r5_8 b2_4 r1_8 r7_10 r5_6 r1_9 r6_8
                            · exact b910_704 G b0_2 b4_6 r8_10 r1_5 b3_9 b7_11 b0_11 r5_8 b2_4 r1_8 r7_10 r5_6 r1_9 b6_8
                          · rcases e8 G with r0_10|b0_10
                            · rcases e32 G with r3_8|b3_8
                              · rcases e21 G with r2_5|b2_5
                                · exact Or.inl (fast9 9910760785185 0 1 8 3 2 5 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_3 G r3_8) (r3_2 G) r2_5 r5_6 (r6_7 G) r7_10 (r10_0 G r0_10))
                                · exact Or.inr (fast10 176130575779105 0 1 9 3 2 5 4 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_3 G b3_9) (b3_2 G) b2_5 (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_0 G b0_11))
                              · exact Or.inr (fast10 176147749361185 0 1 9 8 3 2 4 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_4 b4_6 (b6_7 G) b7_11 (b11_0 G b0_11))
                            · exact Or.inr (fast10 169533214442785 0 1 9 3 2 4 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_3 G b3_9) (b3_2 G) b2_4 b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
                        · exact b910_705 G b0_2 b4_6 r8_10 r1_5 b3_9 b7_11 b0_11 r5_8 b2_4 r1_8 r7_10 b5_6
                      · rcases e17 G with r1_9|b1_9
                        · rcases e45 G with r5_9|b5_9
                          · rcases e6 G with r0_8|b0_8
                            · rcases e42 G with r5_6|b5_6
                              · exact b910_706 G b0_2 b4_6 r8_10 r1_5 b3_9 b7_11 b0_11 r5_8 b2_4 r1_8 b7_10 r1_9 r5_9 r0_8 r5_6
                              · exact b910_707 G b0_2 b4_6 r8_10 r1_5 b3_9 b7_11 b0_11 r5_8 b2_4 r1_8 b7_10 r1_9 r5_9 r0_8 b5_6
                            · exact Or.inr (fast10 186034478793985 0 8 9 3 2 4 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_4 b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
                          · exact Or.inr (fast10 186094613574145 0 2 3 9 5 4 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_9 (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
                        · exact Or.inr (fast10 186025888859425 0 1 9 3 2 4 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_3 G b3_9) (b3_2 G) b2_4 b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
                    · exact Or.inr (fast10 176212173870625 0 1 8 9 3 2 4 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_4 b4_6 (b6_7 G) b7_11 (b11_0 G b0_11))
                · exact Or.inr (fast10 176220770087425 0 2 3 9 8 5 4 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_0 G b0_11))
        · rcases e31 G with r3_7|b3_7
          · rcases e33 G with r3_9|b3_9
            · rcases e55 G with r7_11|b7_11
              · rcases e35 G with r3_11|b3_11
                · rcases e42 G with r5_6|b5_6
                  · rcases e39 G with r4_9|b4_9
                    · exact Or.inl (fast9 167568740782080 3 7 6 5 4 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_7 (r7_6 G) (r6_5 G r5_6) (r5_4 G) r4_9 (r9_8 G) r8_10 (r10_11 G) (r11_3 G r3_11))
                    · rcases e40 G with r4_10|b4_10
                      · exact Or.inl (fast9 162880316313600 3 9 8 10 4 5 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_9 (r9_8 G) r8_10 (r10_4 G r4_10) (r4_5 G) r5_6 (r6_7 G) r7_11 (r11_3 G r3_11))
                      · rcases e32 G with r3_8|b3_8
                        · rcases e20 G with r2_4|b2_4
                          · exact Or.inl (fast9 92373598675200 2 3 8 10 11 7 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 r8_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_5 G r5_6) (r5_4 G) (r4_2 G r2_4))
                          · rcases e2 G with r0_4|b0_4
                            · exact b910_708 G b0_2 b4_6 r8_10 b1_5 r3_7 r3_9 r7_11 r3_11 r5_6 b4_9 b4_10 r3_8 b2_4 r0_4
                            · rcases e12 G with r1_4|b1_4
                              · exact b910_709 G b0_2 b4_6 r8_10 b1_5 r3_7 r3_9 r7_11 r3_11 r5_6 b4_9 b4_10 r3_8 b2_4 b0_4 r1_4
                              · rcases e59 G with r9_11|b9_11
                                · exact b910_710 G b0_2 b4_6 r8_10 b1_5 r3_7 r3_9 r7_11 r3_11 r5_6 b4_9 b4_10 r3_8 b2_4 b0_4 b1_4 r9_11
                                · exact b910_711 G b0_2 b4_6 r8_10 b1_5 r3_7 r3_9 r7_11 r3_11 r5_6 b4_9 b4_10 r3_8 b2_4 b0_4 b1_4 b9_11
                        · exact b910_712 G b0_2 b4_6 r8_10 b1_5 r3_7 r3_9 r7_11 r3_11 r5_6 b4_9 b4_10 b3_8
                  · rcases e53 G with r7_9|b7_9
                    · rcases e10 G with r1_2|b1_2
                      · rcases e4 G with r0_6|b0_6
                        · rcases e12 G with r1_4|b1_4
                          · rcases e44 G with r5_8|b5_8
                            · exact Or.inl (fast9 436094595105 0 1 4 5 8 9 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_8 (r8_9 G) (r9_3 G r3_9) r3_7 (r7_6 G) (r6_0 G r0_6))
                            · rcases e46 G with r5_10|b5_10
                              · exact Or.inl (fast9 6006667149345 0 1 4 5 10 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_10 (r10_8 G r8_10) (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_0 G r0_6))
                              · rcases e45 G with r5_9|b5_9
                                · exact Or.inl (fast9 123491202588705 0 1 4 5 9 3 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_9 (r9_3 G r3_9) r3_11 (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
                                · rcases e47 G with r5_11|b5_11
                                  · exact Or.inl (fast9 88444269453345 0 1 4 5 11 3 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_11 (r11_3 G r3_11) r3_9 (r9_7 G r7_9) (r7_6 G) (r6_0 G r0_6))
                                  · rcases e38 G with r4_8|b4_8
                                    · exact Or.inl (fast9 123508378263585 0 1 4 8 9 3 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_8 (r8_9 G) (r9_3 G r3_9) r3_11 (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
                                    · rcases e34 G with r3_10|b3_10
                                      · exact Or.inl (fast9 6006662775585 0 1 2 3 10 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_10 (r10_8 G r8_10) (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_0 G r0_6))
                                      · rcases e17 G with r1_9|b1_9
                                        · exact Or.inl (fast9 111276311212065 0 1 9 8 10 11 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_11 G) (r11_3 G r3_11) r3_7 (r7_6 G) (r6_0 G r0_6))
                                        · exact Or.inr (fast10 132164740291105 0 1 9 8 4 5 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
                          · rcases e24 G with r2_8|b2_8
                            · exact Or.inl (fast9 123508378067745 0 1 2 8 9 3 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_8 (r8_9 G) (r9_3 G r3_9) r3_11 (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
                            · rcases e54 G with r7_10|b7_10
                              · exact Or.inl (fast9 8068247077665 0 1 2 3 9 8 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_9 (r9_8 G) r8_10 (r10_7 G r7_10) (r7_6 G) (r6_0 G r0_6))
                              · rcases e57 G with r8_11|b8_11
                                · exact Or.inl (fast9 123516967994145 0 1 2 3 9 8 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_9 (r9_8 G) r8_11 (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
                                · exact Or.inr (fast10 148474423347745 0 1 4 5 6 7 10 11 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 (b6_7 G) b7_10 (b10_11 G) (b11_8 G b8_11) (b8_2 G b2_8) (b2_0 G b0_2))
                        · exact b910_713 G b0_2 b4_6 r8_10 b1_5 r3_7 r3_9 r7_11 r3_11 b5_6 r7_9 r1_2 b0_6
                      · rcases e14 G with r1_6|b1_6
                        · exact b910_714 G b0_2 b4_6 r8_10 b1_5 r3_7 r3_9 r7_11 r3_11 b5_6 r7_9 b1_2 r1_6
                        · rcases e20 G with r2_4|b2_4
                          · exact b910_715 G b0_2 b4_6 r8_10 b1_5 r3_7 r3_9 r7_11 r3_11 b5_6 r7_9 b1_2 b1_6 r2_4
                          · rcases e7 G with r0_9|b0_9
                            · rcases e12 G with r1_4|b1_4
                              · exact b910_716 G b0_2 b4_6 r8_10 b1_5 r3_7 r3_9 r7_11 r3_11 b5_6 r7_9 b1_2 b1_6 b2_4 r0_9 r1_4
                              · rcases e24 G with r2_8|b2_8
                                · exact b910_717 G b0_2 b4_6 r8_10 b1_5 r3_7 r3_9 r7_11 r3_11 b5_6 r7_9 b1_2 b1_6 b2_4 r0_9 b1_4 r2_8
                                · rcases e50 G with r6_10|b6_10
                                  · exact b910_718 G b0_2 b4_6 r8_10 b1_5 r3_7 r3_9 r7_11 r3_11 b5_6 r7_9 b1_2 b1_6 b2_4 r0_9 b1_4 b2_8 r6_10
                                  · exact b910_719 G b0_2 b4_6 r8_10 b1_5 r3_7 r3_9 r7_11 r3_11 b5_6 r7_9 b1_2 b1_6 b2_4 r0_9 b1_4 b2_8 b6_10
                            · rcases e28 G with r3_4|b3_4
                              · rcases e47 G with r5_11|b5_11
                                · exact b910_720 G b0_2 b4_6 r8_10 b1_5 r3_7 r3_9 r7_11 r3_11 b5_6 r7_9 b1_2 b1_6 b2_4 b0_9 r3_4 r5_11
                                · rcases e48 G with r6_8|b6_8
                                  · exact b910_721 G b0_2 b4_6 r8_10 b1_5 r3_7 r3_9 r7_11 r3_11 b5_6 r7_9 b1_2 b1_6 b2_4 b0_9 r3_4 b5_11 r6_8
                                  · exact b910_722 G b0_2 b4_6 r8_10 b1_5 r3_7 r3_9 r7_11 r3_11 b5_6 r7_9 b1_2 b1_6 b2_4 b0_9 r3_4 b5_11 b6_8
                              · exact b910_723 G b0_2 b4_6 r8_10 b1_5 r3_7 r3_9 r7_11 r3_11 b5_6 r7_9 b1_2 b1_6 b2_4 b0_9 b3_4
                    · rcases e26 G with r2_10|b2_10
                      · rcases e6 G with r0_8|b0_8
                        · exact b910_724 G b0_2 b4_6 r8_10 b1_5 r3_7 r3_9 r7_11 r3_11 b5_6 b7_9 r2_10 r0_8
                        · exact b910_725 G b0_2 b4_6 r8_10 b1_5 r3_7 r3_9 r7_11 r3_11 b5_6 b7_9 r2_10 b0_8
                      · exact b910_726 G b0_2 b4_6 r8_10 b1_5 r3_7 r3_9 r7_11 r3_11 b5_6 b7_9 b2_10
                · rcases e54 G with r7_10|b7_10
                  · rcases e59 G with r9_11|b9_11
                    · rcases e10 G with r1_2|b1_2
                      · exact b910_727 G b0_2 b4_6 r8_10 b1_5 r3_7 r3_9 r7_11 b3_11 r7_10 r9_11 r1_2
                      · rcases e46 G with r5_10|b5_10
                        · rcases e20 G with r2_4|b2_4
                          · exact Or.inl (fast9 78435507052800 2 3 7 11 9 8 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 r7_11 (r11_9 G r9_11) (r9_8 G) r8_10 (r10_5 G r5_10) (r5_4 G) (r4_2 G r2_4))
                          · rcases e5 G with r0_7|b0_7
                            · rcases e12 G with r1_4|b1_4
                              · exact Or.inl (fast9 6006784622625 0 1 4 5 10 8 9 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_10 (r10_8 G r8_10) (r8_9 G) (r9_3 G r3_9) r3_7 (r7_0 G r0_7))
                              · rcases e2 G with r0_4|b0_4
                                · exact b910_728 G b0_2 b4_6 r8_10 b1_5 r3_7 r3_9 r7_11 b3_11 r7_10 r9_11 b1_2 r5_10 b2_4 r0_7 b1_4 r0_4
                                · rcases e50 G with r6_10|b6_10
                                  · rcases e16 G with r1_8|b1_8
                                    · exact b910_729 G b0_2 b4_6 r8_10 b1_5 r3_7 r3_9 r7_11 b3_11 r7_10 r9_11 b1_2 r5_10 b2_4 r0_7 b1_4 b0_4 r6_10 r1_8
                                    · exact b910_730 G b0_2 b4_6 r8_10 b1_5 r3_7 r3_9 r7_11 b3_11 r7_10 r9_11 b1_2 r5_10 b2_4 r0_7 b1_4 b0_4 r6_10 b1_8
                                  · rcases e16 G with r1_8|b1_8
                                    · rcases e43 G with r5_7|b5_7
                                      · rcases e39 G with r4_9|b4_9
                                        · exact Or.inl (fast9 148724255096865 0 1 8 9 4 5 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) r5_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
                                        · rcases e48 G with r6_8|b6_8
                                          · rcases e21 G with r2_5|b2_5
                                            · exact Or.inl (fast9 9086279112225 0 1 8 9 3 2 5 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_5 r5_10 (r10_7 G r7_10) (r7_0 G r0_7))
                                            · rcases e28 G with r3_4|b3_4
                                              · exact Or.inl (fast9 9086279503905 0 1 8 9 3 4 5 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_3 G r3_9) r3_4 (r4_5 G) r5_10 (r10_7 G r7_10) (r7_0 G r0_7))
                                              · rcases e37 G with r4_7|b4_7
                                                · exact Or.inl (fast9 94848186581025 0 1 8 9 11 10 5 4 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) r9_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) r4_7 (r7_0 G r0_7))
                                                · exact Or.inr (fast10 113252251620385 0 1 5 2 3 11 10 6 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_2 G b2_5) (b2_3 G) b3_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_4 G b4_7) (b4_0 G b0_4))
                                          · exact Or.inr (fast10 95210953130785 0 1 2 3 11 10 6 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_11 (b11_10 G) (b10_6 G b6_10) b6_8 (b8_9 G) (b9_4 G b4_9) (b4_0 G b0_4))
                                      · exact Or.inr (fast10 94560275022625 0 1 2 3 11 10 6 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_5 G b5_7) (b5_4 G) (b4_0 G b0_4))
                                    · rcases e39 G with r4_9|b4_9
                                      · rcases e44 G with r5_8|b5_8
                                        · rcases e49 G with r6_9|b6_9
                                          · rcases e24 G with r2_8|b2_8
                                            · exact Or.inl (fast9 9179225268480 2 3 7 6 9 4 5 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) r6_9 (r9_4 G r4_9) (r4_5 G) r5_10 (r10_8 G r8_10) (r8_2 G r2_8))
                                            · rcases e37 G with r4_7|b4_7
                                              · rcases e27 G with r2_11|b2_11
                                                · exact Or.inl (fast9 165507375571200 2 3 7 4 5 10 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_4 G r4_7) (r4_5 G) r5_10 (r10_8 G r8_10) (r8_9 G) r9_11 (r11_2 G r2_11))
                                                · rcases e17 G with r1_9|b1_9
                                                  · exact Or.inl (fast9 148668419407905 0 1 9 4 5 8 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_4 G r4_9) (r4_5 G) r5_8 r8_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
                                                  · exact Or.inr (fast10 132164885308705 0 1 9 8 2 3 11 10 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_11 (b11_10 G) (b10_6 G b6_10) (b6_4 G b4_6) (b4_0 G b0_4))
                                              · exact Or.inr (fast10 148435516037665 0 1 5 4 7 6 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_7 (b7_6 G) b6_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                                          · exact Or.inr (fast10 130030219462945 0 1 8 9 6 10 11 3 2 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_6 G b6_9) b6_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_4 (b4_0 G b0_4))
                                        · exact Or.inr (fast10 148447059876385 0 1 8 5 4 6 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_5 G b5_8) (b5_4 G) b4_6 b6_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                                      · exact Or.inr (fast10 148721933589025 0 1 8 9 4 6 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_4 G b4_9) b4_6 b6_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                            · exact b910_731 G b0_2 b4_6 r8_10 b1_5 r3_7 r3_9 r7_11 b3_11 r7_10 r9_11 b1_2 r5_10 b2_4 b0_7
                        · exact b910_732 G b0_2 b4_6 r8_10 b1_5 r3_7 r3_9 r7_11 b3_11 r7_10 r9_11 b1_2 b5_10
                    · rcases e48 G with r6_8|b6_8
                      · rcases e40 G with r4_10|b4_10
                        · exact b910_733 G b0_2 b4_6 r8_10 b1_5 r3_7 r3_9 r7_11 b3_11 r7_10 b9_11 r6_8 r4_10
                        · exact b910_734 G b0_2 b4_6 r8_10 b1_5 r3_7 r3_9 r7_11 b3_11 r7_10 b9_11 r6_8 b4_10
                      · exact Or.inr (fast10 141244381829665 0 1 5 4 6 8 9 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 b6_8 (b8_9 G) b9_11 (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                  · exact Or.inr (fast10 148435767695905 0 1 5 4 6 7 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
              · rcases e34 G with r3_10|b3_10
                · rcases e25 G with r2_9|b2_9
                  · rcases e8 G with r0_10|b0_10
                    · rcases e14 G with r1_6|b1_6
                      · exact Or.inl (fast9 10412124821025 0 1 6 7 3 2 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_9 (r9_8 G) r8_10 (r10_0 G r0_10))
                      · rcases e59 G with r9_11|b9_11
                        · rcases e42 G with r5_6|b5_6
                          · rcases e2 G with r0_4|b0_4
                            · exact Or.inl (fast9 10412413313025 0 4 5 6 7 3 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) r5_6 (r6_7 G) (r7_3 G r3_7) r3_9 (r9_8 G) r8_10 (r10_0 G r0_10))
                            · rcases e38 G with r4_8|b4_8
                              · exact Or.inl (fast9 151140490874880 3 7 6 5 4 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_7 (r7_6 G) (r6_5 G r5_6) (r5_4 G) r4_8 (r8_9 G) r9_11 (r11_10 G) (r10_3 G r3_10))
                              · rcases e32 G with r3_8|b3_8
                                · rcases e12 G with r1_4|b1_4
                                  · exact Or.inl (fast9 9931663306785 0 1 4 5 6 7 3 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_6 (r6_7 G) (r7_3 G r3_7) r3_8 r8_10 (r10_0 G r0_10))
                                  · rcases e3 G with r0_5|b0_5
                                    · exact Or.inl (fast9 10412126918145 0 5 6 7 3 2 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 r5_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_9 (r9_8 G) r8_10 (r10_0 G r0_10))
                                    · rcases e40 G with r4_10|b4_10
                                      · exact Or.inl (fast9 8350294483200 2 3 7 6 5 4 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) (r6_5 G r5_6) (r5_4 G) r4_10 (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9))
                                      · rcases e45 G with r5_9|b5_9
                                        · rcases e11 G with r1_3|b1_3
                                          · exact Or.inl (fast9 10412164657185 0 1 3 7 6 5 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_7 (r7_6 G) (r6_5 G r5_6) r5_9 (r9_8 G) r8_10 (r10_0 G r0_10))
                                          · exact Or.inr (fast10 131943100920385 0 2 3 1 6 7 11 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) (b3_1 G b1_3) b1_6 (b6_7 G) b7_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) (b5_0 G b0_5))
                                        · exact Or.inr (fast10 95211970035745 0 1 6 7 11 10 4 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_10 G) (b10_4 G b4_10) b4_8 (b8_9 G) (b9_5 G b5_9) (b5_0 G b0_5))
                                · rcases e40 G with r4_10|b4_10
                                  · exact Or.inl (fast9 8350294483200 2 3 7 6 5 4 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) (r6_5 G r5_6) (r5_4 G) r4_10 (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9))
                                  · exact Or.inr (fast10 94593484298785 0 1 6 7 11 10 4 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_10 G) (b10_4 G b4_10) b4_8 (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                          · rcases e28 G with r3_4|b3_4
                            · rcases e43 G with r5_7|b5_7
                              · exact b910_735 G b0_2 b4_6 r8_10 b1_5 r3_7 r3_9 b7_11 r3_10 r2_9 r0_10 b1_6 r9_11 b5_6 r3_4 r5_7
                              · exact b910_736 G b0_2 b4_6 r8_10 b1_5 r3_7 r3_9 b7_11 r3_10 r2_9 r0_10 b1_6 r9_11 b5_6 r3_4 b5_7
                            · exact b910_737 G b0_2 b4_6 r8_10 b1_5 r3_7 r3_9 b7_11 r3_10 r2_9 r0_10 b1_6 r9_11 b5_6 b3_4
                        · exact b910_738 G b0_2 b4_6 r8_10 b1_5 r3_7 r3_9 b7_11 r3_10 r2_9 r0_10 b1_6 b9_11
                    · rcases e11 G with r1_3|b1_3
                      · rcases e39 G with r4_9|b4_9
                        · rcases e42 G with r5_6|b5_6
                          · rcases e47 G with r5_11|b5_11
                            · exact Or.inl (fast9 113903410356480 2 3 7 6 5 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) (r6_5 G r5_6) r5_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9))
                            · rcases e52 G with r7_8|b7_8
                              · exact Or.inl (fast9 3935640756480 2 3 10 8 7 6 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_8 G r8_10) (r8_7 G r7_8) (r7_6 G) (r6_5 G r5_6) (r5_4 G) r4_9 (r9_2 G r2_9))
                              · rcases e59 G with r9_11|b9_11
                                · rcases e32 G with r3_8|b3_8
                                  · exact Or.inl (fast9 132392958627840 3 7 6 5 4 9 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_7 (r7_6 G) (r6_5 G r5_6) (r5_4 G) r4_9 r9_11 (r11_10 G) (r10_8 G r8_10) (r8_3 G r3_8))
                                  · exact Or.inr (fast10 169343422247425 0 2 3 8 7 6 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_8 (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_11 (b11_10 G) (b10_0 G b0_10))
                                · exact Or.inr (fast10 169906309169185 0 1 5 4 6 7 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_8 (b8_9 G) b9_11 (b11_10 G) (b10_0 G b0_10))
                          · rcases e24 G with r2_8|b2_8
                            · rcases e3 G with r0_5|b0_5
                              · rcases e9 G with r0_11|b0_11
                                · exact Or.inl (fast9 167430712415745 0 5 4 9 3 2 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) r4_9 (r9_3 G r3_9) (r3_2 G) r2_8 r8_10 (r10_11 G) (r11_0 G r0_11))
                                · rcases e19 G with r1_11|b1_11
                                  · exact Or.inl (fast9 57655650965025 0 1 11 10 3 2 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) r2_9 (r9_4 G r4_9) (r4_5 G) (r5_0 G r0_5))
                                  · rcases e41 G with r4_11|b4_11
                                    · exact Or.inl (fast9 129763856888865 0 1 3 2 8 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_8 r8_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) (r5_0 G r0_5))
                                    · rcases e58 G with r9_10|b9_10
                                      · exact Or.inl (fast9 7099590915105 0 1 3 2 8 10 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_8 r8_10 (r10_9 G r9_10) (r9_4 G r4_9) (r4_5 G) (r5_0 G r0_5))
                                      · rcases e48 G with r6_8|b6_8
                                        · exact Or.inl (fast9 507973742625 0 1 3 7 6 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_7 (r7_6 G) r6_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) (r5_0 G r0_5))
                                        · exact Or.inr (fast10 99610612989985 0 1 5 4 11 7 6 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_7 G b7_11) (b7_6 G) b6_8 (b8_9 G) b9_10 (b10_0 G b0_10))
                              · rcases e51 G with r6_11|b6_11
                                · rcases e43 G with r5_7|b5_7
                                  · exact Or.inl (fast9 74287456723200 2 3 10 11 6 7 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_5 G r5_7) (r5_4 G) r4_9 (r9_2 G r2_9))
                                  · rcases e47 G with r5_11|b5_11
                                    · exact Or.inl (fast9 88550219915520 2 3 7 6 11 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) r6_11 (r11_5 G r5_11) (r5_4 G) r4_9 (r9_8 G) (r8_2 G r2_8))
                                    · rcases e28 G with r3_4|b3_4
                                      · rcases e37 G with r4_7|b4_7
                                        · exact Or.inl (fast9 113903690522880 2 3 4 7 6 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 r4_7 (r7_6 G) r6_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9))
                                        · rcases e17 G with r1_9|b1_9
                                          · rcases e5 G with r0_7|b0_7
                                            · exact Or.inl (fast9 129766397064225 0 1 3 2 8 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_8 r8_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_0 G r0_7))
                                            · rcases e4 G with r0_6|b0_6
                                              · exact Or.inl (fast9 148803587945505 0 1 3 2 9 8 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_9 (r9_8 G) r8_10 (r10_11 G) (r11_6 G r6_11) (r6_0 G r0_6))
                                              · rcases e9 G with r0_11|b0_11
                                                · exact Or.inl (fast9 167361990907425 0 1 9 4 3 2 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_4 G r4_9) (r4_3 G r3_4) (r3_2 G) r2_8 r8_10 (r10_11 G) (r11_0 G r0_11))
                                                · rcases e16 G with r1_8|b1_8
                                                  · exact Or.inl (fast9 74296038815760 1 8 10 11 6 7 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_8 r8_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_9 (r9_1 G r1_9))
                                                  · rcases e53 G with r7_9|b7_9
                                                    · exact Or.inl (fast9 111688594498320 1 3 2 8 10 11 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_8 r8_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) r7_9 (r9_1 G r1_9))
                                                    · exact Or.inr (fast10 169614005174305 0 1 8 9 7 6 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_11 (b11_10 G) (b10_0 G b0_10))
                                          · rcases e38 G with r4_8|b4_8
                                            · exact Or.inl (fast9 95207412998400 2 3 7 6 11 10 8 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) r6_11 (r11_10 G) (r10_8 G r8_10) (r8_4 G r4_8) r4_9 (r9_2 G r2_9))
                                            · exact Or.inr (fast10 169550400520225 0 1 9 8 4 5 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_6 (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
                                      · rcases e10 G with r1_2|b1_2
                                        · exact Or.inl (fast9 111276277666320 1 2 9 8 10 11 6 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 r2_9 (r9_8 G) r8_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_3 G r3_7) (r3_1 G r1_3))
                                        · exact Or.inr (fast10 169327062237985 0 1 2 3 4 5 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 (b4_5 G) b5_6 (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
                                · rcases e53 G with r7_9|b7_9
                                  · exact b910_739 G b0_2 b4_6 r8_10 b1_5 r3_7 r3_9 b7_11 r3_10 r2_9 b0_10 r1_3 r4_9 b5_6 r2_8 b0_5 b6_11 r7_9
                                  · exact b910_740 G b0_2 b4_6 r8_10 b1_5 r3_7 r3_9 b7_11 r3_10 r2_9 b0_10 r1_3 r4_9 b5_6 r2_8 b0_5 b6_11 b7_9
                            · exact b910_741 G b0_2 b4_6 r8_10 b1_5 r3_7 r3_9 b7_11 r3_10 r2_9 b0_10 r1_3 r4_9 b5_6 b2_8
                        · exact b910_742 G b0_2 b4_6 r8_10 b1_5 r3_7 r3_9 b7_11 r3_10 r2_9 b0_10 r1_3 b4_9
                      · exact Or.inr (fast10 169327061250625 0 2 3 1 5 4 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) (b3_1 G b1_3) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
                  · exact b910_743 G b0_2 b4_6 r8_10 b1_5 r3_7 r3_9 b7_11 r3_10 b2_9
                · exact Or.inr (fast10 131943093279265 0 1 5 4 6 7 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
            · rcases e52 G with r7_8|b7_8
              · rcases e51 G with r6_11|b6_11
                · rcases e59 G with r9_11|b9_11
                  · rcases e38 G with r4_8|b4_8
                    · rcases e21 G with r2_5|b2_5
                      · exact Or.inl (fast9 88404194238720 2 3 7 6 11 9 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) r6_11 (r11_9 G r9_11) (r9_8 G) (r8_4 G r4_8) (r4_5 G) (r5_2 G r2_5))
                      · rcases e54 G with r7_10|b7_10
                        · exact b910_744 G b0_2 b4_6 r8_10 b1_5 r3_7 b3_9 r7_8 r6_11 r9_11 r4_8 b2_5 r7_10
                        · exact b910_745 G b0_2 b4_6 r8_10 b1_5 r3_7 b3_9 r7_8 r6_11 r9_11 r4_8 b2_5 b7_10
                    · exact b910_746 G b0_2 b4_6 r8_10 b1_5 r3_7 b3_9 r7_8 r6_11 r9_11 b4_8
                  · rcases e46 G with r5_10|b5_10
                    · rcases e38 G with r4_8|b4_8
                      · exact b910_747 G b0_2 b4_6 r8_10 b1_5 r3_7 b3_9 r7_8 r6_11 b9_11 r5_10 r4_8
                      · rcases e15 G with r1_7|b1_7
                        · exact b910_748 G b0_2 b4_6 r8_10 b1_5 r3_7 b3_9 r7_8 r6_11 b9_11 r5_10 b4_8 r1_7
                        · rcases e26 G with r2_10|b2_10
                          · rcases e4 G with r0_6|b0_6
                            · rcases e35 G with r3_11|b3_11
                              · rcases e12 G with r1_4|b1_4
                                · exact Or.inl (fast9 5499861038625 0 1 4 5 10 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_10 (r10_2 G r2_10) (r2_3 G) r3_7 (r7_6 G) (r6_0 G r0_6))
                                · rcases e44 G with r5_8|b5_8
                                  · rcases e40 G with r4_10|b4_10
                                    · exact Or.inl (fast9 62699349745920 2 3 11 6 7 8 5 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_6 G r6_11) (r6_7 G) r7_8 (r8_5 G r5_8) (r5_4 G) r4_10 (r10_2 G r2_10))
                                    · exact Or.inr (fast10 130293000673825 0 1 7 6 4 10 11 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) b4_10 (b10_11 G) (b11_9 G b9_11) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                                  · exact Or.inr (fast10 580699658785 0 1 7 6 4 5 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                              · exact Or.inr (fast10 141245167278625 0 1 7 6 4 8 9 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) b4_8 (b8_9 G) b9_11 (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                            · exact Or.inr (fast10 298944180865 0 2 3 9 8 4 5 1 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_1 G b1_5) b1_7 (b7_6 G) (b6_0 G b0_6))
                          · exact Or.inr (fast10 151140771891745 0 1 7 6 4 8 9 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) b4_8 (b8_9 G) b9_11 (b11_10 G) (b10_2 G b2_10) (b2_0 G b0_2))
                    · rcases e5 G with r0_7|b0_7
                      · rcases e14 G with r1_6|b1_6
                        · rcases e24 G with r2_8|b2_8
                          · exact Or.inl (fast9 75894538405665 0 1 6 11 10 8 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_11 (r11_10 G) (r10_8 G r8_10) (r8_2 G r2_8) (r2_3 G) r3_7 (r7_0 G r0_7))
                          · rcases e1 G with r0_3|b0_3
                            · rcases e23 G with r2_7|b2_7
                              · exact Or.inl (fast9 75894001539105 0 1 6 11 10 8 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_11 (r11_10 G) (r10_8 G r8_10) (r8_7 G r7_8) (r7_2 G r2_7) (r2_3 G) (r3_0 G r0_3))
                              · rcases e17 G with r1_9|b1_9
                                · exact Or.inl (fast9 111276277665825 0 1 9 8 10 11 6 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_3 G r3_7) (r3_0 G r0_3))
                                · exact Or.inr (fast10 76075017636385 0 1 9 11 10 5 4 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 b9_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_6 (b6_7 G) (b7_2 G b2_7) (b2_0 G b0_2))
                            · rcases e12 G with r1_4|b1_4
                              · rcases e40 G with r4_10|b4_10
                                · rcases e53 G with r7_9|b7_9
                                  · rcases e23 G with r2_7|b2_7
                                    · rcases e25 G with r2_9|b2_9
                                      · exact Or.inl (fast9 4834254358305 0 1 4 10 8 9 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_10 (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_7 (r7_0 G r0_7))
                                      · rcases e48 G with r6_8|b6_8
                                        · exact Or.inl (fast9 92941314097185 0 1 4 10 11 6 8 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_10 (r10_11 G) (r11_6 G r6_11) r6_8 (r8_9 G) (r9_7 G r7_9) (r7_0 G r0_7))
                                        · rcases e19 G with r1_11|b1_11
                                          · rcases e9 G with r0_11|b0_11
                                            · exact Or.inl (fast9 163163526070305 0 1 4 10 8 9 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_10 (r10_8 G r8_10) (r8_9 G) (r9_7 G r7_9) (r7_6 G) r6_11 (r11_0 G r0_11))
                                            · exact Or.inr (fast10 186113927361025 0 2 3 9 8 6 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_9 (b9_8 G) (b8_6 G b6_8) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_11 G) (b11_0 G b0_11))
                                          · exact Or.inr (fast10 57209087502625 0 1 11 10 5 4 6 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_6 b6_8 (b8_2 G b2_8) (b2_3 G) (b3_0 G b0_3))
                                    · exact Or.inr (fast10 654532978465 0 1 5 4 6 7 2 8 9 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) (b7_2 G b2_7) b2_8 (b8_9 G) (b9_3 G b3_9) (b3_0 G b0_3))
                                  · exact Or.inr (fast10 517094025505 0 1 5 4 6 7 9 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) (b3_0 G b0_3))
                                · exact Or.inr (fast10 111566073932065 0 1 5 4 10 11 9 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_2 G b2_8) (b2_3 G) (b3_0 G b0_3))
                              · exact Or.inr (fast10 111566074915105 0 1 4 5 10 11 9 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_2 G b2_8) (b2_3 G) (b3_0 G b0_3))
                        · exact Or.inr (fast10 130292183767585 0 1 6 4 5 10 11 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) b5_10 (b10_11 G) (b11_9 G b9_11) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                      · exact Or.inr (fast10 94835721122305 0 2 3 9 11 10 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_9 b9_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
                · rcases e58 G with r9_10|b9_10
                  · rcases e57 G with r8_11|b8_11
                    · rcases e26 G with r2_10|b2_10
                      · exact b910_749 G b0_2 b4_6 r8_10 b1_5 r3_7 b3_9 r7_8 b6_11 r9_10 r8_11 r2_10
                      · exact b910_750 G b0_2 b4_6 r8_10 b1_5 r3_7 b3_9 r7_8 b6_11 r9_10 r8_11 b2_10
                    · exact Or.inr (fast10 106133024184865 0 1 5 4 6 11 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 b6_11 (b11_8 G b8_11) (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                  · exact Or.inr (fast10 113799540808225 0 1 5 4 6 11 10 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 b6_11 (b11_10 G) (b10_9 G b9_10) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
              · exact Or.inr (fast10 581518531105 0 1 5 4 6 7 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
          · rcases e59 G with r9_11|b9_11
            · rcases e6 G with r0_8|b0_8
              · rcases e40 G with r4_10|b4_10
                · rcases e33 G with r3_9|b3_9
                  · rcases e19 G with r1_11|b1_11
                    · rcases e21 G with r2_5|b2_5
                      · rcases e1 G with r0_3|b0_3
                        · exact Or.inl (fast9 130330787128065 0 3 2 5 4 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_5 (r5_4 G) r4_10 (r10_11 G) (r11_9 G r9_11) (r9_8 G) (r8_0 G r0_8))
                        · rcases e23 G with r2_7|b2_7
                          · rcases e4 G with r0_6|b0_6
                            · exact Or.inl (fast9 57176909743905 0 1 11 10 4 5 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) (r5_2 G r2_5) r2_7 (r7_6 G) (r6_0 G r0_6))
                            · rcases e14 G with r1_6|b1_6
                              · exact Or.inl (fast9 8835878552865 0 1 6 7 2 5 4 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_2 G r2_7) r2_5 (r5_4 G) r4_10 (r10_8 G r8_10) (r8_0 G r0_8))
                              · rcases e48 G with r6_8|b6_8
                                · exact Or.inl (fast9 53092104033825 0 1 11 9 3 2 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_9 G r9_11) (r9_3 G r3_9) (r3_2 G) r2_7 (r7_6 G) r6_8 (r8_0 G r0_8))
                                · rcases e39 G with r4_9|b4_9
                                  · rcases e51 G with r6_11|b6_11
                                    · exact Or.inl (fast9 53366377969185 0 1 11 6 7 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_6 G r6_11) (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_9 (r9_8 G) (r8_0 G r0_8))
                                    · rcases e54 G with r7_10|b7_10
                                      · exact Or.inl (fast9 57764357371425 0 1 11 10 7 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_7 G r7_10) (r7_2 G r2_7) (r2_3 G) r3_9 (r9_8 G) (r8_0 G r0_8))
                                      · exact Or.inr (fast10 113251932477985 0 1 5 4 6 11 10 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 b6_11 (b11_10 G) (b10_7 G b7_10) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
                                  · exact Or.inr (fast10 371635558945 0 1 5 4 9 8 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
                          · rcases e18 G with r1_10|b1_10
                            · exact Or.inl (fast9 3886950938145 0 1 10 4 5 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_4 G r4_10) (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_9 (r9_8 G) (r8_0 G r0_8))
                            · rcases e9 G with r0_11|b0_11
                              · exact Or.inl (fast9 167340522554625 0 8 9 3 2 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_5 (r5_4 G) r4_10 (r10_11 G) (r11_0 G r0_11))
                              · exact Or.inr (fast10 185818630468225 0 2 3 7 6 4 5 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_1 G b1_5) b1_10 (b10_11 G) (b11_0 G b0_11))
                      · rcases e20 G with r2_4|b2_4
                        · exact Or.inl (fast9 57763015521825 0 1 11 10 4 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_4 G r4_10) (r4_2 G r2_4) (r2_3 G) r3_9 (r9_8 G) (r8_0 G r0_8))
                        · rcases e48 G with r6_8|b6_8
                          · exact b910_751 G b0_2 b4_6 r8_10 b1_5 b3_7 r9_11 r0_8 r4_10 r3_9 r1_11 b2_5 b2_4 r6_8
                          · exact b910_752 G b0_2 b4_6 r8_10 b1_5 b3_7 r9_11 r0_8 r4_10 r3_9 r1_11 b2_5 b2_4 b6_8
                    · rcases e46 G with r5_10|b5_10
                      · rcases e8 G with r0_10|b0_10
                        · rcases e10 G with r1_2|b1_2
                          · rcases e44 G with r5_8|b5_8
                            · exact Or.inl (fast9 10264979718945 0 1 2 3 9 8 5 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) r4_10 (r10_0 G r0_10))
                            · rcases e39 G with r4_9|b4_9
                              · exact Or.inl (fast9 9178352861985 0 1 2 3 9 4 5 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_9 (r9_4 G r4_9) (r4_5 G) r5_10 (r10_8 G r8_10) (r8_0 G r0_8))
                              · exact Or.inr (fast10 363045755425 0 1 5 8 9 4 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_8 (b8_9 G) (b9_4 G b4_9) b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
                          · rcases e44 G with r5_8|b5_8
                            · exact b910_753 G b0_2 b4_6 r8_10 b1_5 b3_7 r9_11 r0_8 r4_10 r3_9 b1_11 r5_10 r0_10 b1_2 r5_8
                            · exact b910_754 G b0_2 b4_6 r8_10 b1_5 b3_7 r9_11 r0_8 r4_10 r3_9 b1_11 r5_10 r0_10 b1_2 b5_8
                        · exact Or.inr (fast10 169325956051585 0 2 3 7 6 4 5 1 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_1 G b1_5) b1_11 (b11_10 G) (b10_0 G b0_10))
                      · exact Or.inr (fast10 57176875244065 0 1 11 10 5 4 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
                  · rcases e52 G with r7_8|b7_8
                    · rcases e18 G with r1_10|b1_10
                      · rcases e24 G with r2_8|b2_8
                        · rcases e42 G with r5_6|b5_6
                          · rcases e30 G with r3_6|b3_6
                            · exact Or.inl (fast9 3337295788065 0 1 10 4 5 6 3 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_4 G r4_10) (r4_5 G) r5_6 (r6_3 G r3_6) (r3_2 G) r2_8 (r8_0 G r0_8))
                            · rcases e19 G with r1_11|b1_11
                              · exact Or.inl (fast9 57215530893345 0 1 11 10 4 5 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) r5_6 (r6_7 G) r7_8 (r8_0 G r0_8))
                              · rcases e46 G with r5_10|b5_10
                                · rcases e23 G with r2_7|b2_7
                                  · exact Or.inl (fast9 3339174807585 0 1 10 4 5 6 7 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_4 G r4_10) (r4_5 G) r5_6 (r6_7 G) (r7_2 G r2_7) r2_8 (r8_0 G r0_8))
                                  · rcases e38 G with r4_8|b4_8
                                    · rcases e5 G with r0_7|b0_7
                                      · exact Or.inl (fast9 130331374321665 0 7 6 5 4 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_6 G) (r6_5 G r5_6) (r5_4 G) r4_10 (r10_11 G) (r11_9 G r9_11) (r9_8 G) (r8_0 G r0_8))
                                      · rcases e34 G with r3_10|b3_10
                                        · rcases e15 G with r1_7|b1_7
                                          · exact Or.inl (fast9 6636602161185 0 1 7 6 5 10 3 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_5 G r5_6) r5_10 (r10_3 G r3_10) (r3_2 G) r2_8 (r8_0 G r0_8))
                                          · rcases e41 G with r4_11|b4_11
                                            · exact Or.inl (fast9 73708205309985 0 1 10 11 4 5 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) r5_6 (r6_7 G) r7_8 (r8_0 G r0_8))
                                            · rcases e45 G with r5_9|b5_9
                                              · exact Or.inl (fast9 74051802365985 0 1 10 11 9 5 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_9 G r9_11) (r9_5 G r5_9) r5_6 (r6_7 G) r7_8 (r8_0 G r0_8))
                                              · rcases e27 G with r2_11|b2_11
                                                · exact Or.inl (fast9 162209728569600 2 3 10 5 6 7 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_5 G r5_10) r5_6 (r6_7 G) r7_8 (r8_9 G) r9_11 (r11_2 G r2_11))
                                                · exact Or.inr (fast10 53191718229025 0 1 11 2 3 9 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_2 G b2_11) (b2_3 G) b3_9 (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
                                        · exact Or.inr (fast10 92361819959905 0 2 3 10 11 1 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_10 (b10_11 G) (b11_1 G b1_11) b1_5 (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
                                    · exact Or.inr (fast10 436345272865 0 1 5 4 8 9 3 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_9 G) (b9_3 G b3_9) b3_6 (b6_7 G) (b7_2 G b2_7) (b2_0 G b0_2))
                                · exact Or.inr (fast10 57176875244065 0 1 11 10 5 4 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
                          · rcases e55 G with r7_11|b7_11
                            · exact b910_755 G b0_2 b4_6 r8_10 b1_5 b3_7 r9_11 r0_8 r4_10 b3_9 r7_8 r1_10 r2_8 b5_6 r7_11
                            · rcases e34 G with r3_10|b3_10
                              · rcases e50 G with r6_10|b6_10
                                · rcases e38 G with r4_8|b4_8
                                  · rcases e3 G with r0_5|b0_5
                                    · rcases e37 G with r4_7|b4_7
                                      · exact Or.inl (fast9 3326193714465 0 1 10 3 2 8 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_3 G r3_10) (r3_2 G) r2_8 (r8_7 G r7_8) (r7_4 G r4_7) (r4_5 G) (r5_0 G r0_5))
                                      · rcases e39 G with r4_9|b4_9
                                        · exact Or.inl (fast9 3805351003425 0 1 10 3 2 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_3 G r3_10) (r3_2 G) r2_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) (r5_0 G r0_5))
                                        · rcases e19 G with r1_11|b1_11
                                          · exact Or.inl (fast9 57204679398945 0 1 11 10 3 2 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) r2_8 (r8_4 G r4_8) (r4_5 G) (r5_0 G r0_5))
                                          · exact Or.inr (fast10 53327478364705 0 1 11 7 6 5 4 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_7 G b7_11) (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_9 (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                                    · rcases e43 G with r5_7|b5_7
                                      · rcases e57 G with r8_11|b8_11
                                        · rcases e14 G with r1_6|b1_6
                                          · exact Or.inl (fast9 148473854165025 0 1 6 7 5 4 10 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_5 G r5_7) (r5_4 G) r4_10 (r10_11 G) (r11_8 G r8_11) (r8_0 G r0_8))
                                          · rcases e20 G with r2_4|b2_4
                                            · exact Or.inl (fast9 3339344823585 0 1 10 3 2 4 5 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_3 G r3_10) (r3_2 G) r2_4 (r4_5 G) r5_7 r7_8 (r8_0 G r0_8))
                                            · rcases e16 G with r1_8|b1_8
                                              · rcases e4 G with r0_6|b0_6
                                                · exact Or.inl (fast9 75881493430305 0 1 8 11 10 4 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) r5_7 (r7_6 G) (r6_0 G r0_6))
                                                · rcases e2 G with r0_4|b0_4
                                                  · exact Or.inl (fast9 75881175908385 0 1 8 11 10 6 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_5 G r5_7) (r5_4 G) (r4_0 G r0_4))
                                                  · rcases e58 G with r9_10|b9_10
                                                    · rcases e22 G with r2_6|b2_6
                                                      · exact Or.inl (fast9 3338923149345 0 1 10 4 5 7 6 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_4 G r4_10) (r4_5 G) r5_7 (r7_6 G) (r6_2 G r2_6) r2_8 (r8_0 G r0_8))
                                                      · rcases e8 G with r0_10|b0_10
                                                        · rcases e30 G with r3_6|b3_6
                                                          · exact Or.inl (fast9 9910223142945 0 1 8 4 5 7 6 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_4 G r4_8) (r4_5 G) r5_7 (r7_6 G) (r6_3 G r3_6) r3_10 (r10_0 G r0_10))
                                                          · rcases e49 G with r6_9|b6_9
                                                            · exact Or.inl (fast9 10459978924065 0 1 8 4 5 7 6 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_4 G r4_8) (r4_5 G) r5_7 (r7_6 G) r6_9 r9_10 (r10_0 G r0_10))
                                                            · rcases e19 G with r1_11|b1_11
                                                              · exact Or.inl (fast9 62691362537505 0 1 11 8 4 5 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_8 G r8_11) (r8_4 G r4_8) (r4_5 G) r5_7 (r7_6 G) r6_10 (r10_0 G r0_10))
                                                              · exact Or.inr (fast10 53190043727905 0 1 11 7 6 9 3 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_7 G b7_11) (b7_6 G) b6_9 (b9_3 G b3_9) (b3_2 G) b2_4 (b4_5 G) (b5_0 G b0_5))
                                                        · exact Or.inr (fast10 169327025485345 0 1 5 4 6 2 3 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_2 G b2_6) (b2_3 G) b3_7 b7_11 (b11_10 G) (b10_0 G b0_10))
                                                    · exact Or.inr (fast10 113800865946145 0 1 5 6 7 11 10 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_6 (b6_7 G) b7_11 (b11_10 G) (b10_9 G b9_10) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                                              · exact Or.inr (fast10 289499863585 0 1 8 9 3 7 6 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_3 G b3_9) b3_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) (b4_2 G b2_4) (b2_0 G b0_2))
                                        · exact Or.inr (fast10 106134349322785 0 1 5 6 7 11 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_6 (b6_7 G) b7_11 (b11_8 G b8_11) (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                                      · rcases e12 G with r1_4|b1_4
                                        · rcases e29 G with r3_5|b3_5
                                          · exact Or.inl (fast9 6637993807905 0 1 4 5 3 10 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) r3_10 (r10_6 G r6_10) (r6_7 G) r7_8 (r8_0 G r0_8))
                                          · rcases e47 G with r5_11|b5_11
                                            · exact Or.inl (fast9 94596659116065 0 1 4 5 11 10 3 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) r2_8 (r8_0 G r0_8))
                                            · rcases e21 G with r2_5|b2_5
                                              · rcases e16 G with r1_8|b1_8
                                                · exact Or.inl (fast9 6637992694800 1 4 5 2 3 10 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_10 (r10_6 G r6_10) (r6_7 G) r7_8 (r8_1 G r1_8))
                                                · rcases e39 G with r4_9|b4_9
                                                  · exact Or.inl (fast9 94871532828705 0 1 4 9 11 10 3 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_9 r9_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) r2_8 (r8_0 G r0_8))
                                                  · exact Or.inr (fast10 290034391585 0 1 8 9 4 5 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
                                              · rcases e17 G with r1_9|b1_9
                                                · rcases e5 G with r0_7|b0_7
                                                  · exact Or.inl (fast9 7716311622945 0 1 4 8 2 3 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_8 (r8_2 G r2_8) (r2_3 G) r3_10 (r10_6 G r6_10) (r6_7 G) (r7_0 G r0_7))
                                                  · rcases e20 G with r2_4|b2_4
                                                    · exact Or.inl (fast9 6637989614625 0 1 4 2 3 10 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) (r2_3 G) r3_10 (r10_6 G r6_10) (r6_7 G) r7_8 (r8_0 G r0_8))
                                                    · rcases e16 G with r1_8|b1_8
                                                      · rcases e44 G with r5_8|b5_8
                                                        · exact Or.inl (fast9 149069728212240 1 4 5 8 2 3 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) r5_8 (r8_2 G r2_8) (r2_3 G) r3_10 (r10_11 G) (r11_9 G r9_11) (r9_1 G r1_9))
                                                        · exact Or.inr (fast10 363616298785 0 1 5 8 9 3 2 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_4 b4_6 (b6_7 G) (b7_0 G b0_7))
                                                      · exact Or.inr (fast10 290607027745 0 1 8 9 3 2 4 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_4 (b4_5 G) b5_6 (b6_7 G) (b7_0 G b0_7))
                                                · rcases e9 G with r0_11|b0_11
                                                  · exact Or.inl (fast9 163307541714465 0 1 4 10 3 2 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_10 (r10_3 G r3_10) (r3_2 G) r2_8 (r8_9 G) r9_11 (r11_0 G r0_11))
                                                  · exact Or.inr (fast10 176130575779105 0 1 9 3 2 5 4 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_3 G b3_9) (b3_2 G) b2_5 (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_0 G b0_11))
                                        · rcases e44 G with r5_8|b5_8
                                          · rcases e10 G with r1_2|b1_2
                                            · rcases e30 G with r3_6|b3_6
                                              · exact Or.inl (fast9 6635817222945 0 1 2 3 6 10 4 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_6 r6_10 (r10_4 G r4_10) (r4_5 G) r5_8 (r8_0 G r0_8))
                                              · rcases e7 G with r0_9|b0_9
                                                · exact Or.inl (fast9 6150400918305 0 1 2 3 10 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_10 (r10_4 G r4_10) (r4_5 G) r5_8 (r8_9 G) (r9_0 G r0_9))
                                                · rcases e27 G with r2_11|b2_11
                                                  · rcases e46 G with r5_10|b5_10
                                                    · rcases e5 G with r0_7|b0_7
                                                      · exact Or.inl (fast9 5534341546785 0 1 2 3 10 4 5 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_10 (r10_4 G r4_10) (r4_5 G) r5_8 (r8_7 G r7_8) (r7_0 G r0_7))
                                                      · rcases e28 G with r3_4|b3_4
                                                        · exact Or.inl (fast9 6637989741345 0 1 2 3 4 10 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_4 r4_10 (r10_6 G r6_10) (r6_7 G) r7_8 (r8_0 G r0_8))
                                                        · rcases e26 G with r2_10|b2_10
                                                          · rcases e2 G with r0_4|b0_4
                                                            · exact Or.inl (fast9 5533898195745 0 1 2 3 10 6 7 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_10 (r10_6 G r6_10) (r6_7 G) r7_8 (r8_4 G r4_8) (r4_0 G r0_4))
                                                            · rcases e29 G with r3_5|b3_5
                                                              · exact Or.inl (fast9 6637994656545 0 1 2 3 5 10 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 r5_10 (r10_6 G r6_10) (r6_7 G) r7_8 (r8_0 G r0_8))
                                                              · rcases e8 G with r0_10|b0_10
                                                                · exact Or.inl (fast9 80633724863265 0 1 2 11 9 8 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_11 (r11_9 G r9_11) (r9_8 G) (r8_4 G r4_8) (r4_5 G) r5_10 (r10_0 G r0_10))
                                                                · rcases e25 G with r2_9|b2_9
                                                                  · exact Or.inl (fast9 94871541449505 0 1 2 9 11 10 4 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_9 r9_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) r5_8 (r8_0 G r0_8))
                                                                  · exact Or.inr (fast10 169464501191425 0 9 2 3 4 5 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_9 (b9_2 G b2_9) (b2_3 G) b3_4 (b4_5 G) b5_6 (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
                                                          · exact Or.inr (fast10 129744681256225 0 1 4 3 2 10 11 7 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_3 G b3_4) (b3_2 G) b2_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_5 G b5_6) (b5_0 G b0_5))
                                                    · exact Or.inr (fast10 111052692101665 0 1 4 5 10 11 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
                                                  · exact Or.inr (fast10 123834196006945 0 1 4 5 6 7 11 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 (b6_7 G) b7_11 (b11_2 G b2_11) (b2_3 G) b3_9 (b9_0 G b0_9))
                                            · rcases e57 G with r8_11|b8_11
                                              · exact b910_756 G b0_2 b4_6 r8_10 b1_5 b3_7 r9_11 r0_8 r4_10 b3_9 r7_8 r1_10 r2_8 b5_6 b7_11 r3_10 r6_10 r4_8 b0_5 b5_7 b1_4 r5_8 b1_2 r8_11
                                              · exact Or.inr (fast10 123516978479905 0 1 2 3 9 8 11 7 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_9 (b9_8 G) b8_11 (b11_7 G b7_11) (b7_6 G) (b6_5 G b5_6) (b5_0 G b0_5))
                                          · exact Or.inr (fast10 581236398625 0 1 4 6 7 5 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 (b6_7 G) (b7_5 G b5_7) b5_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                                  · rcases e19 G with r1_11|b1_11
                                    · rcases e22 G with r2_6|b2_6
                                      · exact Or.inl (fast9 57215524296225 0 1 11 10 3 2 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) r2_6 (r6_7 G) r7_8 (r8_0 G r0_8))
                                      · exact Or.inr (fast10 436093614625 0 1 5 4 8 9 3 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_9 G) (b9_3 G b3_9) b3_7 (b7_6 G) (b6_2 G b2_6) (b2_0 G b0_2))
                                    · exact Or.inr (fast10 53357536778785 0 1 11 7 6 4 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) b4_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                                · exact Or.inr (fast10 129744606894625 0 1 5 4 6 10 11 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 b6_10 (b10_11 G) (b11_7 G b7_11) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
                              · exact Or.inr (fast10 131943093279265 0 1 5 4 6 7 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
                        · exact Or.inr (fast10 590108457505 0 1 5 4 6 7 3 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) (b7_3 G b3_7) b3_9 (b9_8 G) (b8_2 G b2_8) (b2_0 G b0_2))
                      · exact b910_757 G b0_2 b4_6 r8_10 b1_5 b3_7 r9_11 r0_8 r4_10 b3_9 r7_8 b1_10
                    · exact Or.inr (fast10 581518531105 0 1 5 4 6 7 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                · rcases e51 G with r6_11|b6_11
                  · rcases e33 G with r3_9|b3_9
                    · rcases e47 G with r5_11|b5_11
                      · rcases e23 G with r2_7|b2_7
                        · exact b910_758 G b0_2 b4_6 r8_10 b1_5 b3_7 r9_11 r0_8 b4_10 r6_11 r3_9 r5_11 r2_7
                        · rcases e17 G with r1_9|b1_9
                          · exact b910_759 G b0_2 b4_6 r8_10 b1_5 b3_7 r9_11 r0_8 b4_10 r6_11 r3_9 r5_11 b2_7 r1_9
                          · exact b910_760 G b0_2 b4_6 r8_10 b1_5 b3_7 r9_11 r0_8 b4_10 r6_11 r3_9 r5_11 b2_7 b1_9
                      · exact Or.inr (fast10 75868570819105 0 1 5 11 10 4 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_11 (b11_10 G) (b10_4 G b4_10) b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
                    · rcases e57 G with r8_11|b8_11
                      · rcases e52 G with r7_8|b7_8
                        · rcases e47 G with r5_11|b5_11
                          · rcases e24 G with r2_8|b2_8
                            · rcases e12 G with r1_4|b1_4
                              · rcases e4 G with r0_6|b0_6
                                · exact Or.inl (fast9 88405614723105 0 1 4 5 11 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_11 (r11_9 G r9_11) (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_0 G r0_6))
                                · rcases e27 G with r2_11|b2_11
                                  · rcases e11 G with r1_3|b1_3
                                    · exact Or.inl (fast9 123163934008080 1 3 2 8 7 6 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_8 (r8_7 G r7_8) (r7_6 G) r6_11 (r11_5 G r5_11) (r5_4 G) (r4_1 G r1_4))
                                    · rcases e55 G with r7_11|b7_11
                                      · rcases e1 G with r0_3|b0_3
                                        · exact Or.inl (fast9 87992610035745 0 1 4 5 11 7 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_11 (r11_7 G r7_11) r7_8 (r8_2 G r2_8) (r2_3 G) (r3_0 G r0_3))
                                        · rcases e29 G with r3_5|b3_5
                                          · exact Or.inl (fast9 123186108913185 0 1 4 5 3 2 11 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_11 (r11_7 G r7_11) r7_8 (r8_0 G r0_8))
                                          · rcases e28 G with r3_4|b3_4
                                            · exact Or.inl (fast9 105594036110625 0 1 4 3 2 11 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) (r3_2 G) r2_11 (r11_6 G r6_11) (r6_7 G) r7_8 (r8_0 G r0_8))
                                            · rcases e54 G with r7_10|b7_10
                                              · exact Or.inl (fast9 96797662052385 0 1 4 5 11 6 7 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_11 (r11_6 G r6_11) (r6_7 G) r7_10 (r10_8 G r8_10) (r8_0 G r0_8))
                                              · rcases e49 G with r6_9|b6_9
                                                · exact Or.inl (fast9 88551073185825 0 1 4 5 11 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_11 (r11_7 G r7_11) (r7_6 G) r6_9 (r9_8 G) (r8_0 G r0_8))
                                                · exact Or.inr (fast10 6049045453345 0 1 5 4 10 7 6 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_7 G b7_10) (b7_6 G) b6_9 (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                                      · exact Or.inr (fast10 148436659089985 0 2 3 1 5 4 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) (b3_1 G b1_3) b1_5 (b5_4 G) b4_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                                  · exact Or.inr (fast10 111053261539105 0 1 5 4 10 11 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_7 (b7_6 G) (b6_0 G b0_6))
                              · rcases e58 G with r9_10|b9_10
                                · exact b910_761 G b0_2 b4_6 r8_10 b1_5 b3_7 r9_11 r0_8 b4_10 r6_11 b3_9 r8_11 r7_8 r5_11 r2_8 b1_4 r9_10
                                · exact b910_762 G b0_2 b4_6 r8_10 b1_5 b3_7 r9_11 r0_8 b4_10 r6_11 b3_9 r8_11 r7_8 r5_11 r2_8 b1_4 b9_10
                            · exact Or.inr (fast10 590108457505 0 1 5 4 6 7 3 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) (b7_3 G b3_7) b3_9 (b9_8 G) (b8_2 G b2_8) (b2_0 G b0_2))
                          · exact Or.inr (fast10 75868570819105 0 1 5 11 10 4 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_11 (b11_10 G) (b10_4 G b4_10) b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
                        · exact Or.inr (fast10 581518531105 0 1 5 4 6 7 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                      · exact Or.inr (fast10 111630498437665 0 1 5 4 10 11 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                  · exact Or.inr (fast10 111052942776865 0 1 5 4 10 11 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
              · rcases e25 G with r2_9|b2_9
                · rcases e17 G with r1_9|b1_9
                  · rcases e41 G with r4_11|b4_11
                    · rcases e34 G with r3_10|b3_10
                      · exact b910_763 G b0_2 b4_6 r8_10 b1_5 b3_7 r9_11 b0_8 r2_9 r1_9 r4_11 r3_10
                      · rcases e55 G with r7_11|b7_11
                        · rcases e49 G with r6_9|b6_9
                          · rcases e27 G with r2_11|b2_11
                            · exact b910_764 G b0_2 b4_6 r8_10 b1_5 b3_7 r9_11 b0_8 r2_9 r1_9 r4_11 b3_10 r7_11 r6_9 r2_11
                            · exact Or.inr (fast10 167127465359905 0 1 5 4 6 7 3 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) (b7_3 G b3_7) b3_10 (b10_11 G) (b11_2 G b2_11) (b2_0 G b0_2))
                          · exact b910_765 G b0_2 b4_6 r8_10 b1_5 b3_7 r9_11 b0_8 r2_9 r1_9 r4_11 b3_10 r7_11 b6_9
                        · exact Or.inr (fast10 131943093279265 0 1 5 4 6 7 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
                    · rcases e50 G with r6_10|b6_10
                      · rcases e46 G with r5_10|b5_10
                        · rcases e34 G with r3_10|b3_10
                          · rcases e53 G with r7_9|b7_9
                            · exact b910_766 G b0_2 b4_6 r8_10 b1_5 b3_7 r9_11 b0_8 r2_9 r1_9 b4_11 r6_10 r5_10 r3_10 r7_9
                            · exact b910_767 G b0_2 b4_6 r8_10 b1_5 b3_7 r9_11 b0_8 r2_9 r1_9 b4_11 r6_10 r5_10 r3_10 b7_9
                          · exact b910_768 G b0_2 b4_6 r8_10 b1_5 b3_7 r9_11 b0_8 r2_9 r1_9 b4_11 r6_10 r5_10 b3_10
                        · exact Or.inr (fast10 92361245235745 0 1 5 10 11 4 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_10 (b10_11 G) (b11_4 G b4_11) b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
                      · exact Or.inr (fast10 94560268360225 0 1 5 4 11 10 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
                  · exact Or.inr (fast10 662590337665 0 2 3 7 6 4 5 1 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_1 G b1_5) b1_9 (b9_8 G) (b8_0 G b0_8))
                · exact Or.inr (fast10 663122901025 0 1 5 4 6 7 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_9 (b9_8 G) (b8_0 G b0_8))
            · exact b910_769 G b0_2 b4_6 r8_10 b1_5 b3_7 b9_11
      · rcases e13 G with r1_5|b1_5
        · rcases e31 G with r3_7|b3_7
          · rcases e17 G with r1_9|b1_9
            · rcases e29 G with r3_5|b3_5
              · rcases e55 G with r7_11|b7_11
                · rcases e8 G with r0_10|b0_10
                  · exact b910_770 G b0_2 b4_6 b8_10 r1_5 r3_7 r1_9 r3_5 r7_11 r0_10
                  · rcases e48 G with r6_8|b6_8
                    · exact b910_771 G b0_2 b4_6 b8_10 r1_5 r3_7 r1_9 r3_5 r7_11 b0_10 r6_8
                    · rcases e33 G with r3_9|b3_9
                      · rcases e40 G with r4_10|b4_10
                        · exact b910_772 G b0_2 b4_6 b8_10 r1_5 r3_7 r1_9 r3_5 r7_11 b0_10 b6_8 r3_9 r4_10
                        · rcases e15 G with r1_7|b1_7
                          · rcases e41 G with r4_11|b4_11
                            · exact b910_773 G b0_2 b4_6 b8_10 r1_5 r3_7 r1_9 r3_5 r7_11 b0_10 b6_8 r3_9 b4_10 r1_7 r4_11
                            · rcases e25 G with r2_9|b2_9
                              · exact b910_774 G b0_2 b4_6 b8_10 r1_5 r3_7 r1_9 r3_5 r7_11 b0_10 b6_8 r3_9 b4_10 r1_7 b4_11 r2_9
                              · exact b910_775 G b0_2 b4_6 b8_10 r1_5 r3_7 r1_9 r3_5 r7_11 b0_10 b6_8 r3_9 b4_10 r1_7 b4_11 b2_9
                          · exact b910_776 G b0_2 b4_6 b8_10 r1_5 r3_7 r1_9 r3_5 r7_11 b0_10 b6_8 r3_9 b4_10 b1_7
                      · exact b910_777 G b0_2 b4_6 b8_10 r1_5 r3_7 r1_9 r3_5 r7_11 b0_10 b6_8 b3_9
                · rcases e25 G with r2_9|b2_9
                  · rcases e4 G with r0_6|b0_6
                    · exact b910_778 G b0_2 b4_6 b8_10 r1_5 r3_7 r1_9 r3_5 b7_11 r2_9 r0_6
                    · rcases e28 G with r3_4|b3_4
                      · rcases e45 G with r5_9|b5_9
                        · rcases e50 G with r6_10|b6_10
                          · exact b910_779 G b0_2 b4_6 b8_10 r1_5 r3_7 r1_9 r3_5 b7_11 r2_9 b0_6 r3_4 r5_9 r6_10
                          · rcases e51 G with r6_11|b6_11
                            · exact b910_780 G b0_2 b4_6 b8_10 r1_5 r3_7 r1_9 r3_5 b7_11 r2_9 b0_6 r3_4 r5_9 b6_10 r6_11
                            · rcases e12 G with r1_4|b1_4
                              · exact b910_781 G b0_2 b4_6 b8_10 r1_5 r3_7 r1_9 r3_5 b7_11 r2_9 b0_6 r3_4 r5_9 b6_10 b6_11 r1_4
                              · exact b910_782 G b0_2 b4_6 b8_10 r1_5 r3_7 r1_9 r3_5 b7_11 r2_9 b0_6 r3_4 r5_9 b6_10 b6_11 b1_4
                        · exact b910_783 G b0_2 b4_6 b8_10 r1_5 r3_7 r1_9 r3_5 b7_11 r2_9 b0_6 r3_4 b5_9
                      · exact b910_784 G b0_2 b4_6 b8_10 r1_5 r3_7 r1_9 r3_5 b7_11 r2_9 b0_6 b3_4
                  · exact b910_785 G b0_2 b4_6 b8_10 r1_5 r3_7 r1_9 r3_5 b7_11 b2_9
              · rcases e9 G with r0_11|b0_11
                · rcases e53 G with r7_9|b7_9
                  · rcases e55 G with r7_11|b7_11
                    · rcases e20 G with r2_4|b2_4
                      · rcases e48 G with r6_8|b6_8
                        · exact Or.inl (fast9 654565397520 1 5 4 2 3 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_7 (r7_6 G) r6_8 (r8_9 G) (r9_1 G r1_9))
                        · rcases e19 G with r1_11|b1_11
                          · rcases e58 G with r9_10|b9_10
                            · exact Or.inl (fast9 167608416687120 1 5 4 2 3 7 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_7 r7_9 r9_10 (r10_11 G) (r11_1 G r1_11))
                            · rcases e18 G with r1_10|b1_10
                              · rcases e38 G with r4_8|b4_8
                                · exact Or.inl (fast9 158555160540705 0 1 9 8 4 2 3 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_4 G r4_8) (r4_2 G r2_4) (r2_3 G) r3_7 r7_11 (r11_0 G r0_11))
                                · rcases e51 G with r6_11|b6_11
                                  · exact Or.inl (fast9 158331691099425 0 1 5 4 2 3 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_7 (r7_6 G) r6_11 (r11_0 G r0_11))
                                  · rcases e5 G with r0_7|b0_7
                                    · exact Or.inl (fast9 167126310925425 0 7 3 2 4 5 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_3 G r3_7) (r3_2 G) r2_4 (r4_5 G) (r5_1 G r1_5) r1_10 (r10_11 G) (r11_0 G r0_11))
                                    · exact Or.inr (fast10 148462679437825 0 2 3 5 4 8 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 (b5_4 G) b4_8 b8_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
                              · exact Or.inr (fast10 3594997176865 0 1 10 9 8 6 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_9 G b9_10) (b9_8 G) (b8_6 G b6_8) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
                          · exact Or.inr (fast10 57196189030945 0 1 11 10 8 6 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_6 G b6_8) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
                      · rcases e54 G with r7_10|b7_10
                        · rcases e24 G with r2_8|b2_8
                          · exact Or.inl (fast9 167350984795425 0 1 9 8 2 3 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) r3_7 r7_10 (r10_11 G) (r11_0 G r0_11))
                          · rcases e38 G with r4_8|b4_8
                            · exact Or.inl (fast9 167561441574945 0 1 5 4 8 9 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_8 (r8_9 G) (r9_7 G r7_9) r7_10 (r10_11 G) (r11_0 G r0_11))
                            · rcases e51 G with r6_11|b6_11
                              · rcases e28 G with r3_4|b3_4
                                · exact b910_786 G b0_2 b4_6 b8_10 r1_5 r3_7 r1_9 b3_5 r0_11 r7_9 r7_11 b2_4 r7_10 b2_8 b4_8 r6_11 r3_4
                                · exact b910_787 G b0_2 b4_6 b8_10 r1_5 r3_7 r1_9 b3_5 r0_11 r7_9 r7_11 b2_4 r7_10 b2_8 b4_8 r6_11 b3_4
                              · exact b910_788 G b0_2 b4_6 b8_10 r1_5 r3_7 r1_9 b3_5 r0_11 r7_9 r7_11 b2_4 r7_10 b2_8 b4_8 b6_11
                        · exact b910_789 G b0_2 b4_6 b8_10 r1_5 r3_7 r1_9 b3_5 r0_11 r7_9 r7_11 b2_4 b7_10
                    · rcases e6 G with r0_8|b0_8
                      · rcases e25 G with r2_9|b2_9
                        · rcases e50 G with r6_10|b6_10
                          · exact Or.inl (fast9 167333653926945 0 1 9 2 3 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) (r2_3 G) r3_7 (r7_6 G) r6_10 (r10_11 G) (r11_0 G r0_11))
                          · rcases e15 G with r1_7|b1_7
                            · rcases e18 G with r1_10|b1_10
                              · exact Or.inl (fast9 167342126421105 0 8 9 2 3 7 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_7 (r7_1 G r1_7) r1_10 (r10_11 G) (r11_0 G r0_11))
                              · exact Or.inr (fast10 73668730788385 0 1 10 11 7 6 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
                            · exact Or.inr (fast10 75867217173025 0 1 7 11 10 6 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_11 (b11_10 G) (b10_6 G b6_10) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
                        · exact Or.inr (fast10 132668942721280 2 3 5 4 6 7 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9))
                      · exact Or.inr (fast10 150678026924545 0 2 3 5 4 6 7 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))
                  · exact b910_790 G b0_2 b4_6 b8_10 r1_5 r3_7 r1_9 b3_5 r0_11 b7_9
                · rcases e49 G with r6_9|b6_9
                  · rcases e52 G with r7_8|b7_8
                    · rcases e55 G with r7_11|b7_11
                      · exact b910_791 G b0_2 b4_6 b8_10 r1_5 r3_7 r1_9 b3_5 b0_11 r6_9 r7_8 r7_11
                      · rcases e6 G with r0_8|b0_8
                        · rcases e25 G with r2_9|b2_9
                          · rcases e18 G with r1_10|b1_10
                            · rcases e28 G with r3_4|b3_4
                              · exact Or.inl (fast9 590142001185 0 1 5 4 3 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_3 G r3_4) r3_7 (r7_6 G) r6_9 (r9_8 G) (r8_0 G r0_8))
                              · rcases e45 G with r5_9|b5_9
                                · rcases e27 G with r2_11|b2_11
                                  · exact Or.inl (fast9 74120515552545 0 1 10 11 2 9 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_2 G r2_11) r2_9 (r9_6 G r6_9) (r6_7 G) r7_8 (r8_0 G r0_8))
                                  · rcases e39 G with r4_9|b4_9
                                    · exact Or.inl (fast9 384403011105 0 1 5 4 9 2 3 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_2 G r2_9) (r2_3 G) r3_7 r7_8 (r8_0 G r0_8))
                                    · rcases e48 G with r6_8|b6_8
                                      · exact Or.inl (fast9 315549050145 0 1 5 9 2 3 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_2 G r2_9) (r2_3 G) r3_7 (r7_6 G) r6_8 (r8_0 G r0_8))
                                      · exact Or.inr (fast10 176366796747265 0 2 3 5 4 9 8 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 (b5_4 G) b4_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) b7_11 (b11_0 G b0_11))
                                · rcases e4 G with r0_6|b0_6
                                  · rcases e20 G with r2_4|b2_4
                                    · exact Or.inl (fast9 453239899425 0 1 5 4 2 9 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_2 G r2_4) r2_9 (r9_6 G r6_9) (r6_7 G) r7_8 (r8_0 G r0_8))
                                    · exact Or.inr (fast10 130041027109120 2 3 5 9 8 10 11 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_2 G b2_4))
                                  · exact Or.inr (fast10 148806024835585 0 2 3 5 9 8 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                            · exact Or.inr (fast10 73668730788385 0 1 10 11 7 6 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
                          · exact Or.inr (fast10 132668942721280 2 3 5 4 6 7 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9))
                        · exact Or.inr (fast10 150678026924545 0 2 3 5 4 6 7 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))
                    · exact Or.inr (fast10 185853809078785 0 2 3 5 4 6 7 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 (b5_4 G) b4_6 (b6_7 G) b7_8 b8_10 (b10_11 G) (b11_0 G b0_11))
                  · exact Or.inr (fast10 186332966367745 0 2 3 5 4 6 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 (b5_4 G) b4_6 b6_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
            · rcases e41 G with r4_11|b4_11
              · rcases e54 G with r7_10|b7_10
                · rcases e29 G with r3_5|b3_5
                  · rcases e30 G with r3_6|b3_6
                    · exact b910_792 G b0_2 b4_6 b8_10 r1_5 r3_7 b1_9 r4_11 r7_10 r3_5 r3_6
                    · exact b910_793 G b0_2 b4_6 b8_10 r1_5 r3_7 b1_9 r4_11 r7_10 r3_5 b3_6
                  · exact b910_794 G b0_2 b4_6 b8_10 r1_5 r3_7 b1_9 r4_11 r7_10 b3_5
                · rcases e21 G with r2_5|b2_5
                  · rcases e28 G with r3_4|b3_4
                    · rcases e57 G with r8_11|b8_11
                      · exact b910_795 G b0_2 b4_6 b8_10 r1_5 r3_7 b1_9 r4_11 b7_10 r2_5 r3_4 r8_11
                      · exact b910_796 G b0_2 b4_6 b8_10 r1_5 r3_7 b1_9 r4_11 b7_10 r2_5 r3_4 b8_11
                    · exact Or.inr (fast10 5722625055265 0 1 9 8 10 7 6 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
                  · exact Or.inr (fast10 5722634455585 0 1 9 8 10 7 6 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) (b2_0 G b0_2))
              · rcases e29 G with r3_5|b3_5
                · rcases e23 G with r2_7|b2_7
                  · rcases e30 G with r3_6|b3_6
                    · rcases e5 G with r0_7|b0_7
                      · exact b910_797 G b0_2 b4_6 b8_10 r1_5 r3_7 b1_9 b4_11 r3_5 r2_7 r3_6 r0_7
                      · exact b910_798 G b0_2 b4_6 b8_10 r1_5 r3_7 b1_9 b4_11 r3_5 r2_7 r3_6 b0_7
                    · exact Or.inr (fast10 111274147420705 0 1 9 8 10 11 4 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_4 G b4_11) b4_6 (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
                  · exact Or.inr (fast10 111276563302945 0 1 9 8 10 11 4 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_4 G b4_11) b4_6 (b6_7 G) (b7_2 G b2_7) (b2_0 G b0_2))
                · exact Or.inr (fast10 111274021591585 0 1 9 8 10 11 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
          · rcases e17 G with r1_9|b1_9
            · rcases e41 G with r4_11|b4_11
              · rcases e44 G with r5_8|b5_8
                · rcases e18 G with r1_10|b1_10
                  · rcases e49 G with r6_9|b6_9
                    · exact b910_799 G b0_2 b4_6 b8_10 r1_5 b3_7 r1_9 r4_11 r5_8 r1_10 r6_9
                    · exact b910_800 G b0_2 b4_6 b8_10 r1_5 b3_7 r1_9 r4_11 r5_8 r1_10 b6_9
                  · rcases e49 G with r6_9|b6_9
                    · rcases e47 G with r5_11|b5_11
                      · rcases e39 G with r4_9|b4_9
                        · rcases e54 G with r7_10|b7_10
                          · exact b910_801 G b0_2 b4_6 b8_10 r1_5 b3_7 r1_9 r4_11 r5_8 b1_10 r6_9 r5_11 r4_9 r7_10
                          · exact b910_802 G b0_2 b4_6 b8_10 r1_5 b3_7 r1_9 r4_11 r5_8 b1_10 r6_9 r5_11 r4_9 b7_10
                        · exact Or.inr (fast10 3661577493025 0 1 10 8 9 4 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_9 G) (b9_4 G b4_9) b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
                      · exact Or.inr (fast10 73669549660705 0 1 10 11 5 4 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
                    · exact b910_803 G b0_2 b4_6 b8_10 r1_5 b3_7 r1_9 r4_11 r5_8 b1_10 b6_9
                · rcases e9 G with r0_11|b0_11
                  · rcases e25 G with r2_9|b2_9
                    · exact b910_804 G b0_2 b4_6 b8_10 r1_5 b3_7 r1_9 r4_11 b5_8 r0_11 r2_9
                    · exact b910_805 G b0_2 b4_6 b8_10 r1_5 b3_7 r1_9 r4_11 b5_8 r0_11 b2_9
                  · exact Or.inr (fast10 185852990206465 0 2 3 7 6 4 5 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_8 b8_10 (b10_11 G) (b11_0 G b0_11))
              · rcases e7 G with r0_9|b0_9
                · rcases e16 G with r1_8|b1_8
                  · rcases e9 G with r0_11|b0_11
                    · rcases e49 G with r6_9|b6_9
                      · rcases e18 G with r1_10|b1_10
                        · exact b910_806 G b0_2 b4_6 b8_10 r1_5 b3_7 r1_9 b4_11 r0_9 r1_8 r0_11 r6_9 r1_10
                        · exact b910_807 G b0_2 b4_6 b8_10 r1_5 b3_7 r1_9 b4_11 r0_9 r1_8 r0_11 r6_9 b1_10
                      · exact b910_808 G b0_2 b4_6 b8_10 r1_5 b3_7 r1_9 b4_11 r0_9 r1_8 r0_11 b6_9
                    · rcases e44 G with r5_8|b5_8
                      · rcases e49 G with r6_9|b6_9
                        · rcases e18 G with r1_10|b1_10
                          · exact b910_809 G b0_2 b4_6 b8_10 r1_5 b3_7 r1_9 b4_11 r0_9 r1_8 b0_11 r5_8 r6_9 r1_10
                          · exact b910_810 G b0_2 b4_6 b8_10 r1_5 b3_7 r1_9 b4_11 r0_9 r1_8 b0_11 r5_8 r6_9 b1_10
                        · exact b910_811 G b0_2 b4_6 b8_10 r1_5 b3_7 r1_9 b4_11 r0_9 r1_8 b0_11 r5_8 b6_9
                      · exact Or.inr (fast10 185852990206465 0 2 3 7 6 4 5 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_8 b8_10 (b10_11 G) (b11_0 G b0_11))
                  · exact Or.inr (fast10 92374126991905 0 1 8 10 11 4 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 b8_10 (b10_11 G) (b11_4 G b4_11) b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
                · exact Or.inr (fast10 132668402840065 0 2 3 7 6 4 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
            · rcases e47 G with r5_11|b5_11
              · rcases e51 G with r6_11|b6_11
                · rcases e40 G with r4_10|b4_10
                  · rcases e44 G with r5_8|b5_8
                    · rcases e27 G with r2_11|b2_11
                      · exact b910_812 G b0_2 b4_6 b8_10 r1_5 b3_7 b1_9 r5_11 r6_11 r4_10 r5_8 r2_11
                      · exact b910_813 G b0_2 b4_6 b8_10 r1_5 b3_7 b1_9 r5_11 r6_11 r4_10 r5_8 b2_11
                    · exact Or.inr (fast10 225608899105 0 1 9 8 5 4 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
                  · exact Or.inr (fast10 5723161795105 0 1 9 8 10 4 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_4 G b4_10) b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
                · exact Or.inr (fast10 111276277668385 0 1 9 8 10 11 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
              · rcases e5 G with r0_7|b0_7
                · rcases e28 G with r3_4|b3_4
                  · rcases e25 G with r2_9|b2_9
                    · rcases e48 G with r6_8|b6_8
                      · rcases e18 G with r1_10|b1_10
                        · rcases e51 G with r6_11|b6_11
                          · rcases e40 G with r4_10|b4_10
                            · rcases e23 G with r2_7|b2_7
                              · exact Or.inl (fast9 74176585009185 0 1 10 11 6 8 9 2 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_6 G r6_11) r6_8 (r8_9 G) (r9_2 G r2_9) r2_7 (r7_0 G r0_7))
                              · rcases e7 G with r0_9|b0_9
                                · exact Or.inl (fast9 111703630282785 0 1 5 4 10 11 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_11 G) (r11_6 G r6_11) r6_8 (r8_9 G) (r9_0 G r0_9))
                                · exact Or.inr (fast10 132668123841025 0 2 7 6 4 5 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 b2_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                            · exact Or.inr (fast10 5723161795105 0 1 9 8 10 4 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_4 G b4_10) b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
                          · exact Or.inr (fast10 111276277668385 0 1 9 8 10 11 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
                        · exact Or.inr (fast10 73669549660705 0 1 10 11 5 4 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
                      · rcases e59 G with r9_11|b9_11
                        · rcases e8 G with r0_10|b0_10
                          · exact Or.inl (fast9 151114132772385 0 1 5 4 3 2 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_9 r9_11 (r11_10 G) (r10_0 G r0_10))
                          · rcases e52 G with r7_8|b7_8
                            · exact Or.inl (fast9 517815424545 0 1 5 4 3 2 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_9 (r9_8 G) (r8_7 G r7_8) (r7_0 G r0_7))
                            · exact Or.inr (fast10 169549580664865 0 1 9 8 7 6 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_11 (b11_10 G) (b10_0 G b0_10))
                        · exact Or.inr (fast10 70577173207585 0 1 9 11 5 4 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 b9_11 (b11_5 G b5_11) (b5_4 G) b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
                    · exact Or.inr (fast10 132668123848960 2 3 7 6 4 5 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9))
                  · exact Or.inr (fast10 111274020608545 0 1 9 8 10 11 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
                · exact Or.inr (fast10 111276855918625 0 1 9 8 10 11 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
        · rcases e33 G with r3_9|b3_9
          · rcases e55 G with r7_11|b7_11
            · rcases e26 G with r2_10|b2_10
              · rcases e49 G with r6_9|b6_9
                · rcases e32 G with r3_8|b3_8
                  · exact b910_814 G b0_2 b4_6 b8_10 b1_5 r3_9 r7_11 r2_10 r6_9 r3_8
                  · exact b910_815 G b0_2 b4_6 b8_10 b1_5 r3_9 r7_11 r2_10 r6_9 b3_8
                · rcases e35 G with r3_11|b3_11
                  · rcases e37 G with r4_7|b4_7
                    · rcases e19 G with r1_11|b1_11
                      · exact b910_816 G b0_2 b4_6 b8_10 b1_5 r3_9 r7_11 r2_10 b6_9 r3_11 r4_7 r1_11
                      · exact b910_817 G b0_2 b4_6 b8_10 b1_5 r3_9 r7_11 r2_10 b6_9 r3_11 r4_7 b1_11
                    · exact b910_818 G b0_2 b4_6 b8_10 b1_5 r3_9 r7_11 r2_10 b6_9 r3_11 b4_7
                  · rcases e42 G with r5_6|b5_6
                    · rcases e39 G with r4_9|b4_9
                      · exact Or.inl (fast9 150841236660480 2 3 9 4 5 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_4 G r4_9) (r4_5 G) r5_6 (r6_7 G) r7_11 (r11_10 G) (r10_2 G r2_10))
                      · exact Or.inr (fast10 148803440384545 0 1 5 4 9 8 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_8 G) b8_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                    · exact Or.inr (fast10 148803507231265 0 1 5 6 9 8 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_6 b6_9 (b9_8 G) b8_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
              · rcases e53 G with r7_9|b7_9
                · rcases e48 G with r6_8|b6_8
                  · rcases e9 G with r0_11|b0_11
                    · exact b910_819 G b0_2 b4_6 b8_10 b1_5 r3_9 r7_11 b2_10 r7_9 r6_8 r0_11
                    · rcases e31 G with r3_7|b3_7
                      · rcases e28 G with r3_4|b3_4
                        · exact b910_820 G b0_2 b4_6 b8_10 b1_5 r3_9 r7_11 b2_10 r7_9 r6_8 b0_11 r3_7 r3_4
                        · exact b910_821 G b0_2 b4_6 b8_10 b1_5 r3_9 r7_11 b2_10 r7_9 r6_8 b0_11 r3_7 b3_4
                      · exact Or.inr (fast10 185819163031585 0 1 5 4 6 7 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_10 (b10_11 G) (b11_0 G b0_11))
                  · rcases e35 G with r3_11|b3_11
                    · rcases e59 G with r9_11|b9_11
                      · rcases e1 G with r0_3|b0_3
                        · rcases e37 G with r4_7|b4_7
                          · exact b910_822 G b0_2 b4_6 b8_10 b1_5 r3_9 r7_11 b2_10 r7_9 b6_8 r3_11 r9_11 r0_3 r4_7
                          · exact b910_823 G b0_2 b4_6 b8_10 b1_5 r3_9 r7_11 b2_10 r7_9 b6_8 r3_11 r9_11 r0_3 b4_7
                        · exact b910_824 G b0_2 b4_6 b8_10 b1_5 r3_9 r7_11 b2_10 r7_9 b6_8 r3_11 r9_11 b0_3
                      · exact Or.inr (fast10 151139986442785 0 1 5 4 6 8 9 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 b6_8 (b8_9 G) b9_11 (b11_10 G) (b10_2 G b2_10) (b2_0 G b0_2))
                    · exact Or.inr (fast10 148459926886945 0 1 5 4 6 8 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 b6_8 b8_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                · exact Or.inr (fast10 10412698634785 0 1 5 4 6 7 9 8 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_9 (b9_8 G) b8_10 (b10_2 G b2_10) (b2_0 G b0_2))
            · rcases e7 G with r0_9|b0_9
              · rcases e34 G with r3_10|b3_10
                · rcases e24 G with r2_8|b2_8
                  · rcases e31 G with r3_7|b3_7
                    · rcases e39 G with r4_9|b4_9
                      · exact b910_825 G b0_2 b4_6 b8_10 b1_5 r3_9 b7_11 r0_9 r3_10 r2_8 r3_7 r4_9
                      · exact b910_826 G b0_2 b4_6 b8_10 b1_5 r3_9 b7_11 r0_9 r3_10 r2_8 r3_7 b4_9
                    · exact b910_827 G b0_2 b4_6 b8_10 b1_5 r3_9 b7_11 r0_9 r3_10 r2_8 b3_7
                  · exact Or.inr (fast10 131981747948065 0 1 5 4 6 7 11 10 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_2 G b2_8) (b2_0 G b0_2))
                · exact Or.inr (fast10 131943093279265 0 1 5 4 6 7 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
              · exact Or.inr (fast10 132668942712865 0 1 5 4 6 7 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
          · rcases e55 G with r7_11|b7_11
            · rcases e41 G with r4_11|b4_11
              · rcases e52 G with r7_8|b7_8
                · rcases e50 G with r6_10|b6_10
                  · rcases e19 G with r1_11|b1_11
                    · rcases e23 G with r2_7|b2_7
                      · exact b910_828 G b0_2 b4_6 b8_10 b1_5 b3_9 r7_11 r4_11 r7_8 r6_10 r1_11 r2_7
                      · exact b910_829 G b0_2 b4_6 b8_10 b1_5 b3_9 r7_11 r4_11 r7_8 r6_10 r1_11 b2_7
                    · exact b910_830 G b0_2 b4_6 b8_10 b1_5 b3_9 r7_11 r4_11 r7_8 r6_10 b1_11
                  · exact Or.inr (fast10 7176977685025 0 1 5 4 6 10 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 b6_10 (b10_8 G b8_10) (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                · exact Or.inr (fast10 581518531105 0 1 5 4 6 7 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
              · exact Or.inr (fast10 95137824021025 0 1 5 4 11 10 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
            · rcases e7 G with r0_9|b0_9
              · rcases e14 G with r1_6|b1_6
                · rcases e52 G with r7_8|b7_8
                  · rcases e21 G with r2_5|b2_5
                    · rcases e2 G with r0_4|b0_4
                      · rcases e11 G with r1_3|b1_3
                        · rcases e50 G with r6_10|b6_10
                          · rcases e59 G with r9_11|b9_11
                            · rcases e24 G with r2_8|b2_8
                              · rcases e37 G with r4_7|b4_7
                                · exact Or.inl (fast9 654719726625 0 1 3 2 5 4 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_5 (r5_4 G) r4_7 r7_8 (r8_9 G) (r9_0 G r0_9))
                                · rcases e34 G with r3_10|b3_10
                                  · rcases e47 G with r5_11|b5_11
                                    · exact Or.inl (fast9 123579102999585 0 1 3 2 8 9 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_8 (r8_9 G) r9_11 (r11_5 G r5_11) (r5_4 G) (r4_0 G r0_4))
                                    · rcases e23 G with r2_7|b2_7
                                      · exact Or.inl (fast9 149053987894305 0 1 3 2 7 6 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_7 (r7_6 G) r6_10 (r10_11 G) (r11_9 G r9_11) (r9_0 G r0_9))
                                      · exact Or.inr (fast10 111276855927040 2 3 9 8 10 11 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_6 (b6_7 G) (b7_2 G b2_7))
                                  · exact Or.inr (fast10 131943093279265 0 1 5 4 6 7 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
                              · exact Or.inr (fast10 131981747948065 0 1 5 4 6 7 11 10 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_2 G b2_8) (b2_0 G b0_2))
                            · exact Or.inr (fast10 123696756070945 0 1 5 4 6 7 11 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_9 G b9_11) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                          · exact Or.inr (fast10 7176977685025 0 1 5 4 6 10 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 b6_10 (b10_8 G b8_10) (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                        · exact Or.inr (fast10 111276037054480 1 3 9 8 10 11 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_1 G b1_5))
                      · exact Or.inr (fast10 130041023967745 0 2 3 9 8 10 11 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_0 G b0_4))
                    · exact Or.inr (fast10 111276037054720 2 3 9 8 10 11 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5))
                  · exact Or.inr (fast10 581518531105 0 1 5 4 6 7 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                · exact Or.inr (fast10 95138944686625 0 1 6 7 11 10 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
              · exact Or.inr (fast10 132668942712865 0 1 5 4 6 7 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
end WildCycles.Offset
