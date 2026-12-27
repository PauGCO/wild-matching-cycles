import DiagonalPart00
import DiagonalPart01
import DiagonalPart02
import DiagonalPart03
import DiagonalPart04
import DiagonalPart05
import DiagonalPart06
import DiagonalPart07
set_option autoImplicit false
set_option maxHeartbeats 80000000
set_option maxRecDepth 8192
namespace WildCycles.Diagonal
variable (G : Game 12)

private theorem first99 (r0_2 : G.red 0 2) : Has 12 9 G.red ∨ Has 12 9 G.blue := by
  rcases e36 G with r4_6|b4_6
  · rcases e13 G with r1_5|b1_5
    · rcases e32 G with r3_8|b3_8
      · rcases e49 G with r6_9|b6_9
        · exact Or.inl (cyc9 0 1 5 4 6 9 8 3 2 rfl (r0_1 G) r1_5 (r5_4 G) r4_6 r6_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
        · rcases e52 G with r7_8|b7_8
          · exact Or.inl (cyc9 0 1 5 4 6 7 8 3 2 rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_7 G) r7_8 (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
          · rcases e53 G with r7_9|b7_9
            · rcases e1 G with r0_3|b0_3
              · exact Or.inl (cyc9 0 1 5 4 6 7 9 8 3 rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_7 G) r7_9 (r9_8 G) (r8_3 G r3_8) (r3_0 G r0_3))
              · rcases e12 G with r1_4|b1_4
                · exact Or.inl (cyc9 0 1 4 6 7 9 8 3 2 rfl (r0_1 G) r1_4 r4_6 (r6_7 G) r7_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                · rcases e24 G with r2_8|b2_8
                  · exact Or.inl (cyc9 0 1 5 4 6 7 9 8 2 rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_7 G) r7_9 (r9_8 G) (r8_2 G r2_8) (r2_0 G r0_2))
                  · rcases e42 G with r5_6|b5_6
                    · exact Or.inl (cyc9 0 1 5 6 7 9 8 3 2 rfl (r0_1 G) r1_5 r5_6 (r6_7 G) r7_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                    · exact Or.inr (cyc9 0 1 4 5 6 7 8 2 3 rfl (b0_1 G) b1_4 (b4_5 G) b5_6 (b6_7 G) b7_8 (b8_2 G b2_8) (b2_3 G) (b3_0 G b0_3))
            · rcases e34 G with r3_10|b3_10
              · exact b99_0 G r0_2 r4_6 r1_5 r3_8 b6_9 b7_8 b7_9 r3_10
              · exact b99_1 G r0_2 r4_6 r1_5 r3_8 b6_9 b7_8 b7_9 b3_10
      · rcases e54 G with r7_10|b7_10
        · rcases e27 G with r2_11|b2_11
          · exact Or.inl (cyc9 0 1 5 4 6 7 10 11 2 rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_7 G) r7_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
          · rcases e34 G with r3_10|b3_10
            · exact Or.inl (cyc9 0 1 5 4 6 7 10 3 2 rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_7 G) r7_10 (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
            · rcases e7 G with r0_9|b0_9
              · exact b99_2 G r0_2 r4_6 r1_5 b3_8 r7_10 b2_11 b3_10 r0_9
              · exact b99_3 G r0_2 r4_6 r1_5 b3_8 r7_10 b2_11 b3_10 b0_9
        · rcases e59 G with r9_11|b9_11
          · rcases e27 G with r2_11|b2_11
            · exact b99_4 G r0_2 r4_6 r1_5 b3_8 b7_10 r9_11 r2_11
            · exact b99_5 G r0_2 r4_6 r1_5 b3_8 b7_10 r9_11 b2_11
          · rcases e23 G with r2_7|b2_7
            · rcases e11 G with r1_3|b1_3
              · rcases e42 G with r5_6|b5_6
                · rcases e40 G with r4_10|b4_10
                  · exact b99_6 G r0_2 r4_6 r1_5 b3_8 b7_10 b9_11 r2_7 r1_3 r5_6 r4_10
                  · exact b99_7 G r0_2 r4_6 r1_5 b3_8 b7_10 b9_11 r2_7 r1_3 r5_6 b4_10
                · exact b99_8 G r0_2 r4_6 r1_5 b3_8 b7_10 b9_11 r2_7 r1_3 b5_6
              · exact b99_9 G r0_2 r4_6 r1_5 b3_8 b7_10 b9_11 r2_7 b1_3
            · rcases e51 G with r6_11|b6_11
              · exact b99_10 G r0_2 r4_6 r1_5 b3_8 b7_10 b9_11 b2_7 r6_11
              · rcases e33 G with r3_9|b3_9
                · exact b99_11 G r0_2 r4_6 r1_5 b3_8 b7_10 b9_11 b2_7 b6_11 r3_9
                · rcases e6 G with r0_8|b0_8
                  · exact b99_12 G r0_2 r4_6 r1_5 b3_8 b7_10 b9_11 b2_7 b6_11 b3_9 r0_8
                  · exact b99_13 G r0_2 r4_6 r1_5 b3_8 b7_10 b9_11 b2_7 b6_11 b3_9 b0_8
    · rcases e31 G with r3_7|b3_7
      · rcases e56 G with r8_10|b8_10
        · rcases e17 G with r1_9|b1_9
          · exact b99_14 G r0_2 r4_6 b1_5 r3_7 r8_10 r1_9
          · rcases e41 G with r4_11|b4_11
            · exact b99_15 G r0_2 r4_6 b1_5 r3_7 r8_10 b1_9 r4_11
            · rcases e48 G with r6_8|b6_8
              · rcases e19 G with r1_11|b1_11
                · exact Or.inl (cyc9 0 1 11 10 8 6 7 3 2 rfl (r0_1 G) r1_11 (r11_10 G) (r10_8 G r8_10) (r8_6 G r6_8) (r6_7 G) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                · rcases e26 G with r2_10|b2_10
                  · rcases e45 G with r5_9|b5_9
                    · exact Or.inl (cyc9 2 3 7 6 4 5 9 8 10 rfl (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_9 (r9_8 G) r8_10 (r10_2 G r2_10))
                    · rcases e1 G with r0_3|b0_3
                      · exact b99_16 G r0_2 r4_6 b1_5 r3_7 r8_10 b1_9 b4_11 r6_8 b1_11 r2_10 b5_9 r0_3
                      · exact b99_17 G r0_2 r4_6 b1_5 r3_7 r8_10 b1_9 b4_11 r6_8 b1_11 r2_10 b5_9 b0_3
                  · exact b99_18 G r0_2 r4_6 b1_5 r3_7 r8_10 b1_9 b4_11 r6_8 b1_11 b2_10
              · exact b99_19 G r0_2 r4_6 b1_5 r3_7 r8_10 b1_9 b4_11 b6_8
        · rcases e7 G with r0_9|b0_9
          · rcases e44 G with r5_8|b5_8
            · exact Or.inl (cyc9 0 2 3 7 6 4 5 8 9 rfl r0_2 (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_8 (r8_9 G) (r9_0 G r0_9))
            · rcases e9 G with r0_11|b0_11
              · rcases e46 G with r5_10|b5_10
                · exact Or.inl (cyc9 0 2 3 7 6 4 5 10 11 rfl r0_2 (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_10 (r10_11 G) (r11_0 G r0_11))
                · rcases e25 G with r2_9|b2_9
                  · exact b99_20 G r0_2 r4_6 b1_5 r3_7 b8_10 r0_9 b5_8 r0_11 b5_10 r2_9
                  · exact b99_21 G r0_2 r4_6 b1_5 r3_7 b8_10 r0_9 b5_8 r0_11 b5_10 b2_9
              · exact b99_22 G r0_2 r4_6 b1_5 r3_7 b8_10 r0_9 b5_8 b0_11
          · rcases e47 G with r5_11|b5_11
            · rcases e27 G with r2_11|b2_11
              · exact b99_23 G r0_2 r4_6 b1_5 r3_7 b8_10 b0_9 r5_11 r2_11
              · exact b99_24 G r0_2 r4_6 b1_5 r3_7 b8_10 b0_9 r5_11 b2_11
            · rcases e19 G with r1_11|b1_11
              · exact b99_25 G r0_2 r4_6 b1_5 r3_7 b8_10 b0_9 b5_11 r1_11
              · rcases e45 G with r5_9|b5_9
                · exact b99_26 G r0_2 r4_6 b1_5 r3_7 b8_10 b0_9 b5_11 b1_11 r5_9
                · rcases e37 G with r4_7|b4_7
                  · exact b99_27 G r0_2 r4_6 b1_5 r3_7 b8_10 b0_9 b5_11 b1_11 b5_9 r4_7
                  · exact b99_28 G r0_2 r4_6 b1_5 r3_7 b8_10 b0_9 b5_11 b1_11 b5_9 b4_7
      · rcases e56 G with r8_10|b8_10
        · rcases e4 G with r0_6|b0_6
          · rcases e33 G with r3_9|b3_9
            · exact b99_29 G r0_2 r4_6 b1_5 b3_7 r8_10 r0_6 r3_9
            · rcases e41 G with r4_11|b4_11
              · rcases e17 G with r1_9|b1_9
                · exact b99_30 G r0_2 r4_6 b1_5 b3_7 r8_10 r0_6 b3_9 r4_11 r1_9
                · rcases e20 G with r2_4|b2_4
                  · rcases e53 G with r7_9|b7_9
                    · exact Or.inl (cyc9 0 2 4 11 10 8 9 7 6 rfl r0_2 r2_4 r4_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_0 G r0_6))
                    · rcases e27 G with r2_11|b2_11
                      · exact b99_31 G r0_2 r4_6 b1_5 b3_7 r8_10 r0_6 b3_9 r4_11 b1_9 r2_4 b7_9 r2_11
                      · exact b99_32 G r0_2 r4_6 b1_5 b3_7 r8_10 r0_6 b3_9 r4_11 b1_9 r2_4 b7_9 b2_11
                  · exact b99_33 G r0_2 r4_6 b1_5 b3_7 r8_10 r0_6 b3_9 r4_11 b1_9 b2_4
              · rcases e44 G with r5_8|b5_8
                · exact b99_34 G r0_2 r4_6 b1_5 b3_7 r8_10 r0_6 b3_9 b4_11 r5_8
                · exact b99_35 G r0_2 r4_6 b1_5 b3_7 r8_10 r0_6 b3_9 b4_11 b5_8
          · rcases e33 G with r3_9|b3_9
            · exact b99_36 G r0_2 r4_6 b1_5 b3_7 r8_10 b0_6 r3_9
            · exact b99_37 G r0_2 r4_6 b1_5 b3_7 r8_10 b0_6 b3_9
        · rcases e15 G with r1_7|b1_7
          · rcases e25 G with r2_9|b2_9
            · exact b99_38 G r0_2 r4_6 b1_5 b3_7 b8_10 r1_7 r2_9
            · exact b99_39 G r0_2 r4_6 b1_5 b3_7 b8_10 r1_7 b2_9
          · rcases e25 G with r2_9|b2_9
            · rcases e47 G with r5_11|b5_11
              · rcases e38 G with r4_8|b4_8
                · exact b99_40 G r0_2 r4_6 b1_5 b3_7 b8_10 b1_7 r2_9 r5_11 r4_8
                · exact b99_41 G r0_2 r4_6 b1_5 b3_7 b8_10 b1_7 r2_9 r5_11 b4_8
              · rcases e49 G with r6_9|b6_9
                · rcases e29 G with r3_5|b3_5
                  · exact b99_42 G r0_2 r4_6 b1_5 b3_7 b8_10 b1_7 r2_9 b5_11 r6_9 r3_5
                  · rcases e7 G with r0_9|b0_9
                    · rcases e19 G with r1_11|b1_11
                      · exact b99_43 G r0_2 r4_6 b1_5 b3_7 b8_10 b1_7 r2_9 b5_11 r6_9 b3_5 r0_9 r1_11
                      · exact b99_44 G r0_2 r4_6 b1_5 b3_7 b8_10 b1_7 r2_9 b5_11 r6_9 b3_5 r0_9 b1_11
                    · exact Or.inr (cyc9 0 1 7 3 5 11 10 8 9 rfl (b0_1 G) b1_7 (b7_3 G b3_7) b3_5 b5_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                · exact b99_45 G r0_2 r4_6 b1_5 b3_7 b8_10 b1_7 r2_9 b5_11 b6_9
            · exact b99_46 G r0_2 r4_6 b1_5 b3_7 b8_10 b1_7 b2_9
  · rcases e56 G with r8_10|b8_10
    · rcases e17 G with r1_9|b1_9
      · rcases e35 G with r3_11|b3_11
        · rcases e3 G with r0_5|b0_5
          · exact b99_47 G r0_2 b4_6 r8_10 r1_9 r3_11 r0_5
          · rcases e23 G with r2_7|b2_7
            · exact b99_48 G r0_2 b4_6 r8_10 r1_9 r3_11 b0_5 r2_7
            · exact b99_49 G r0_2 b4_6 r8_10 r1_9 r3_11 b0_5 b2_7
        · rcases e21 G with r2_5|b2_5
          · rcases e41 G with r4_11|b4_11
            · exact Or.inl (cyc9 0 1 9 8 10 11 4 5 2 rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) (r5_2 G r2_5) (r2_0 G r0_2))
            · rcases e23 G with r2_7|b2_7
              · rcases e51 G with r6_11|b6_11
                · exact Or.inl (cyc9 0 1 9 8 10 11 6 7 2 rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_2 G r2_7) (r2_0 G r0_2))
                · rcases e3 G with r0_5|b0_5
                  · exact b99_50 G r0_2 b4_6 r8_10 r1_9 b3_11 r2_5 b4_11 r2_7 b6_11 r0_5
                  · exact b99_51 G r0_2 b4_6 r8_10 r1_9 b3_11 r2_5 b4_11 r2_7 b6_11 b0_5
              · exact b99_52 G r0_2 b4_6 r8_10 r1_9 b3_11 r2_5 b4_11 b2_7
          · rcases e55 G with r7_11|b7_11
            · rcases e5 G with r0_7|b0_7
              · exact b99_53 G r0_2 b4_6 r8_10 r1_9 b3_11 b2_5 r7_11 r0_7
              · exact b99_54 G r0_2 b4_6 r8_10 r1_9 b3_11 b2_5 r7_11 b0_7
            · rcases e31 G with r3_7|b3_7
              · exact b99_55 G r0_2 b4_6 r8_10 r1_9 b3_11 b2_5 b7_11 r3_7
              · rcases e47 G with r5_11|b5_11
                · exact b99_56 G r0_2 b4_6 r8_10 r1_9 b3_11 b2_5 b7_11 b3_7 r5_11
                · rcases e58 G with r9_10|b9_10
                  · exact b99_57 G r0_2 b4_6 r8_10 r1_9 b3_11 b2_5 b7_11 b3_7 b5_11 r9_10
                  · exact b99_58 G r0_2 b4_6 r8_10 r1_9 b3_11 b2_5 b7_11 b3_7 b5_11 b9_10
      · rcases e29 G with r3_5|b3_5
        · rcases e9 G with r0_11|b0_11
          · rcases e39 G with r4_9|b4_9
            · exact Or.inl (cyc9 0 2 3 5 4 9 8 10 11 rfl r0_2 (r2_3 G) r3_5 (r5_4 G) r4_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
            · rcases e31 G with r3_7|b3_7
              · rcases e49 G with r6_9|b6_9
                · exact Or.inl (cyc9 0 2 3 7 6 9 8 10 11 rfl r0_2 (r2_3 G) r3_7 (r7_6 G) r6_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                · rcases e47 G with r5_11|b5_11
                  · rcases e48 G with r6_8|b6_8
                    · exact b99_59 G r0_2 b4_6 r8_10 b1_9 r3_5 r0_11 b4_9 r3_7 b6_9 r5_11 r6_8
                    · exact b99_60 G r0_2 b4_6 r8_10 b1_9 r3_5 r0_11 b4_9 r3_7 b6_9 r5_11 b6_8
                  · exact b99_61 G r0_2 b4_6 r8_10 b1_9 r3_5 r0_11 b4_9 r3_7 b6_9 b5_11
              · exact b99_62 G r0_2 b4_6 r8_10 b1_9 r3_5 r0_11 b4_9 b3_7
          · rcases e38 G with r4_8|b4_8
            · exact b99_63 G r0_2 b4_6 r8_10 b1_9 r3_5 b0_11 r4_8
            · exact b99_64 G r0_2 b4_6 r8_10 b1_9 r3_5 b0_11 b4_8
        · rcases e15 G with r1_7|b1_7
          · rcases e25 G with r2_9|b2_9
            · exact b99_65 G r0_2 b4_6 r8_10 b1_9 b3_5 r1_7 r2_9
            · rcases e35 G with r3_11|b3_11
              · exact b99_66 G r0_2 b4_6 r8_10 b1_9 b3_5 r1_7 b2_9 r3_11
              · exact b99_67 G r0_2 b4_6 r8_10 b1_9 b3_5 r1_7 b2_9 b3_11
          · rcases e24 G with r2_8|b2_8
            · rcases e19 G with r1_11|b1_11
              · exact b99_68 G r0_2 b4_6 r8_10 b1_9 b3_5 b1_7 r2_8 r1_11
              · rcases e26 G with r2_10|b2_10
                · rcases e53 G with r7_9|b7_9
                  · exact b99_69 G r0_2 b4_6 r8_10 b1_9 b3_5 b1_7 r2_8 b1_11 r2_10 r7_9
                  · exact b99_70 G r0_2 b4_6 r8_10 b1_9 b3_5 b1_7 r2_8 b1_11 r2_10 b7_9
                · exact Or.inr (cyc9 1 7 6 4 5 3 2 10 11 rfl b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_10 (b10_11 G) (b11_1 G b1_11))
            · exact Or.inr (cyc9 1 7 6 4 5 3 2 8 9 rfl b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_8 (b8_9 G) (b9_1 G b1_9))
    · rcases e45 G with r5_9|b5_9
      · rcases e15 G with r1_7|b1_7
        · rcases e29 G with r3_5|b3_5
          · rcases e48 G with r6_8|b6_8
            · exact Or.inl (cyc9 0 1 7 6 8 9 5 3 2 rfl (r0_1 G) r1_7 (r7_6 G) r6_8 (r8_9 G) (r9_5 G r5_9) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
            · rcases e47 G with r5_11|b5_11
              · rcases e50 G with r6_10|b6_10
                · exact Or.inl (cyc9 0 1 7 6 10 11 5 3 2 rfl (r0_1 G) r1_7 (r7_6 G) r6_10 (r10_11 G) (r11_5 G r5_11) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
                · rcases e33 G with r3_9|b3_9
                  · exact b99_71 G r0_2 b4_6 b8_10 r5_9 r1_7 r3_5 b6_8 r5_11 b6_10 r3_9
                  · exact b99_72 G r0_2 b4_6 b8_10 r5_9 r1_7 r3_5 b6_8 r5_11 b6_10 b3_9
              · exact b99_73 G r0_2 b4_6 b8_10 r5_9 r1_7 r3_5 b6_8 b5_11
          · rcases e49 G with r6_9|b6_9
            · rcases e55 G with r7_11|b7_11
              · exact b99_74 G r0_2 b4_6 b8_10 r5_9 r1_7 b3_5 r6_9 r7_11
              · exact b99_75 G r0_2 b4_6 b8_10 r5_9 r1_7 b3_5 r6_9 b7_11
            · exact b99_76 G r0_2 b4_6 b8_10 r5_9 r1_7 b3_5 b6_9
        · rcases e41 G with r4_11|b4_11
          · rcases e6 G with r0_8|b0_8
            · exact b99_77 G r0_2 b4_6 b8_10 r5_9 b1_7 r4_11 r0_8
            · exact b99_78 G r0_2 b4_6 b8_10 r5_9 b1_7 r4_11 b0_8
          · rcases e7 G with r0_9|b0_9
            · rcases e31 G with r3_7|b3_7
              · exact b99_79 G r0_2 b4_6 b8_10 r5_9 b1_7 b4_11 r0_9 r3_7
              · rcases e25 G with r2_9|b2_9
                · rcases e19 G with r1_11|b1_11
                  · exact b99_80 G r0_2 b4_6 b8_10 r5_9 b1_7 b4_11 r0_9 b3_7 r2_9 r1_11
                  · rcases e24 G with r2_8|b2_8
                    · exact b99_81 G r0_2 b4_6 b8_10 r5_9 b1_7 b4_11 r0_9 b3_7 r2_9 b1_11 r2_8
                    · exact b99_82 G r0_2 b4_6 b8_10 r5_9 b1_7 b4_11 r0_9 b3_7 r2_9 b1_11 b2_8
                · exact Or.inr (cyc9 2 3 7 6 4 11 10 8 9 rfl (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9))
            · exact Or.inr (cyc9 0 1 7 6 4 11 10 8 9 rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
      · rcases e55 G with r7_11|b7_11
        · rcases e14 G with r1_6|b1_6
          · rcases e35 G with r3_11|b3_11
            · rcases e31 G with r3_7|b3_7
              · rcases e19 G with r1_11|b1_11
                · rcases e58 G with r9_10|b9_10
                  · exact b99_83 G r0_2 b4_6 b8_10 b5_9 r7_11 r1_6 r3_11 r3_7 r1_11 r9_10
                  · exact b99_84 G r0_2 b4_6 b8_10 b5_9 r7_11 r1_6 r3_11 r3_7 r1_11 b9_10
                · exact b99_85 G r0_2 b4_6 b8_10 b5_9 r7_11 r1_6 r3_11 r3_7 b1_11
              · exact b99_86 G r0_2 b4_6 b8_10 b5_9 r7_11 r1_6 r3_11 b3_7
            · rcases e28 G with r3_4|b3_4
              · exact b99_87 G r0_2 b4_6 b8_10 b5_9 r7_11 r1_6 b3_11 r3_4
              · exact b99_88 G r0_2 b4_6 b8_10 b5_9 r7_11 r1_6 b3_11 b3_4
          · rcases e9 G with r0_11|b0_11
            · rcases e30 G with r3_6|b3_6
              · exact b99_89 G r0_2 b4_6 b8_10 b5_9 r7_11 b1_6 r0_11 r3_6
              · rcases e27 G with r2_11|b2_11
                · rcases e12 G with r1_4|b1_4
                  · exact b99_90 G r0_2 b4_6 b8_10 b5_9 r7_11 b1_6 r0_11 b3_6 r2_11 r1_4
                  · exact b99_91 G r0_2 b4_6 b8_10 b5_9 r7_11 b1_6 r0_11 b3_6 r2_11 b1_4
                · exact Or.inr (cyc9 2 3 6 4 5 9 8 10 11 rfl (b2_3 G) b3_6 (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_2 G b2_11))
            · exact Or.inr (cyc9 0 1 6 4 5 9 8 10 11 rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
        · rcases e12 G with r1_4|b1_4
          · rcases e30 G with r3_6|b3_6
            · exact b99_92 G r0_2 b4_6 b8_10 b5_9 b7_11 r1_4 r3_6
            · exact b99_93 G r0_2 b4_6 b8_10 b5_9 b7_11 r1_4 b3_6
          · exact b99_94 G r0_2 b4_6 b8_10 b5_9 b7_11 b1_4
theorem seed99 : Has 12 9 G.red ∨ Has 12 9 G.blue := by
  rcases e0 G with h|h
  · exact first99 G h
  · exact (first99 G.swap h).symm
end WildCycles.Diagonal
