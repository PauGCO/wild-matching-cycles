import Common
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace WildCycles

/- Explicit finite proofs. Each split uses cover. Each leaf lists the
   actual cycle and proves its edges from earlier choices. The closed
   arithmetic checks concern only the listed vertex numbers. -/
set_option maxHeartbeats 80000000
set_option maxRecDepth 8192
section

theorem seed33 (G : Game 5) : Has 5 3 G.red ∨ Has 5 3 G.blue := by
  have w0 := G.pair (a := 0) (b := 1) (by decide) (by decide) ⟨rfl,by decide⟩
  have w2 := G.pair (a := 2) (b := 3) (by decide) (by decide) ⟨rfl,by decide⟩
  rcases G.cover 0 2 (by decide) (by decide) (by decide) with r02|b02
  · rcases G.cover 0 3 (by decide) (by decide) (by decide) with r03|b03
    · exact Or.inl (cyc3 0 2 3 (by decide) r02 w2.1 (G.rsymm _ _ r03))
    · rcases G.cover 1 2 (by decide) (by decide) (by decide) with r12|b12
      · exact Or.inl (cyc3 0 1 2 (by decide) w0.1 r12 (G.rsymm _ _ r02))
      · rcases G.cover 1 3 (by decide) (by decide) (by decide) with r13|b13
        · rcases G.cover 0 4 (by decide) (by decide) (by decide) with r04|b04
          · rcases G.cover 2 4 (by decide) (by decide) (by decide) with r24|b24
            · exact Or.inl (cyc3 0 2 4 (by decide) r02 r24 (G.rsymm _ _ r04))
            · rcases G.cover 1 4 (by decide) (by decide) (by decide) with r14|b14
              · exact Or.inl (cyc3 0 1 4 (by decide) w0.1 r14 (G.rsymm _ _ r04))
              · exact Or.inr (cyc3 1 2 4 (by decide) b12 b24 (G.bsymm _ _ b14))
          · rcases G.cover 3 4 (by decide) (by decide) (by decide) with r34|b34
            · rcases G.cover 1 4 (by decide) (by decide) (by decide) with r14|b14
              · exact Or.inl (cyc3 1 3 4 (by decide) r13 r34 (G.rsymm _ _ r14))
              · exact Or.inr (cyc3 0 1 4 (by decide) w0.2 b14 (G.bsymm _ _ b04))
            · exact Or.inr (cyc3 0 3 4 (by decide) b03 b34 (G.bsymm _ _ b04))
        · exact Or.inr (cyc3 0 1 3 (by decide) w0.2 b13 (G.bsymm _ _ b03))
  · rcases G.cover 0 3 (by decide) (by decide) (by decide) with r03|b03
    · rcases G.cover 1 2 (by decide) (by decide) (by decide) with r12|b12
      · rcases G.cover 1 3 (by decide) (by decide) (by decide) with r13|b13
        · exact Or.inl (cyc3 0 1 3 (by decide) w0.1 r13 (G.rsymm _ _ r03))
        · rcases G.cover 0 4 (by decide) (by decide) (by decide) with r04|b04
          · rcases G.cover 3 4 (by decide) (by decide) (by decide) with r34|b34
            · exact Or.inl (cyc3 0 3 4 (by decide) r03 r34 (G.rsymm _ _ r04))
            · rcases G.cover 1 4 (by decide) (by decide) (by decide) with r14|b14
              · exact Or.inl (cyc3 0 1 4 (by decide) w0.1 r14 (G.rsymm _ _ r04))
              · exact Or.inr (cyc3 1 3 4 (by decide) b13 b34 (G.bsymm _ _ b14))
          · rcases G.cover 2 4 (by decide) (by decide) (by decide) with r24|b24
            · rcases G.cover 1 4 (by decide) (by decide) (by decide) with r14|b14
              · exact Or.inl (cyc3 1 2 4 (by decide) r12 r24 (G.rsymm _ _ r14))
              · exact Or.inr (cyc3 0 1 4 (by decide) w0.2 b14 (G.bsymm _ _ b04))
            · exact Or.inr (cyc3 0 2 4 (by decide) b02 b24 (G.bsymm _ _ b04))
      · exact Or.inr (cyc3 0 1 2 (by decide) w0.2 b12 (G.bsymm _ _ b02))
    · exact Or.inr (cyc3 0 2 3 (by decide) b02 w2.2 (G.bsymm _ _ b03))

theorem seed34 (G : Game 4) : Has 4 3 G.red ∨ Rooted 4 4 G.blue := by
  have w0 := G.pair (a := 0) (b := 1) (by decide) (by decide) ⟨rfl,by decide⟩
  have w2 := G.pair (a := 2) (b := 3) (by decide) (by decide) ⟨rfl,by decide⟩
  rcases G.cover 0 2 (by decide) (by decide) (by decide) with r02|b02
  · rcases G.cover 0 3 (by decide) (by decide) (by decide) with r03|b03
    · exact Or.inl (cyc3 0 2 3 (by decide) r02 w2.1 (G.rsymm _ _ r03))
    · rcases G.cover 1 2 (by decide) (by decide) (by decide) with r12|b12
      · exact Or.inl (cyc3 0 1 2 (by decide) w0.1 r12 (G.rsymm _ _ r02))
      · exact Or.inr (root4 1 2 3 0 (by decide) ⟨rfl,by decide⟩ b12 w2.2 (G.bsymm _ _ b03) w0.2)
  · rcases G.cover 1 3 (by decide) (by decide) (by decide) with r13|b13
    · rcases G.cover 0 3 (by decide) (by decide) (by decide) with r03|b03
      · exact Or.inl (cyc3 0 1 3 (by decide) w0.1 r13 (G.rsymm _ _ r03))
      · rcases G.cover 1 2 (by decide) (by decide) (by decide) with r12|b12
        · exact Or.inl (cyc3 1 2 3 (by decide) r12 w2.1 (G.rsymm _ _ r13))
        · exact Or.inr (root4 1 2 3 0 (by decide) ⟨rfl,by decide⟩ b12 w2.2 (G.bsymm _ _ b03) w0.2)
    · exact Or.inr (root4 1 3 2 0 (by decide) ⟨rfl,by decide⟩ b13 (G.bsymm _ _ w2.2) (G.bsymm _ _ b02) w0.2)

theorem seed35 (G : Game 5) : Has 5 3 G.red ∨ Rooted 5 5 G.blue := by
  have w0 := G.pair (a := 0) (b := 1) (by decide) (by decide) ⟨rfl,by decide⟩
  have w2 := G.pair (a := 2) (b := 3) (by decide) (by decide) ⟨rfl,by decide⟩
  rcases G.cover 0 2 (by decide) (by decide) (by decide) with r02|b02
  · rcases G.cover 0 3 (by decide) (by decide) (by decide) with r03|b03
    · exact Or.inl (cyc3 0 2 3 (by decide) r02 w2.1 (G.rsymm _ _ r03))
    · rcases G.cover 1 2 (by decide) (by decide) (by decide) with r12|b12
      · exact Or.inl (cyc3 0 1 2 (by decide) w0.1 r12 (G.rsymm _ _ r02))
      · rcases G.cover 0 4 (by decide) (by decide) (by decide) with r04|b04
        · rcases G.cover 2 4 (by decide) (by decide) (by decide) with r24|b24
          · exact Or.inl (cyc3 0 2 4 (by decide) r02 r24 (G.rsymm _ _ r04))
          · rcases G.cover 1 4 (by decide) (by decide) (by decide) with r14|b14
            · exact Or.inl (cyc3 0 1 4 (by decide) w0.1 r14 (G.rsymm _ _ r04))
            · exact Or.inr (root5 1 4 2 3 0 (by decide) ⟨rfl,by decide⟩ b14 (G.bsymm _ _ b24) w2.2 (G.bsymm _ _ b03) w0.2)
        · rcases G.cover 3 4 (by decide) (by decide) (by decide) with r34|b34
          · rcases G.cover 1 4 (by decide) (by decide) (by decide) with r14|b14
            · rcases G.cover 1 3 (by decide) (by decide) (by decide) with r13|b13
              · exact Or.inl (cyc3 1 3 4 (by decide) r13 r34 (G.rsymm _ _ r14))
              · rcases G.cover 2 4 (by decide) (by decide) (by decide) with r24|b24
                · exact Or.inl (cyc3 2 3 4 (by decide) w2.1 r34 (G.rsymm _ _ r24))
                · exact Or.inr (root5 1 3 2 4 0 (by decide) ⟨rfl,by decide⟩ b13 (G.bsymm _ _ w2.2) b24 (G.bsymm _ _ b04) w0.2)
            · exact Or.inr (root5 2 1 4 0 3 (by decide) ⟨rfl,by decide⟩ (G.bsymm _ _ b12) b14 (G.bsymm _ _ b04) b03 (G.bsymm _ _ w2.2))
          · exact Or.inr (root5 1 2 3 4 0 (by decide) ⟨rfl,by decide⟩ b12 w2.2 b34 (G.bsymm _ _ b04) w0.2)
  · rcases G.cover 1 3 (by decide) (by decide) (by decide) with r13|b13
    · rcases G.cover 0 3 (by decide) (by decide) (by decide) with r03|b03
      · exact Or.inl (cyc3 0 1 3 (by decide) w0.1 r13 (G.rsymm _ _ r03))
      · rcases G.cover 1 2 (by decide) (by decide) (by decide) with r12|b12
        · exact Or.inl (cyc3 1 2 3 (by decide) r12 w2.1 (G.rsymm _ _ r13))
        · rcases G.cover 1 4 (by decide) (by decide) (by decide) with r14|b14
          · rcases G.cover 3 4 (by decide) (by decide) (by decide) with r34|b34
            · exact Or.inl (cyc3 1 3 4 (by decide) r13 r34 (G.rsymm _ _ r14))
            · rcases G.cover 0 4 (by decide) (by decide) (by decide) with r04|b04
              · exact Or.inl (cyc3 0 1 4 (by decide) w0.1 r14 (G.rsymm _ _ r04))
              · exact Or.inr (root5 1 2 3 4 0 (by decide) ⟨rfl,by decide⟩ b12 w2.2 b34 (G.bsymm _ _ b04) w0.2)
          · rcases G.cover 3 4 (by decide) (by decide) (by decide) with r34|b34
            · rcases G.cover 2 4 (by decide) (by decide) (by decide) with r24|b24
              · exact Or.inl (cyc3 2 3 4 (by decide) w2.1 r34 (G.rsymm _ _ r24))
              · exact Or.inr (root5 1 4 2 3 0 (by decide) ⟨rfl,by decide⟩ b14 (G.bsymm _ _ b24) w2.2 (G.bsymm _ _ b03) w0.2)
            · exact Or.inr (root5 1 4 3 2 0 (by decide) ⟨rfl,by decide⟩ b14 (G.bsymm _ _ b34) (G.bsymm _ _ w2.2) (G.bsymm _ _ b02) w0.2)
    · rcases G.cover 0 4 (by decide) (by decide) (by decide) with r04|b04
      · rcases G.cover 1 4 (by decide) (by decide) (by decide) with r14|b14
        · exact Or.inl (cyc3 0 1 4 (by decide) w0.1 r14 (G.rsymm _ _ r04))
        · rcases G.cover 3 4 (by decide) (by decide) (by decide) with r34|b34
          · rcases G.cover 0 3 (by decide) (by decide) (by decide) with r03|b03
            · exact Or.inl (cyc3 0 3 4 (by decide) r03 r34 (G.rsymm _ _ r04))
            · rcases G.cover 2 4 (by decide) (by decide) (by decide) with r24|b24
              · exact Or.inl (cyc3 2 3 4 (by decide) w2.1 r34 (G.rsymm _ _ r24))
              · exact Or.inr (root5 1 4 2 3 0 (by decide) ⟨rfl,by decide⟩ b14 (G.bsymm _ _ b24) w2.2 (G.bsymm _ _ b03) w0.2)
          · exact Or.inr (root5 1 4 3 2 0 (by decide) ⟨rfl,by decide⟩ b14 (G.bsymm _ _ b34) (G.bsymm _ _ w2.2) (G.bsymm _ _ b02) w0.2)
      · rcases G.cover 1 4 (by decide) (by decide) (by decide) with r14|b14
        · rcases G.cover 2 4 (by decide) (by decide) (by decide) with r24|b24
          · rcases G.cover 1 2 (by decide) (by decide) (by decide) with r12|b12
            · exact Or.inl (cyc3 1 2 4 (by decide) r12 r24 (G.rsymm _ _ r14))
            · rcases G.cover 3 4 (by decide) (by decide) (by decide) with r34|b34
              · exact Or.inl (cyc3 2 3 4 (by decide) w2.1 r34 (G.rsymm _ _ r24))
              · exact Or.inr (root5 1 2 3 4 0 (by decide) ⟨rfl,by decide⟩ b12 w2.2 b34 (G.bsymm _ _ b04) w0.2)
          · exact Or.inr (root5 1 3 2 4 0 (by decide) ⟨rfl,by decide⟩ b13 (G.bsymm _ _ w2.2) b24 (G.bsymm _ _ b04) w0.2)
        · exact Or.inr (root5 3 1 4 0 2 (by decide) ⟨rfl,by decide⟩ (G.bsymm _ _ b13) b14 (G.bsymm _ _ b04) b02 w2.2)

theorem seed44 (G : Game 5) : Has 5 4 G.red ∨ Has 5 4 G.blue := by
  have w0 := G.pair (a := 0) (b := 1) (by decide) (by decide) ⟨rfl,by decide⟩
  have w2 := G.pair (a := 2) (b := 3) (by decide) (by decide) ⟨rfl,by decide⟩
  rcases G.cover 0 2 (by decide) (by decide) (by decide) with r02|b02
  · rcases G.cover 1 3 (by decide) (by decide) (by decide) with r13|b13
    · exact Or.inl (cyc4 0 1 3 2 (by decide) w0.1 r13 (G.rsymm _ _ w2.1) (G.rsymm _ _ r02))
    · rcases G.cover 0 3 (by decide) (by decide) (by decide) with r03|b03
      · rcases G.cover 1 2 (by decide) (by decide) (by decide) with r12|b12
        · exact Or.inl (cyc4 0 1 2 3 (by decide) w0.1 r12 w2.1 (G.rsymm _ _ r03))
        · rcases G.cover 2 4 (by decide) (by decide) (by decide) with r24|b24
          · rcases G.cover 3 4 (by decide) (by decide) (by decide) with r34|b34
            · exact Or.inl (cyc4 0 2 4 3 (by decide) r02 r24 (G.rsymm _ _ r34) (G.rsymm _ _ r03))
            · rcases G.cover 0 4 (by decide) (by decide) (by decide) with r04|b04
              · exact Or.inl (cyc4 0 3 2 4 (by decide) r03 (G.rsymm _ _ w2.1) r24 (G.rsymm _ _ r04))
              · exact Or.inr (cyc4 0 1 3 4 (by decide) w0.2 b13 b34 (G.bsymm _ _ b04))
          · rcases G.cover 3 4 (by decide) (by decide) (by decide) with r34|b34
            · rcases G.cover 0 4 (by decide) (by decide) (by decide) with r04|b04
              · exact Or.inl (cyc4 0 2 3 4 (by decide) r02 w2.1 r34 (G.rsymm _ _ r04))
              · exact Or.inr (cyc4 0 1 2 4 (by decide) w0.2 b12 b24 (G.bsymm _ _ b04))
            · exact Or.inr (cyc4 1 2 4 3 (by decide) b12 b24 (G.bsymm _ _ b34) (G.bsymm _ _ b13))
      · rcases G.cover 1 2 (by decide) (by decide) (by decide) with r12|b12
        · rcases G.cover 0 4 (by decide) (by decide) (by decide) with r04|b04
          · rcases G.cover 1 4 (by decide) (by decide) (by decide) with r14|b14
            · exact Or.inl (cyc4 0 2 1 4 (by decide) r02 (G.rsymm _ _ r12) r14 (G.rsymm _ _ r04))
            · rcases G.cover 2 4 (by decide) (by decide) (by decide) with r24|b24
              · exact Or.inl (cyc4 0 1 2 4 (by decide) w0.1 r12 r24 (G.rsymm _ _ r04))
              · exact Or.inr (cyc4 1 3 2 4 (by decide) b13 (G.bsymm _ _ w2.2) b24 (G.bsymm _ _ b14))
          · rcases G.cover 1 4 (by decide) (by decide) (by decide) with r14|b14
            · rcases G.cover 2 4 (by decide) (by decide) (by decide) with r24|b24
              · exact Or.inl (cyc4 0 1 4 2 (by decide) w0.1 r14 (G.rsymm _ _ r24) (G.rsymm _ _ r02))
              · exact Or.inr (cyc4 0 3 2 4 (by decide) b03 (G.bsymm _ _ w2.2) b24 (G.bsymm _ _ b04))
            · exact Or.inr (cyc4 0 3 1 4 (by decide) b03 (G.bsymm _ _ b13) b14 (G.bsymm _ _ b04))
        · exact Or.inr (cyc4 0 1 2 3 (by decide) w0.2 b12 w2.2 (G.bsymm _ _ b03))
  · rcases G.cover 1 3 (by decide) (by decide) (by decide) with r13|b13
    · rcases G.cover 0 3 (by decide) (by decide) (by decide) with r03|b03
      · rcases G.cover 1 2 (by decide) (by decide) (by decide) with r12|b12
        · exact Or.inl (cyc4 0 1 2 3 (by decide) w0.1 r12 w2.1 (G.rsymm _ _ r03))
        · rcases G.cover 0 4 (by decide) (by decide) (by decide) with r04|b04
          · rcases G.cover 1 4 (by decide) (by decide) (by decide) with r14|b14
            · exact Or.inl (cyc4 0 3 1 4 (by decide) r03 (G.rsymm _ _ r13) r14 (G.rsymm _ _ r04))
            · rcases G.cover 2 4 (by decide) (by decide) (by decide) with r24|b24
              · exact Or.inl (cyc4 0 3 2 4 (by decide) r03 (G.rsymm _ _ w2.1) r24 (G.rsymm _ _ r04))
              · exact Or.inr (cyc4 0 1 4 2 (by decide) w0.2 b14 (G.bsymm _ _ b24) (G.bsymm _ _ b02))
          · rcases G.cover 1 4 (by decide) (by decide) (by decide) with r14|b14
            · rcases G.cover 2 4 (by decide) (by decide) (by decide) with r24|b24
              · exact Or.inl (cyc4 1 3 2 4 (by decide) r13 (G.rsymm _ _ w2.1) r24 (G.rsymm _ _ r14))
              · exact Or.inr (cyc4 0 1 2 4 (by decide) w0.2 b12 b24 (G.bsymm _ _ b04))
            · exact Or.inr (cyc4 0 2 1 4 (by decide) b02 (G.bsymm _ _ b12) b14 (G.bsymm _ _ b04))
      · rcases G.cover 1 2 (by decide) (by decide) (by decide) with r12|b12
        · rcases G.cover 2 4 (by decide) (by decide) (by decide) with r24|b24
          · rcases G.cover 3 4 (by decide) (by decide) (by decide) with r34|b34
            · exact Or.inl (cyc4 1 2 4 3 (by decide) r12 r24 (G.rsymm _ _ r34) (G.rsymm _ _ r13))
            · rcases G.cover 0 4 (by decide) (by decide) (by decide) with r04|b04
              · exact Or.inl (cyc4 0 1 2 4 (by decide) w0.1 r12 r24 (G.rsymm _ _ r04))
              · exact Or.inr (cyc4 0 2 3 4 (by decide) b02 w2.2 b34 (G.bsymm _ _ b04))
          · rcases G.cover 3 4 (by decide) (by decide) (by decide) with r34|b34
            · rcases G.cover 0 4 (by decide) (by decide) (by decide) with r04|b04
              · exact Or.inl (cyc4 0 1 3 4 (by decide) w0.1 r13 r34 (G.rsymm _ _ r04))
              · exact Or.inr (cyc4 0 3 2 4 (by decide) b03 (G.bsymm _ _ w2.2) b24 (G.bsymm _ _ b04))
            · exact Or.inr (cyc4 0 2 4 3 (by decide) b02 b24 (G.bsymm _ _ b34) (G.bsymm _ _ b03))
        · exact Or.inr (cyc4 0 1 2 3 (by decide) w0.2 b12 w2.2 (G.bsymm _ _ b03))
    · exact Or.inr (cyc4 0 1 3 2 (by decide) w0.2 b13 (G.bsymm _ _ w2.2) (G.bsymm _ _ b02))

theorem seed45 (G : Game 6) : Has 6 4 G.red ∨ Has 6 5 G.blue := by
  have w0 := G.pair (a := 0) (b := 1) (by decide) (by decide) ⟨rfl,by decide⟩
  have w2 := G.pair (a := 2) (b := 3) (by decide) (by decide) ⟨rfl,by decide⟩
  have w4 := G.pair (a := 4) (b := 5) (by decide) (by decide) ⟨rfl,by decide⟩
  rcases G.cover 0 2 (by decide) (by decide) (by decide) with r02|b02
  · rcases G.cover 1 3 (by decide) (by decide) (by decide) with r13|b13
    · exact Or.inl (cyc4 0 1 3 2 (by decide) w0.1 r13 (G.rsymm _ _ w2.1) (G.rsymm _ _ r02))
    · rcases G.cover 0 4 (by decide) (by decide) (by decide) with r04|b04
      · rcases G.cover 2 5 (by decide) (by decide) (by decide) with r25|b25
        · exact Or.inl (cyc4 0 2 5 4 (by decide) r02 r25 (G.rsymm _ _ w4.1) (G.rsymm _ _ r04))
        · rcases G.cover 0 5 (by decide) (by decide) (by decide) with r05|b05
          · rcases G.cover 2 4 (by decide) (by decide) (by decide) with r24|b24
            · exact Or.inl (cyc4 0 2 4 5 (by decide) r02 r24 w4.1 (G.rsymm _ _ r05))
            · rcases G.cover 1 4 (by decide) (by decide) (by decide) with r14|b14
              · exact Or.inl (cyc4 0 1 4 5 (by decide) w0.1 r14 w4.1 (G.rsymm _ _ r05))
              · exact Or.inr (cyc5 1 3 2 5 4 (by decide) b13 (G.bsymm _ _ w2.2) b25 (G.bsymm _ _ w4.2) (G.bsymm _ _ b14))
          · exact Or.inr (cyc5 0 1 3 2 5 (by decide) w0.2 b13 (G.bsymm _ _ w2.2) b25 (G.bsymm _ _ b05))
      · rcases G.cover 2 4 (by decide) (by decide) (by decide) with r24|b24
        · rcases G.cover 0 5 (by decide) (by decide) (by decide) with r05|b05
          · exact Or.inl (cyc4 0 2 4 5 (by decide) r02 r24 w4.1 (G.rsymm _ _ r05))
          · rcases G.cover 2 5 (by decide) (by decide) (by decide) with r25|b25
            · rcases G.cover 3 4 (by decide) (by decide) (by decide) with r34|b34
              · exact Or.inl (cyc4 2 3 4 5 (by decide) w2.1 r34 w4.1 (G.rsymm _ _ r25))
              · exact Or.inr (cyc5 0 1 3 4 5 (by decide) w0.2 b13 b34 w4.2 (G.bsymm _ _ b05))
            · exact Or.inr (cyc5 0 1 3 2 5 (by decide) w0.2 b13 (G.bsymm _ _ w2.2) b25 (G.bsymm _ _ b05))
        · exact Or.inr (cyc5 0 1 3 2 4 (by decide) w0.2 b13 (G.bsymm _ _ w2.2) b24 (G.bsymm _ _ b04))
  · rcases G.cover 1 4 (by decide) (by decide) (by decide) with r14|b14
    · rcases G.cover 0 5 (by decide) (by decide) (by decide) with r05|b05
      · exact Or.inl (cyc4 0 1 4 5 (by decide) w0.1 r14 w4.1 (G.rsymm _ _ r05))
      · rcases G.cover 3 4 (by decide) (by decide) (by decide) with r34|b34
        · rcases G.cover 1 2 (by decide) (by decide) (by decide) with r12|b12
          · exact Or.inl (cyc4 1 2 3 4 (by decide) r12 w2.1 r34 (G.rsymm _ _ r14))
          · rcases G.cover 3 5 (by decide) (by decide) (by decide) with r35|b35
            · rcases G.cover 1 5 (by decide) (by decide) (by decide) with r15|b15
              · exact Or.inl (cyc4 1 4 3 5 (by decide) r14 (G.rsymm _ _ r34) r35 (G.rsymm _ _ r15))
              · rcases G.cover 2 4 (by decide) (by decide) (by decide) with r24|b24
                · exact Or.inl (cyc4 2 3 5 4 (by decide) w2.1 r35 (G.rsymm _ _ w4.1) (G.rsymm _ _ r24))
                · exact Or.inr (cyc5 0 1 2 4 5 (by decide) w0.2 b12 b24 w4.2 (G.bsymm _ _ b05))
            · exact Or.inr (cyc5 0 1 2 3 5 (by decide) w0.2 b12 w2.2 b35 (G.bsymm _ _ b05))
        · exact Or.inr (cyc5 0 2 3 4 5 (by decide) b02 w2.2 b34 w4.2 (G.bsymm _ _ b05))
    · rcases G.cover 2 5 (by decide) (by decide) (by decide) with r25|b25
      · rcases G.cover 3 4 (by decide) (by decide) (by decide) with r34|b34
        · exact Or.inl (cyc4 2 3 4 5 (by decide) w2.1 r34 w4.1 (G.rsymm _ _ r25))
        · exact Or.inr (cyc5 0 1 4 3 2 (by decide) w0.2 b14 (G.bsymm _ _ b34) (G.bsymm _ _ w2.2) (G.bsymm _ _ b02))
      · exact Or.inr (cyc5 0 1 4 5 2 (by decide) w0.2 b14 w4.2 (G.bsymm _ _ b25) (G.bsymm _ _ b02))

end

set_option maxRecDepth 2048
set_option maxHeartbeats 2400000
end WildCycles

/- Triangles -/

namespace WildCycles
variable {n m k s t a b x y : Nat} {E : Adj} {G : Game n}

theorem tri (a b c : Nat) (ha : a < n) (hb : b < n) (hc : c < n)
    (ab : a ≠ b) (bc : b ≠ c) (ca : c ≠ a)
    (p : E a b) (q : E b c) (r : E c a) : Has n 3 E := by
  apply cyc3 a b c _ p q r
  simp [legal, List.range_succ, v3, ha, hb, hc, ab, bc, ca, Ne.symm ab, Ne.symm bc, Ne.symm ca]

theorem sees_pair (no : ¬ Has n 3 G.red) (ha : a < n) (hb : b < n)
    (hx : x < n) (w : Wild a b) (xa : x ≠ a) (xb : x ≠ b) :
    G.blue x a ∨ G.blue x b := by
  rcases G.cover x a hx ha xa with r|u
  · rcases G.cover x b hx hb xb with l|u
    · exact False.elim (no (tri x a b hx ha hb xa w.2 (Ne.symm xb)
        r (G.pair ha hb w).1 (G.rsymm _ _ l)))
    · exact Or.inr u
  · exact Or.inl u

/-- Two disjoint wild pairs have a blue perfect matching across them. -/
theorem crossing (no : ¬ Has n 3 G.red) (ha : a < n) (hb : b < n)
    (hx : x < n) (hy : y < n) (w : Wild a b) (v : Wild x y)
    (xa : x ≠ a) (xb : x ≠ b) (ya : y ≠ a) (yb : y ≠ b) :
    (G.blue x a ∧ G.blue b y) ∨ (G.blue y a ∧ G.blue b x) := by
  by_cases p : G.blue x a
  · by_cases q : G.blue b y
    · exact Or.inl ⟨p,q⟩
    · exact Or.inr ⟨(sees_pair no ha hb hy w ya yb).resolve_right (fun h => q (G.bsymm _ _ h)),
        (sees_pair no hx hy hb v (Ne.symm xb) (Ne.symm yb)).resolve_right q⟩
  · exact Or.inr ⟨G.bsymm _ _ ((sees_pair no hx hy ha v (Ne.symm xa) (Ne.symm ya)).resolve_left
        (fun h => p (G.bsymm _ _ h))),
      G.bsymm _ _ ((sees_pair no ha hb hx w xa xb).resolve_left p)⟩

def Game.skip (J : Game (m+2)) : Game m where
  red a b := J.red (a+2) (b+2)
  blue a b := J.blue (a+2) (b+2)
  rsymm _ _ := J.rsymm _ _
  bsymm _ _ := J.bsymm _ _
  cover a b ha hb ne := J.cover _ _ (by omega) (by omega) (by omega)
  both a b ha hb ne := by
    rw [J.both _ _ (by omega) (by omega) (by omega)]
    unfold Wild; omega

theorem skip_red (J : Game (m+2)) (h : Has m 3 J.skip.red) : Has (m+2) 3 J.red := by
  obtain ⟨c⟩ := h
  refine ⟨⟨fun i => c.v i + 2, c.long,?_,?_,c.link⟩⟩
  · intro i hi; have := c.bound i hi; change c.v i + 2 < m+2; omega
  · intro i j hi hj e; change c.v i + 2 = c.v j + 2 at e; apply c.simple i j hi hj; omega

theorem pair_step (J : Game (m+2)) (no : ¬ Has (m+2) 3 J.red)
    (old : Rooted m m J.skip.blue) : Rooted (m+2) (m+2) J.blue := by
  obtain ⟨c,w⟩ := old
  have hm := c.long
  have low := c.bound 0 (by omega)
  have high := c.bound (m-1) (by omega)
  have w' : Wild (c.v 0 + 2) (c.v (m-1) + 2) := by unfold Wild at *; omega
  have alt := crossing (x := 0) (y := 1) no (by omega) (by omega) (by omega) (by omega)
    w' ⟨rfl,by decide⟩ (by omega) (by omega) (by omega) (by omega)
  have choose : ∃ p q, p < 2 ∧ q < 2 ∧ Wild q p ∧
      J.blue p (c.v 0 + 2) ∧ J.blue (c.v (m-1) + 2) q := by
    rcases alt with a|b
    · exact ⟨0,1,by decide,by decide,⟨rfl,by decide⟩,a⟩
    · exact ⟨1,0,by decide,by decide,⟨rfl,by decide⟩,b⟩
  obtain ⟨p,q,hp,hq,pq,first,last⟩ := choose
  let v := fun i => if i = 0 then p else if i = m+1 then q else c.v (i-1)+2
  have mid : ∀ i, 1 ≤ i → i ≤ m → v i = c.v (i-1)+2 := by
    intro i hi ei
    simp [v,show i ≠ 0 by omega,show i ≠ m+1 by omega]
  have zero : v 0 = p := if_pos rfl
  have endv : v (m+1) = q := by simp [v]
  have bd : ∀ i, i < m+2 → v i < m+2 := by
    intro i hi
    have aux : i ≤ m → c.v (i-1) < m := fun hh => c.bound (i-1) (by omega)
    unfold v
    split
    · omega
    · split <;> omega
  have rules : ∀ i, i < m+2 →
      (i = 0 ∧ v i = p) ∨ (i = m+1 ∧ v i = q) ∨
      (1 ≤ i ∧ i ≤ m ∧ v i = c.v (i-1)+2) := by
    intro i hi
    unfold v; split
    · omega
    · split <;> omega
  have simpV : ∀ i j, i < m+2 → j < m+2 → v i = v j → i = j := by
    intro i j hi hj eq
    have a1 := rules i hi
    have a2 := rules j hj
    have ne := pq.2
    by_cases same : i = j
    · exact same
    have := c.simple (i-1) (j-1) (by omega) (by omega) (by omega)
    omega
  have link : ∀ i, i < m+2 → J.blue (v i) (v (step (m+2) i)) := by
    intro i hi
    by_cases a : i = 0
    · rw [a,zero,show step (m+2) 0 = 1 by unfold step; split <;> omega,mid 1 (by omega) (by omega)]
      exact first
    by_cases b : i = m+1
    · rw [b,endv,show step (m+2) (m+1) = 0 by unfold step; split <;> omega,zero]
      exact (J.pair (by omega) (by omega) pq).2
    rw [mid i (by omega) (by omega),show step (m+2) i = i+1 by unfold step; split <;> omega]
    by_cases d : i = m
    · rw [d,endv]; exact last
    rw [mid (i+1) (by omega) (by omega)]
    have z := c.link (i-1) (by omega)
    rw [show step m (i-1) = i+1-1 by unfold step; split <;> omega] at z
    exact z
  refine ⟨⟨v,by omega,bd,simpV,link⟩,?_⟩
  change Wild (v (m+2-1)) (v 0)
  rw [show m+2-1 = m+1 by omega,endv,zero]
  exact pq

theorem rooted_all (ht : 4 ≤ t) (J : Game t) (no : ¬ Has t 3 J.red) :
    Rooted t t J.blue := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases h : t = 4
    · subst t; exact (seed34 J).resolve_left no
    by_cases h' : t = 5
    · subst t; exact (seed35 J).resolve_left no
    obtain ⟨m,rfl⟩ : ∃ m, t = m+2 := ⟨t-2,by omega⟩
    exact pair_step J no (ih m (by omega) (by omega) J.skip (fun r => no (skip_red J r)))

theorem triangle_row (ht : 4 ≤ t) : Exact 3 t t := by
  have eq : target 3 t = t := by unfold target thirds; split <;> omega
  have up : Forces t 3 t := by
    intro J
    by_cases h : Has t 3 J.red
    · exact Or.inl h
    · obtain ⟨c,_⟩ := rooted_all ht J h
      exact Or.inr ⟨c⟩
  exact ⟨up, fun l h => lower (s:=3) (t:=t) (by decide) (by omega) l (by omega)⟩

end WildCycles

namespace WildCycles

/-- Two bipartitions of K4. Their common edges are the prescribed pairs. -/
def fourGame : Game 4 where
  red a b := a%2 ≠ b%2
  blue a b := (a%2 + a/2)%2 ≠ (b%2 + b/2)%2
  rsymm _ _ := fun h => Ne.symm h
  bsymm _ _ := fun h => Ne.symm h
  cover a b ha hb ne := by omega
  both a b ha hb ne := by unfold Wild; omega

theorem two_parts (f : Nat → Nat) :
    ¬ Has 4 3 (fun a b => f a % 2 ≠ f b % 2) := by
  intro h
  obtain ⟨c⟩ := h
  have ab : f (c.v 0) % 2 ≠ f (c.v 1) % 2 := c.link 0 (by decide)
  have bc : f (c.v 1) % 2 ≠ f (c.v 2) % 2 := c.link 1 (by decide)
  have ca : f (c.v 2) % 2 ≠ f (c.v 0) % 2 := c.link 2 (by decide)
  omega

theorem triangles : Exact 3 3 5 := by
  refine ⟨seed33,?_⟩
  intro l hl H
  rcases H.mono (show l ≤ 4 by omega) fourGame with r|b
  · exact two_parts (fun a => a) r
  · exact two_parts (fun a => a%2 + a/2) b

end WildCycles
/- Cycle constructors for the subsequent rows. -/

namespace WildCycles
variable {n : Nat} {E : Adj}

set_option maxHeartbeats 200000000
set_option maxRecDepth 8192


def v8 (a b c d e f g h : Nat) (i : Nat) : Nat :=
  if i = 0 then a else if i = 1 then b else if i = 2 then c else if i = 3 then d else if i = 4 then e else if i = 5 then f else if i = 6 then g else h
theorem cyc8 (a b c d e f g h : Nat) (ok : legal n 8 (v8 a b c d e f g h) = true)
    (h0 : E a b) (h1 : E b c) (h2 : E c d) (h3 : E d e) (h4 : E e f) (h5 : E f g) (h6 : E g h) (h7 : E h a) :
    Has n 8 E := by
  refine ⟨shortTour (v8 a b c d e f g h) ok (by decide) ?_⟩
  intro i hi
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7

def v9 (a b c d e f g h j : Nat) (i : Nat) : Nat :=
  if i = 0 then a else if i = 1 then b else if i = 2 then c else if i = 3 then d else if i = 4 then e else if i = 5 then f else if i = 6 then g else if i = 7 then h else j
theorem cyc9 (a b c d e f g h j : Nat) (ok : legal n 9 (v9 a b c d e f g h j) = true)
    (h0 : E a b) (h1 : E b c) (h2 : E c d) (h3 : E d e) (h4 : E e f) (h5 : E f g) (h6 : E g h) (h7 : E h j) (h8 : E j a) :
    Has n 9 E := by
  refine ⟨shortTour (v9 a b c d e f g h j) ok (by decide) ?_⟩
  intro i hi
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7
  · exact h8

theorem four_row {t : Nat} (ht : 4≤t) : Exact 4 t (t+1) := by
  refine Short.row (.inl rfl) ?_ ht
  intro b low high
  rcases (show b=4 ∨ b=5 by omega) with rfl|rfl
  · exact seed44
  · exact seed45

end WildCycles

namespace WildCycles
variable {n m k s t p : Nat} {G : Game n} {E : Adj}

def answer (s t : Nat) : Nat := target s t + (if s = 3 ∧ t = 3 then 1 else 0)

def FullFormula : Prop :=
  ∀ s t, 3 ≤ s → s ≤ t → Exact s t (answer s t)

theorem all_lowers (hs : 3 ≤ s) (ht : s ≤ t) (l : Nat) (hl : l < answer s t) :
    ¬ Forces l s t := by
  unfold answer at hl
  split at hl
  · rename_i h
    obtain ⟨rfl,rfl⟩ := h
    exact triangles.2 l hl
  · exact lower hs ht l hl


end WildCycles
