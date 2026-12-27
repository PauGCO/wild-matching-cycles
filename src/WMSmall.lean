import WMCore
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

theorem seed46 (G : Game 7) : Has 7 4 G.red ∨ Has 7 6 G.blue := by
  have w0 := G.pair (a := 0) (b := 1) (by decide) (by decide) ⟨rfl,by decide⟩
  have w2 := G.pair (a := 2) (b := 3) (by decide) (by decide) ⟨rfl,by decide⟩
  have w4 := G.pair (a := 4) (b := 5) (by decide) (by decide) ⟨rfl,by decide⟩
  rcases G.cover 0 2 (by decide) (by decide) (by decide) with r02|b02
  · rcases G.cover 1 3 (by decide) (by decide) (by decide) with r13|b13
    · exact Or.inl (cyc4 0 1 3 2 (by decide) w0.1 r13 (G.rsymm _ _ w2.1) (G.rsymm _ _ r02))
    · rcases G.cover 0 4 (by decide) (by decide) (by decide) with r04|b04
      · rcases G.cover 2 5 (by decide) (by decide) (by decide) with r25|b25
        · exact Or.inl (cyc4 0 2 5 4 (by decide) r02 r25 (G.rsymm _ _ w4.1) (G.rsymm _ _ r04))
        · rcases G.cover 3 4 (by decide) (by decide) (by decide) with r34|b34
          · exact Or.inl (cyc4 0 2 3 4 (by decide) r02 w2.1 r34 (G.rsymm _ _ r04))
          · rcases G.cover 1 5 (by decide) (by decide) (by decide) with r15|b15
            · exact Or.inl (cyc4 0 1 5 4 (by decide) w0.1 r15 (G.rsymm _ _ w4.1) (G.rsymm _ _ r04))
            · rcases G.cover 0 6 (by decide) (by decide) (by decide) with r06|b06
              · rcases G.cover 3 6 (by decide) (by decide) (by decide) with r36|b36
                · exact Or.inl (cyc4 0 2 3 6 (by decide) r02 w2.1 r36 (G.rsymm _ _ r06))
                · rcases G.cover 5 6 (by decide) (by decide) (by decide) with r56|b56
                  · exact Or.inl (cyc4 0 4 5 6 (by decide) r04 w4.1 r56 (G.rsymm _ _ r06))
                  · rcases G.cover 2 4 (by decide) (by decide) (by decide) with r24|b24
                    · rcases G.cover 2 6 (by decide) (by decide) (by decide) with r26|b26
                      · exact Or.inl (cyc4 0 4 2 6 (by decide) r04 (G.rsymm _ _ r24) r26 (G.rsymm _ _ r06))
                      · rcases G.cover 1 4 (by decide) (by decide) (by decide) with r14|b14
                        · exact Or.inl (cyc4 0 1 4 2 (by decide) w0.1 r14 (G.rsymm _ _ r24) (G.rsymm _ _ r02))
                        · exact Or.inr (cyc6 1 3 2 6 5 4 (by decide) b13 (G.bsymm _ _ w2.2) b26 (G.bsymm _ _ b56) (G.bsymm _ _ w4.2) (G.bsymm _ _ b14))
                    · rcases G.cover 1 6 (by decide) (by decide) (by decide) with r16|b16
                      · rcases G.cover 1 2 (by decide) (by decide) (by decide) with r12|b12
                        · exact Or.inl (cyc4 0 2 1 6 (by decide) r02 (G.rsymm _ _ r12) r16 (G.rsymm _ _ r06))
                        · exact Or.inr (cyc6 1 2 4 3 6 5 (by decide) b12 b24 (G.bsymm _ _ b34) b36 (G.bsymm _ _ b56) (G.bsymm _ _ b15))
                      · exact Or.inr (cyc6 1 3 2 4 5 6 (by decide) b13 (G.bsymm _ _ w2.2) b24 w4.2 b56 (G.bsymm _ _ b16))
              · rcases G.cover 3 6 (by decide) (by decide) (by decide) with r36|b36
                · rcases G.cover 5 6 (by decide) (by decide) (by decide) with r56|b56
                  · rcases G.cover 2 6 (by decide) (by decide) (by decide) with r26|b26
                    · rcases G.cover 2 4 (by decide) (by decide) (by decide) with r24|b24
                      · exact Or.inl (cyc4 2 4 5 6 (by decide) r24 w4.1 r56 (G.rsymm _ _ r26))
                      · rcases G.cover 4 6 (by decide) (by decide) (by decide) with r46|b46
                        · exact Or.inl (cyc4 0 2 6 4 (by decide) r02 r26 (G.rsymm _ _ r46) (G.rsymm _ _ r04))
                        · exact Or.inr (cyc6 0 1 3 2 4 6 (by decide) w0.2 b13 (G.bsymm _ _ w2.2) b24 b46 (G.bsymm _ _ b06))
                    · rcases G.cover 4 6 (by decide) (by decide) (by decide) with r46|b46
                      · rcases G.cover 0 3 (by decide) (by decide) (by decide) with r03|b03
                        · exact Or.inl (cyc4 0 3 6 4 (by decide) r03 r36 (G.rsymm _ _ r46) (G.rsymm _ _ r04))
                        · exact Or.inr (cyc6 0 3 1 5 2 6 (by decide) b03 (G.bsymm _ _ b13) b15 (G.bsymm _ _ b25) b26 (G.bsymm _ _ b06))
                      · exact Or.inr (cyc6 1 3 2 6 4 5 (by decide) b13 (G.bsymm _ _ w2.2) b26 (G.bsymm _ _ b46) w4.2 (G.bsymm _ _ b15))
                  · exact Or.inr (cyc6 0 1 3 2 5 6 (by decide) w0.2 b13 (G.bsymm _ _ w2.2) b25 b56 (G.bsymm _ _ b06))
                · exact Or.inr (cyc6 0 1 5 2 3 6 (by decide) w0.2 b15 (G.bsymm _ _ b25) w2.2 b36 (G.bsymm _ _ b06))
      · rcases G.cover 2 5 (by decide) (by decide) (by decide) with r25|b25
        · rcases G.cover 1 5 (by decide) (by decide) (by decide) with r15|b15
          · exact Or.inl (cyc4 0 1 5 2 (by decide) w0.1 r15 (G.rsymm _ _ r25) (G.rsymm _ _ r02))
          · rcases G.cover 3 4 (by decide) (by decide) (by decide) with r34|b34
            · exact Or.inl (cyc4 2 3 4 5 (by decide) w2.1 r34 w4.1 (G.rsymm _ _ r25))
            · rcases G.cover 2 6 (by decide) (by decide) (by decide) with r26|b26
              · rcases G.cover 1 6 (by decide) (by decide) (by decide) with r16|b16
                · exact Or.inl (cyc4 0 1 6 2 (by decide) w0.1 r16 (G.rsymm _ _ r26) (G.rsymm _ _ r02))
                · rcases G.cover 4 6 (by decide) (by decide) (by decide) with r46|b46
                  · exact Or.inl (cyc4 2 5 4 6 (by decide) r25 (G.rsymm _ _ w4.1) r46 (G.rsymm _ _ r26))
                  · rcases G.cover 0 5 (by decide) (by decide) (by decide) with r05|b05
                    · rcases G.cover 0 6 (by decide) (by decide) (by decide) with r06|b06
                      · exact Or.inl (cyc4 0 5 2 6 (by decide) r05 (G.rsymm _ _ r25) r26 (G.rsymm _ _ r06))
                      · rcases G.cover 3 5 (by decide) (by decide) (by decide) with r35|b35
                        · exact Or.inl (cyc4 0 2 3 5 (by decide) r02 w2.1 r35 (G.rsymm _ _ r05))
                        · exact Or.inr (cyc6 0 1 3 5 4 6 (by decide) w0.2 b13 b35 (G.bsymm _ _ w4.2) b46 (G.bsymm _ _ b06))
                    · rcases G.cover 3 6 (by decide) (by decide) (by decide) with r36|b36
                      · rcases G.cover 0 3 (by decide) (by decide) (by decide) with r03|b03
                        · exact Or.inl (cyc4 0 2 6 3 (by decide) r02 r26 (G.rsymm _ _ r36) (G.rsymm _ _ r03))
                        · exact Or.inr (cyc6 0 3 1 6 4 5 (by decide) b03 (G.bsymm _ _ b13) b16 (G.bsymm _ _ b46) w4.2 (G.bsymm _ _ b05))
                      · exact Or.inr (cyc6 0 1 3 6 4 5 (by decide) w0.2 b13 b36 (G.bsymm _ _ b46) w4.2 (G.bsymm _ _ b05))
              · rcases G.cover 1 6 (by decide) (by decide) (by decide) with r16|b16
                · rcases G.cover 4 6 (by decide) (by decide) (by decide) with r46|b46
                  · rcases G.cover 0 6 (by decide) (by decide) (by decide) with r06|b06
                    · rcases G.cover 0 5 (by decide) (by decide) (by decide) with r05|b05
                      · exact Or.inl (cyc4 0 5 4 6 (by decide) r05 (G.rsymm _ _ w4.1) r46 (G.rsymm _ _ r06))
                      · rcases G.cover 5 6 (by decide) (by decide) (by decide) with r56|b56
                        · exact Or.inl (cyc4 0 2 5 6 (by decide) r02 r25 r56 (G.rsymm _ _ r06))
                        · exact Or.inr (cyc6 0 1 3 2 6 5 (by decide) w0.2 b13 (G.bsymm _ _ w2.2) b26 (G.bsymm _ _ b56) (G.bsymm _ _ b05))
                    · rcases G.cover 5 6 (by decide) (by decide) (by decide) with r56|b56
                      · rcases G.cover 1 2 (by decide) (by decide) (by decide) with r12|b12
                        · exact Or.inl (cyc4 1 2 5 6 (by decide) r12 r25 r56 (G.rsymm _ _ r16))
                        · exact Or.inr (cyc6 0 4 3 1 2 6 (by decide) b04 (G.bsymm _ _ b34) (G.bsymm _ _ b13) b12 b26 (G.bsymm _ _ b06))
                      · exact Or.inr (cyc6 0 1 3 4 5 6 (by decide) w0.2 b13 b34 w4.2 b56 (G.bsymm _ _ b06))
                  · exact Or.inr (cyc6 0 1 3 2 6 4 (by decide) w0.2 b13 (G.bsymm _ _ w2.2) b26 (G.bsymm _ _ b46) (G.bsymm _ _ b04))
                · exact Or.inr (cyc6 0 1 6 2 3 4 (by decide) w0.2 b16 (G.bsymm _ _ b26) w2.2 b34 (G.bsymm _ _ b04))
        · exact Or.inr (cyc6 0 1 3 2 5 4 (by decide) w0.2 b13 (G.bsymm _ _ w2.2) b25 (G.bsymm _ _ w4.2) (G.bsymm _ _ b04))
  · rcases G.cover 0 3 (by decide) (by decide) (by decide) with r03|b03
    · rcases G.cover 1 2 (by decide) (by decide) (by decide) with r12|b12
      · exact Or.inl (cyc4 0 1 2 3 (by decide) w0.1 r12 w2.1 (G.rsymm _ _ r03))
      · rcases G.cover 3 4 (by decide) (by decide) (by decide) with r34|b34
        · rcases G.cover 0 5 (by decide) (by decide) (by decide) with r05|b05
          · exact Or.inl (cyc4 0 3 4 5 (by decide) r03 r34 w4.1 (G.rsymm _ _ r05))
          · rcases G.cover 1 4 (by decide) (by decide) (by decide) with r14|b14
            · exact Or.inl (cyc4 0 1 4 3 (by decide) w0.1 r14 (G.rsymm _ _ r34) (G.rsymm _ _ r03))
            · rcases G.cover 3 5 (by decide) (by decide) (by decide) with r35|b35
              · rcases G.cover 0 4 (by decide) (by decide) (by decide) with r04|b04
                · exact Or.inl (cyc4 0 3 5 4 (by decide) r03 r35 (G.rsymm _ _ w4.1) (G.rsymm _ _ r04))
                · rcases G.cover 1 3 (by decide) (by decide) (by decide) with r13|b13
                  · rcases G.cover 1 5 (by decide) (by decide) (by decide) with r15|b15
                    · exact Or.inl (cyc4 0 1 5 3 (by decide) w0.1 r15 (G.rsymm _ _ r35) (G.rsymm _ _ r03))
                    · rcases G.cover 4 6 (by decide) (by decide) (by decide) with r46|b46
                      · rcases G.cover 5 6 (by decide) (by decide) (by decide) with r56|b56
                        · exact Or.inl (cyc4 3 4 6 5 (by decide) r34 r46 (G.rsymm _ _ r56) (G.rsymm _ _ r35))
                        · rcases G.cover 2 6 (by decide) (by decide) (by decide) with r26|b26
                          · exact Or.inl (cyc4 2 3 4 6 (by decide) w2.1 r34 r46 (G.rsymm _ _ r26))
                          · exact Or.inr (cyc6 0 1 2 6 5 4 (by decide) w0.2 b12 b26 (G.bsymm _ _ b56) (G.bsymm _ _ w4.2) (G.bsymm _ _ b04))
                      · rcases G.cover 2 6 (by decide) (by decide) (by decide) with r26|b26
                        · rcases G.cover 3 6 (by decide) (by decide) (by decide) with r36|b36
                          · rcases G.cover 5 6 (by decide) (by decide) (by decide) with r56|b56
                            · exact Or.inl (cyc4 2 3 5 6 (by decide) w2.1 r35 r56 (G.rsymm _ _ r26))
                            · exact Or.inr (cyc6 0 2 1 4 6 5 (by decide) b02 (G.bsymm _ _ b12) b14 b46 (G.bsymm _ _ b56) (G.bsymm _ _ b05))
                          · exact Or.inr (cyc6 0 1 2 3 6 4 (by decide) w0.2 b12 w2.2 b36 (G.bsymm _ _ b46) (G.bsymm _ _ b04))
                        · exact Or.inr (cyc6 0 1 2 6 4 5 (by decide) w0.2 b12 b26 (G.bsymm _ _ b46) w4.2 (G.bsymm _ _ b05))
                  · exact Or.inr (cyc6 0 2 3 1 4 5 (by decide) b02 w2.2 (G.bsymm _ _ b13) b14 w4.2 (G.bsymm _ _ b05))
              · exact Or.inr (cyc6 0 1 4 5 3 2 (by decide) w0.2 b14 w4.2 (G.bsymm _ _ b35) (G.bsymm _ _ w2.2) (G.bsymm _ _ b02))
        · rcases G.cover 0 5 (by decide) (by decide) (by decide) with r05|b05
          · rcases G.cover 1 5 (by decide) (by decide) (by decide) with r15|b15
            · rcases G.cover 3 5 (by decide) (by decide) (by decide) with r35|b35
              · exact Or.inl (cyc4 0 1 5 3 (by decide) w0.1 r15 (G.rsymm _ _ r35) (G.rsymm _ _ r03))
              · rcases G.cover 0 4 (by decide) (by decide) (by decide) with r04|b04
                · exact Or.inl (cyc4 0 1 5 4 (by decide) w0.1 r15 (G.rsymm _ _ w4.1) (G.rsymm _ _ r04))
                · exact Or.inr (cyc6 0 1 2 3 5 4 (by decide) w0.2 b12 w2.2 b35 (G.bsymm _ _ w4.2) (G.bsymm _ _ b04))
            · exact Or.inr (cyc6 0 1 5 4 3 2 (by decide) w0.2 b15 (G.bsymm _ _ w4.2) (G.bsymm _ _ b34) (G.bsymm _ _ w2.2) (G.bsymm _ _ b02))
          · exact Or.inr (cyc6 0 1 2 3 4 5 (by decide) w0.2 b12 w2.2 b34 w4.2 (G.bsymm _ _ b05))
    · rcases G.cover 1 4 (by decide) (by decide) (by decide) with r14|b14
      · rcases G.cover 0 5 (by decide) (by decide) (by decide) with r05|b05
        · exact Or.inl (cyc4 0 1 4 5 (by decide) w0.1 r14 w4.1 (G.rsymm _ _ r05))
        · rcases G.cover 4 6 (by decide) (by decide) (by decide) with r46|b46
          · rcases G.cover 0 6 (by decide) (by decide) (by decide) with r06|b06
            · exact Or.inl (cyc4 0 1 4 6 (by decide) w0.1 r14 r46 (G.rsymm _ _ r06))
            · rcases G.cover 2 4 (by decide) (by decide) (by decide) with r24|b24
              · rcases G.cover 1 3 (by decide) (by decide) (by decide) with r13|b13
                · exact Or.inl (cyc4 1 3 2 4 (by decide) r13 (G.rsymm _ _ w2.1) r24 (G.rsymm _ _ r14))
                · rcases G.cover 3 6 (by decide) (by decide) (by decide) with r36|b36
                  · exact Or.inl (cyc4 2 3 6 4 (by decide) w2.1 r36 (G.rsymm _ _ r46) (G.rsymm _ _ r24))
                  · rcases G.cover 1 5 (by decide) (by decide) (by decide) with r15|b15
                    · rcases G.cover 1 2 (by decide) (by decide) (by decide) with r12|b12
                      · exact Or.inl (cyc4 1 2 4 5 (by decide) r12 r24 w4.1 (G.rsymm _ _ r15))
                      · rcases G.cover 5 6 (by decide) (by decide) (by decide) with r56|b56
                        · exact Or.inl (cyc4 1 4 6 5 (by decide) r14 r46 (G.rsymm _ _ r56) (G.rsymm _ _ r15))
                        · exact Or.inr (cyc6 0 1 2 3 6 5 (by decide) w0.2 b12 w2.2 b36 (G.bsymm _ _ b56) (G.bsymm _ _ b05))
                    · rcases G.cover 2 5 (by decide) (by decide) (by decide) with r25|b25
                      · rcases G.cover 5 6 (by decide) (by decide) (by decide) with r56|b56
                        · exact Or.inl (cyc4 2 4 6 5 (by decide) r24 r46 (G.rsymm _ _ r56) (G.rsymm _ _ r25))
                        · exact Or.inr (cyc6 0 1 5 6 3 2 (by decide) w0.2 b15 b56 (G.bsymm _ _ b36) (G.bsymm _ _ w2.2) (G.bsymm _ _ b02))
                      · exact Or.inr (cyc6 0 1 5 2 3 6 (by decide) w0.2 b15 (G.bsymm _ _ b25) w2.2 b36 (G.bsymm _ _ b06))
              · rcases G.cover 1 5 (by decide) (by decide) (by decide) with r15|b15
                · rcases G.cover 5 6 (by decide) (by decide) (by decide) with r56|b56
                  · exact Or.inl (cyc4 1 4 6 5 (by decide) r14 r46 (G.rsymm _ _ r56) (G.rsymm _ _ r15))
                  · exact Or.inr (cyc6 0 3 2 4 5 6 (by decide) b03 (G.bsymm _ _ w2.2) b24 w4.2 b56 (G.bsymm _ _ b06))
                · exact Or.inr (cyc6 0 1 5 4 2 3 (by decide) w0.2 b15 (G.bsymm _ _ w4.2) (G.bsymm _ _ b24) w2.2 (G.bsymm _ _ b03))
          · rcases G.cover 2 6 (by decide) (by decide) (by decide) with r26|b26
            · rcases G.cover 3 6 (by decide) (by decide) (by decide) with r36|b36
              · rcases G.cover 1 6 (by decide) (by decide) (by decide) with r16|b16
                · rcases G.cover 5 6 (by decide) (by decide) (by decide) with r56|b56
                  · exact Or.inl (cyc4 1 4 5 6 (by decide) r14 w4.1 r56 (G.rsymm _ _ r16))
                  · rcases G.cover 2 4 (by decide) (by decide) (by decide) with r24|b24
                    · exact Or.inl (cyc4 1 4 2 6 (by decide) r14 (G.rsymm _ _ r24) r26 (G.rsymm _ _ r16))
                    · exact Or.inr (cyc6 0 3 2 4 6 5 (by decide) b03 (G.bsymm _ _ w2.2) b24 b46 (G.bsymm _ _ b56) (G.bsymm _ _ b05))
                · rcases G.cover 2 4 (by decide) (by decide) (by decide) with r24|b24
                  · rcases G.cover 3 4 (by decide) (by decide) (by decide) with r34|b34
                    · exact Or.inl (cyc4 2 4 3 6 (by decide) r24 (G.rsymm _ _ r34) r36 (G.rsymm _ _ r26))
                    · exact Or.inr (cyc6 0 1 6 4 3 2 (by decide) w0.2 b16 (G.bsymm _ _ b46) (G.bsymm _ _ b34) (G.bsymm _ _ w2.2) (G.bsymm _ _ b02))
                  · exact Or.inr (cyc6 0 1 6 4 2 3 (by decide) w0.2 b16 (G.bsymm _ _ b46) (G.bsymm _ _ b24) w2.2 (G.bsymm _ _ b03))
              · exact Or.inr (cyc6 0 2 3 6 4 5 (by decide) b02 w2.2 b36 (G.bsymm _ _ b46) w4.2 (G.bsymm _ _ b05))
            · exact Or.inr (cyc6 0 3 2 6 4 5 (by decide) b03 (G.bsymm _ _ w2.2) b26 (G.bsymm _ _ b46) w4.2 (G.bsymm _ _ b05))
      · rcases G.cover 2 5 (by decide) (by decide) (by decide) with r25|b25
        · rcases G.cover 3 5 (by decide) (by decide) (by decide) with r35|b35
          · rcases G.cover 2 4 (by decide) (by decide) (by decide) with r24|b24
            · exact Or.inl (cyc4 2 3 5 4 (by decide) w2.1 r35 (G.rsymm _ _ w4.1) (G.rsymm _ _ r24))
            · rcases G.cover 1 5 (by decide) (by decide) (by decide) with r15|b15
              · rcases G.cover 1 3 (by decide) (by decide) (by decide) with r13|b13
                · exact Or.inl (cyc4 1 3 2 5 (by decide) r13 (G.rsymm _ _ w2.1) r25 (G.rsymm _ _ r15))
                · rcases G.cover 0 5 (by decide) (by decide) (by decide) with r05|b05
                  · rcases G.cover 1 2 (by decide) (by decide) (by decide) with r12|b12
                    · exact Or.inl (cyc4 0 1 2 5 (by decide) w0.1 r12 r25 (G.rsymm _ _ r05))
                    · rcases G.cover 0 6 (by decide) (by decide) (by decide) with r06|b06
                      · rcases G.cover 5 6 (by decide) (by decide) (by decide) with r56|b56
                        · exact Or.inl (cyc4 0 1 5 6 (by decide) w0.1 r15 r56 (G.rsymm _ _ r06))
                        · rcases G.cover 3 6 (by decide) (by decide) (by decide) with r36|b36
                          · exact Or.inl (cyc4 0 5 3 6 (by decide) r05 (G.rsymm _ _ r35) r36 (G.rsymm _ _ r06))
                          · exact Or.inr (cyc6 0 1 4 5 6 3 (by decide) w0.2 b14 w4.2 b56 (G.bsymm _ _ b36) (G.bsymm _ _ b03))
                      · rcases G.cover 4 6 (by decide) (by decide) (by decide) with r46|b46
                        · rcases G.cover 5 6 (by decide) (by decide) (by decide) with r56|b56
                          · rcases G.cover 3 6 (by decide) (by decide) (by decide) with r36|b36
                            · exact Or.inl (cyc4 2 3 6 5 (by decide) w2.1 r36 (G.rsymm _ _ r56) (G.rsymm _ _ r25))
                            · exact Or.inr (cyc6 0 1 4 2 3 6 (by decide) w0.2 b14 (G.bsymm _ _ b24) w2.2 b36 (G.bsymm _ _ b06))
                          · exact Or.inr (cyc6 0 1 2 4 5 6 (by decide) w0.2 b12 b24 w4.2 b56 (G.bsymm _ _ b06))
                        · exact Or.inr (cyc6 0 1 3 2 4 6 (by decide) w0.2 b13 (G.bsymm _ _ w2.2) b24 b46 (G.bsymm _ _ b06))
                  · exact Or.inr (cyc6 0 1 3 2 4 5 (by decide) w0.2 b13 (G.bsymm _ _ w2.2) b24 w4.2 (G.bsymm _ _ b05))
              · exact Or.inr (cyc6 0 1 5 4 2 3 (by decide) w0.2 b15 (G.bsymm _ _ w4.2) (G.bsymm _ _ b24) w2.2 (G.bsymm _ _ b03))
          · exact Or.inr (cyc6 0 1 4 5 3 2 (by decide) w0.2 b14 w4.2 (G.bsymm _ _ b35) (G.bsymm _ _ w2.2) (G.bsymm _ _ b02))
        · exact Or.inr (cyc6 0 1 4 5 2 3 (by decide) w0.2 b14 w4.2 (G.bsymm _ _ b25) w2.2 (G.bsymm _ _ b03))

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

namespace WildCycles
variable {n m k s t x i j : Nat} {G : Game n} {E : Adj}


theorem four_step (ht : 7 ≤ t) (G : Game (t+1)) (c : Tour (t+1) (t-1) G.blue)
    (no : ¬ Has (t+1) t G.blue) : Has (t+1) 4 G.red := by
  have stop : Stuck G c := by
    rintro ⟨d,_⟩
    apply no
    have a : Has (t+1) (t-1+1) G.blue := ⟨d⟩
    rwa [show t-1+1 = t by omega] at a
  apply Classical.byContradiction
  intro nr
  obtain ⟨f,hf,inj⟩ := c.outsiders (k:=2) (by decide) (by omega)
  let x := f 0
  let y := f 1
  have hx : c.Out x := hf 0 (by decide)
  have hy : c.Out y := hf 1 (by decide)
  have xy : x ≠ y := fun e => (by decide : (0:Nat) ≠ 1) (inj 0 1 (by decide) (by decide) e)
  have small := (mask_bound (by decide) nr c stop hx).add (mask_bound (by decide) nr c stop hy)
  let R := fun i => i < t-1 ∧ G.red x (c.v i) ∧ G.red y (c.v i)
  have pick : Picks 2 R := by
    rcases pick_or_cover 1 R with a|b
    · exact a
    obtain ⟨i,hi,miss⟩ := (small.add b).miss (n:=t-1) (by omega)
    have l := (G.cover _ _ hx.1 (c.bound i hi) (hx.2 i hi)).resolve_right
      (fun p => miss (Or.inl (Or.inl ⟨hi,p⟩)))
    have r := (G.cover _ _ hy.1 (c.bound i hi) (hy.2 i hi)).resolve_right
      (fun p => miss (Or.inl (Or.inr ⟨hi,p⟩)))
    exact False.elim (miss (Or.inr ⟨hi,l,r⟩))
  obtain ⟨g,hg,distinct⟩ := pick
  obtain ⟨hi,xi,yi⟩ := hg 0 (by decide)
  obtain ⟨hj,xj,yj⟩ := hg 1 (by decide)
  have uv : c.v (g 0) ≠ c.v (g 1) := fun e => (by decide : (0:Nat) ≠ 1)
    (distinct 0 1 (by decide) (by decide) (c.simple _ _ hi hj e))
  apply nr
  apply cyc4 x (c.v (g 0)) y (c.v (g 1)) _ xi (G.rsymm _ _ yi) yj (G.rsymm _ _ xj)
  have xu := hx.2 _ hi
  have xv := hx.2 _ hj
  have yu := hy.2 _ hi
  have yv := hy.2 _ hj
  simp [legal,List.range_succ,v4,hx.1,hy.1,c.bound _ hi,c.bound _ hj,
    xy,xu,xv,yu,yv,uv,Ne.symm xy,Ne.symm xu,Ne.symm xv,Ne.symm yu,Ne.symm yv,Ne.symm uv]

theorem four_row (ht : 4 ≤ t) : Exact 4 t (t+1) := by
  have up : Forces (t+1) 4 t := by
    induction t using Nat.strongRecOn with
    | ind t ih =>
      by_cases a : t = 4
      · subst t; exact seed44
      by_cases b : t = 5
      · subst t; exact seed45
      by_cases d : t = 6
      · subst t; exact seed46
      intro J
      by_cases k : Has (t+1) t J.blue
      · exact Or.inr k
      left
      rcases (ih (t-1) (by omega) (by omega)).mono (show t-1+1 ≤ t+1 by omega) J with r|z
      · exact r
      · obtain ⟨c⟩ := z
        exact four_step (by omega) J c k
  refine ⟨up,?_⟩
  intro l hl
  apply lower (by decide) ht
  unfold target thirds
  split <;> omega

end WildCycles

namespace WildCycles
variable {n m k s t a b : Nat} {G : Game n}


/-- The extra wild edge needed for a five-cycle. Choose an oriented pair
    with one red end at x and the other red end at y. -/
theorem five_pair (hm : 9 ≤ m) (c : Tour n m G.blue)
    (matched : ∀ i, i < m → mate (c.v i) < n) (room : n ≤ m+2)
    {x y : Nat} (hx : c.Out x) (hy : c.Out y)
    (left : Covered 3 (Mask G c x)) (right : Covered 3 (Mask G c y)) :
    ∃ i j, i < m ∧ j < m ∧ i ≠ j ∧ G.red x (c.v i) ∧
        G.red (c.v i) (c.v j) ∧ G.red y (c.v j) := by
  have bad := ((left.map c.v).add (right.map (fun j => mate (c.v j)))).add
    ((c.outside_cover room).map mate)
  obtain ⟨i,hi,miss⟩ := bad.escape (p:=m) (by omega) c.v c.simple
  have back := mate_back (c.v i)
  have inside : InTour c (mate (c.v i)) := by
    apply Classical.byContradiction
    intro no
    have out : c.Out (mate (c.v i)) := ⟨matched i hi,fun j hj e => no ⟨j,hj,e.symm⟩⟩
    exact miss (Or.inr ⟨_,out,back⟩)
  obtain ⟨j,hj,eq⟩ := inside
  have wild : Wild (c.v i) (c.v j) := by rw [eq]; exact has_mate _
  have red := (G.pair (c.bound i hi) (c.bound j hj) wild).1
  have ne : i ≠ j := fun h => wild.2 (congrArg c.v h)
  refine ⟨i,j,hi,hj,ne,?_,red,?_⟩
  · exact G.otherwise hx.1 (c.bound i hi) (hx.2 i hi)
      (fun blue => miss (Or.inl (Or.inl ⟨i,⟨hi,blue⟩,rfl⟩)))
  · have eq' : mate (c.v j) = c.v i := by rw [eq,back]
    exact G.otherwise hy.1 (c.bound j hj) (hy.2 j hj)
      (fun blue => miss (Or.inl (Or.inr ⟨j,⟨hj,blue⟩,eq'⟩)))

theorem five_step (ht : 10 ≤ t) (G : Game (t+1))
    (old : Has (evenPart (t+1)) (t-1) G.blue) (no : ¬ Has (t+1) t G.blue) :
    Has (t+1) 5 G.red := by
  obtain ⟨d⟩ := old
  have le : evenPart (t+1) ≤ t+1 := Nat.sub_le _ _
  let c : Tour (t+1) (t-1) G.blue :=
    ⟨d.v,d.long,fun i hi => Nat.lt_of_lt_of_le (d.bound i hi) le,d.simple,d.link⟩
  have matched : ∀ i, i < t-1 → mate (c.v i) < t+1 := by
    intro i hi
    obtain ⟨z,hz,w⟩ := prefix_matched _ (d.bound i hi)
    have eq : mate (c.v i) = z := mate_unique (has_mate _) w
    rw [eq]; omega
  have stop : Stuck G c := by
    rintro ⟨e,_⟩
    have h : Has (t+1) (t-1+1) G.blue := ⟨e⟩
    rw [show t-1+1 = t by omega] at h
    exact no h
  apply Classical.byContradiction
  intro nr
  obtain ⟨f,hf,inj⟩ := c.outsiders (k:=2) (by decide) (by omega)
  let x := f 0
  let y := f 1
  have hx : c.Out x := hf 0 (by decide)
  have hy : c.Out y := hf 1 (by decide)
  have xy : x ≠ y := fun e => (by decide : (0:Nat) ≠ 1) (inj 0 1 (by decide) (by decide) e)
  have left := mask_bound (by decide) nr c stop hx
  have right := mask_bound (by decide) nr c stop hy
  obtain ⟨i,j,hi,hj,ij,r1,r2,r3⟩ := five_pair (by omega) c matched (by omega) hx hy left right
  have avoid : Covered 2 (fun z => z = i ∨ z = j) := by
    refine ⟨fun z => if z = 0 then i else j,?_⟩
    intro z h
    rcases h with a|b
    · exact ⟨0,by decide,a.symm⟩
    · exact ⟨1,by decide,b.symm⟩
  obtain ⟨u,hu,miss⟩ := ((left.add right).add avoid).miss (n:=t-1) (by omega)
  have r4 := G.otherwise hy.1 (c.bound u hu) (hy.2 u hu)
    (fun b => miss (Or.inl (Or.inr ⟨hu,b⟩)))
  have r5 := G.otherwise hx.1 (c.bound u hu) (hx.2 u hu)
    (fun b => miss (Or.inl (Or.inl ⟨hu,b⟩)))
  have e1 : c.v i ≠ c.v j := fun h => ij (c.simple i j hi hj h)
  have e2 : c.v i ≠ c.v u :=
    fun h => miss (Or.inr (Or.inl (c.simple i u hi hu h).symm))
  have e3 : c.v j ≠ c.v u :=
    fun h => miss (Or.inr (Or.inr (c.simple j u hj hu h).symm))
  have xi := hx.2 _ hi
  have xj := hx.2 _ hj
  have xu := hx.2 _ hu
  have yi := hy.2 _ hi
  have yj := hy.2 _ hj
  have yu := hy.2 _ hu
  apply nr
  apply cyc5 x (c.v i) (c.v j) y (c.v u) _ r1 r2 (G.rsymm _ _ r3) r4 (G.rsymm _ _ r5)
  simp [legal,List.range_succ,v5,hx.1,hy.1,c.bound _ hi,c.bound _ hj,c.bound _ hu,
    e1,e2,e3,xy,xi,xj,xu,yi,yj,yu,Ne.symm e1,Ne.symm e2,Ne.symm e3,
    Ne.symm xy,Ne.symm xi,Ne.symm xj,Ne.symm xu,Ne.symm yi,Ne.symm yj,Ne.symm yu]

theorem five_from (base : ∀ b, 5 ≤ b → b ≤ 9 → Forces (b+1) 5 b)
    (ht : 5 ≤ t) : Exact 5 t (t+1) := by
  have up : Forces (t+1) 5 t := by
    induction t using Nat.strongRecOn with
    | ind t ih =>
      by_cases small : t ≤ 9
      · exact base t ht small
      intro J
      by_cases k : Has (t+1) t J.blue
      · exact Or.inr k
      left
      have le : evenPart (t+1) ≤ t+1 := Nat.sub_le _ _
      have prev := (ih (t-1) (by omega) (by omega)).mono
        (show t-1+1 ≤ evenPart (t+1) by unfold evenPart; omega)
      rcases prev (J.cut le) with red|blue
      · exact red.enlarge le
      · exact five_step (by omega) J blue k
  refine ⟨up,?_⟩
  intro l hl
  apply lower (by decide) ht
  unfold target thirds
  split <;> omega

end WildCycles

/- Finite seeds for s = 5 -/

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

/-- Finite base for the five-cycle row. This proof has 56 leaves. -/
theorem seed55 (G : Game 6) : Has 6 5 G.red ∨ Has 6 5 G.blue := by
  have w0 := G.pair (a := 0) (b := 1) (by decide) (by decide) ⟨rfl,by decide⟩
  have w2 := G.pair (a := 2) (b := 3) (by decide) (by decide) ⟨rfl,by decide⟩
  have w4 := G.pair (a := 4) (b := 5) (by decide) (by decide) ⟨rfl,by decide⟩
  rcases G.cover 0 2 (by decide) (by decide) (by decide) with r02|b02
  · rcases G.cover 1 4 (by decide) (by decide) (by decide) with r14|b14
    · rcases G.cover 2 5 (by decide) (by decide) (by decide) with r25|b25
      · exact Or.inl (cyc5 0 1 4 5 2 (by decide) w0.1 r14 w4.1 (G.rsymm _ _ r25) (G.rsymm _ _ r02))
      · rcases G.cover 3 4 (by decide) (by decide) (by decide) with r34|b34
        · exact Or.inl (cyc5 0 1 4 3 2 (by decide) w0.1 r14 (G.rsymm _ _ r34) (G.rsymm _ _ w2.1) (G.rsymm _ _ r02))
        · rcases G.cover 0 4 (by decide) (by decide) (by decide) with r04|b04
          · rcases G.cover 3 5 (by decide) (by decide) (by decide) with r35|b35
            · exact Or.inl (cyc5 0 2 3 5 4 (by decide) r02 w2.1 r35 (G.rsymm _ _ w4.1) (G.rsymm _ _ r04))
            · rcases G.cover 1 3 (by decide) (by decide) (by decide) with r13|b13
              · exact Or.inl (cyc5 0 2 3 1 4 (by decide) r02 w2.1 (G.rsymm _ _ r13) r14 (G.rsymm _ _ r04))
              · rcases G.cover 0 5 (by decide) (by decide) (by decide) with r05|b05
                · rcases G.cover 1 2 (by decide) (by decide) (by decide) with r12|b12
                  · exact Or.inl (cyc5 0 2 1 4 5 (by decide) r02 (G.rsymm _ _ r12) r14 w4.1 (G.rsymm _ _ r05))
                  · exact Or.inr (cyc5 1 2 5 4 3 (by decide) b12 b25 (G.bsymm _ _ w4.2) (G.bsymm _ _ b34) (G.bsymm _ _ b13))
                · exact Or.inr (cyc5 0 1 3 2 5 (by decide) w0.2 b13 (G.bsymm _ _ w2.2) b25 (G.bsymm _ _ b05))
          · rcases G.cover 1 2 (by decide) (by decide) (by decide) with r12|b12
            · rcases G.cover 0 5 (by decide) (by decide) (by decide) with r05|b05
              · exact Or.inl (cyc5 0 2 1 4 5 (by decide) r02 (G.rsymm _ _ r12) r14 w4.1 (G.rsymm _ _ r05))
              · exact Or.inr (cyc5 0 4 3 2 5 (by decide) b04 (G.bsymm _ _ b34) (G.bsymm _ _ w2.2) b25 (G.bsymm _ _ b05))
            · exact Or.inr (cyc5 0 1 2 3 4 (by decide) w0.2 b12 w2.2 b34 (G.bsymm _ _ b04))
    · rcases G.cover 3 5 (by decide) (by decide) (by decide) with r35|b35
      · rcases G.cover 0 4 (by decide) (by decide) (by decide) with r04|b04
        · exact Or.inl (cyc5 0 2 3 5 4 (by decide) r02 w2.1 r35 (G.rsymm _ _ w4.1) (G.rsymm _ _ r04))
        · rcases G.cover 1 5 (by decide) (by decide) (by decide) with r15|b15
          · exact Or.inl (cyc5 0 1 5 3 2 (by decide) w0.1 r15 (G.rsymm _ _ r35) (G.rsymm _ _ w2.1) (G.rsymm _ _ r02))
          · rcases G.cover 0 3 (by decide) (by decide) (by decide) with r03|b03
            · rcases G.cover 2 4 (by decide) (by decide) (by decide) with r24|b24
              · exact Or.inl (cyc5 0 2 4 5 3 (by decide) r02 r24 w4.1 (G.rsymm _ _ r35) (G.rsymm _ _ r03))
              · rcases G.cover 1 3 (by decide) (by decide) (by decide) with r13|b13
                · rcases G.cover 2 5 (by decide) (by decide) (by decide) with r25|b25
                  · exact Or.inl (cyc5 0 1 3 5 2 (by decide) w0.1 r13 r35 (G.rsymm _ _ r25) (G.rsymm _ _ r02))
                  · exact Or.inr (cyc5 0 1 5 2 4 (by decide) w0.2 b15 (G.bsymm _ _ b25) b24 (G.bsymm _ _ b04))
                · exact Or.inr (cyc5 0 1 3 2 4 (by decide) w0.2 b13 (G.bsymm _ _ w2.2) b24 (G.bsymm _ _ b04))
            · rcases G.cover 2 5 (by decide) (by decide) (by decide) with r25|b25
              · rcases G.cover 1 3 (by decide) (by decide) (by decide) with r13|b13
                · exact Or.inl (cyc5 0 1 3 5 2 (by decide) w0.1 r13 r35 (G.rsymm _ _ r25) (G.rsymm _ _ r02))
                · exact Or.inr (cyc5 0 3 1 5 4 (by decide) b03 (G.bsymm _ _ b13) b15 (G.bsymm _ _ w4.2) (G.bsymm _ _ b04))
              · exact Or.inr (cyc5 0 1 5 2 3 (by decide) w0.2 b15 (G.bsymm _ _ b25) w2.2 (G.bsymm _ _ b03))
      · rcases G.cover 0 3 (by decide) (by decide) (by decide) with r03|b03
        · rcases G.cover 1 2 (by decide) (by decide) (by decide) with r12|b12
          · rcases G.cover 1 5 (by decide) (by decide) (by decide) with r15|b15
            · rcases G.cover 3 4 (by decide) (by decide) (by decide) with r34|b34
              · exact Or.inl (cyc5 0 1 5 4 3 (by decide) w0.1 r15 (G.rsymm _ _ w4.1) (G.rsymm _ _ r34) (G.rsymm _ _ r03))
              · rcases G.cover 0 5 (by decide) (by decide) (by decide) with r05|b05
                · exact Or.inl (cyc5 0 3 2 1 5 (by decide) r03 (G.rsymm _ _ w2.1) (G.rsymm _ _ r12) r15 (G.rsymm _ _ r05))
                · exact Or.inr (cyc5 0 1 4 3 5 (by decide) w0.2 b14 (G.bsymm _ _ b34) b35 (G.bsymm _ _ b05))
            · rcases G.cover 2 4 (by decide) (by decide) (by decide) with r24|b24
              · rcases G.cover 0 5 (by decide) (by decide) (by decide) with r05|b05
                · exact Or.inl (cyc5 0 1 2 4 5 (by decide) w0.1 r12 r24 w4.1 (G.rsymm _ _ r05))
                · rcases G.cover 3 4 (by decide) (by decide) (by decide) with r34|b34
                  · exact Or.inl (cyc5 0 1 2 4 3 (by decide) w0.1 r12 r24 (G.rsymm _ _ r34) (G.rsymm _ _ r03))
                  · exact Or.inr (cyc5 0 1 4 3 5 (by decide) w0.2 b14 (G.bsymm _ _ b34) b35 (G.bsymm _ _ b05))
              · exact Or.inr (cyc5 1 4 2 3 5 (by decide) b14 (G.bsymm _ _ b24) w2.2 b35 (G.bsymm _ _ b15))
          · exact Or.inr (cyc5 1 2 3 5 4 (by decide) b12 w2.2 b35 (G.bsymm _ _ w4.2) (G.bsymm _ _ b14))
        · exact Or.inr (cyc5 0 1 4 5 3 (by decide) w0.2 b14 w4.2 (G.bsymm _ _ b35) (G.bsymm _ _ b03))
  · rcases G.cover 1 4 (by decide) (by decide) (by decide) with r14|b14
    · rcases G.cover 3 5 (by decide) (by decide) (by decide) with r35|b35
      · rcases G.cover 0 3 (by decide) (by decide) (by decide) with r03|b03
        · exact Or.inl (cyc5 0 1 4 5 3 (by decide) w0.1 r14 w4.1 (G.rsymm _ _ r35) (G.rsymm _ _ r03))
        · rcases G.cover 1 2 (by decide) (by decide) (by decide) with r12|b12
          · exact Or.inl (cyc5 1 2 3 5 4 (by decide) r12 w2.1 r35 (G.rsymm _ _ w4.1) (G.rsymm _ _ r14))
          · rcases G.cover 1 5 (by decide) (by decide) (by decide) with r15|b15
            · rcases G.cover 2 4 (by decide) (by decide) (by decide) with r24|b24
              · exact Or.inl (cyc5 1 4 2 3 5 (by decide) r14 (G.rsymm _ _ r24) w2.1 r35 (G.rsymm _ _ r15))
              · rcases G.cover 0 5 (by decide) (by decide) (by decide) with r05|b05
                · rcases G.cover 3 4 (by decide) (by decide) (by decide) with r34|b34
                  · exact Or.inl (cyc5 0 1 4 3 5 (by decide) w0.1 r14 (G.rsymm _ _ r34) r35 (G.rsymm _ _ r05))
                  · exact Or.inr (cyc5 0 1 2 4 3 (by decide) w0.2 b12 b24 (G.bsymm _ _ b34) (G.bsymm _ _ b03))
                · exact Or.inr (cyc5 0 1 2 4 5 (by decide) w0.2 b12 b24 w4.2 (G.bsymm _ _ b05))
            · rcases G.cover 3 4 (by decide) (by decide) (by decide) with r34|b34
              · rcases G.cover 0 5 (by decide) (by decide) (by decide) with r05|b05
                · exact Or.inl (cyc5 0 1 4 3 5 (by decide) w0.1 r14 (G.rsymm _ _ r34) r35 (G.rsymm _ _ r05))
                · exact Or.inr (cyc5 0 3 2 1 5 (by decide) b03 (G.bsymm _ _ w2.2) (G.bsymm _ _ b12) b15 (G.bsymm _ _ b05))
              · exact Or.inr (cyc5 0 1 5 4 3 (by decide) w0.2 b15 (G.bsymm _ _ w4.2) (G.bsymm _ _ b34) (G.bsymm _ _ b03))
      · rcases G.cover 0 4 (by decide) (by decide) (by decide) with r04|b04
        · rcases G.cover 1 5 (by decide) (by decide) (by decide) with r15|b15
          · rcases G.cover 0 3 (by decide) (by decide) (by decide) with r03|b03
            · rcases G.cover 2 5 (by decide) (by decide) (by decide) with r25|b25
              · exact Or.inl (cyc5 0 1 5 2 3 (by decide) w0.1 r15 (G.rsymm _ _ r25) w2.1 (G.rsymm _ _ r03))
              · rcases G.cover 1 3 (by decide) (by decide) (by decide) with r13|b13
                · exact Or.inl (cyc5 0 3 1 5 4 (by decide) r03 (G.rsymm _ _ r13) r15 (G.rsymm _ _ w4.1) (G.rsymm _ _ r04))
                · exact Or.inr (cyc5 0 1 3 5 2 (by decide) w0.2 b13 b35 (G.bsymm _ _ b25) (G.bsymm _ _ b02))
            · rcases G.cover 2 4 (by decide) (by decide) (by decide) with r24|b24
              · rcases G.cover 1 3 (by decide) (by decide) (by decide) with r13|b13
                · exact Or.inl (cyc5 0 1 3 2 4 (by decide) w0.1 r13 (G.rsymm _ _ w2.1) r24 (G.rsymm _ _ r04))
                · rcases G.cover 2 5 (by decide) (by decide) (by decide) with r25|b25
                  · exact Or.inl (cyc5 0 1 5 2 4 (by decide) w0.1 r15 (G.rsymm _ _ r25) r24 (G.rsymm _ _ r04))
                  · exact Or.inr (cyc5 0 1 3 5 2 (by decide) w0.2 b13 b35 (G.bsymm _ _ b25) (G.bsymm _ _ b02))
              · exact Or.inr (cyc5 0 2 4 5 3 (by decide) b02 b24 w4.2 (G.bsymm _ _ b35) (G.bsymm _ _ b03))
          · exact Or.inr (cyc5 0 1 5 3 2 (by decide) w0.2 b15 (G.bsymm _ _ b35) (G.bsymm _ _ w2.2) (G.bsymm _ _ b02))
        · exact Or.inr (cyc5 0 2 3 5 4 (by decide) b02 w2.2 b35 (G.bsymm _ _ w4.2) (G.bsymm _ _ b04))
    · rcases G.cover 2 5 (by decide) (by decide) (by decide) with r25|b25
      · rcases G.cover 3 4 (by decide) (by decide) (by decide) with r34|b34
        · rcases G.cover 0 4 (by decide) (by decide) (by decide) with r04|b04
          · rcases G.cover 1 2 (by decide) (by decide) (by decide) with r12|b12
            · exact Or.inl (cyc5 0 1 2 3 4 (by decide) w0.1 r12 w2.1 r34 (G.rsymm _ _ r04))
            · rcases G.cover 0 5 (by decide) (by decide) (by decide) with r05|b05
              · exact Or.inl (cyc5 0 4 3 2 5 (by decide) r04 (G.rsymm _ _ r34) (G.rsymm _ _ w2.1) r25 (G.rsymm _ _ r05))
              · exact Or.inr (cyc5 0 2 1 4 5 (by decide) b02 (G.bsymm _ _ b12) b14 w4.2 (G.bsymm _ _ b05))
          · rcases G.cover 3 5 (by decide) (by decide) (by decide) with r35|b35
            · rcases G.cover 1 3 (by decide) (by decide) (by decide) with r13|b13
              · rcases G.cover 0 5 (by decide) (by decide) (by decide) with r05|b05
                · exact Or.inl (cyc5 0 1 3 2 5 (by decide) w0.1 r13 (G.rsymm _ _ w2.1) r25 (G.rsymm _ _ r05))
                · rcases G.cover 1 2 (by decide) (by decide) (by decide) with r12|b12
                  · exact Or.inl (cyc5 1 2 5 4 3 (by decide) r12 r25 (G.rsymm _ _ w4.1) (G.rsymm _ _ r34) (G.rsymm _ _ r13))
                  · exact Or.inr (cyc5 0 2 1 4 5 (by decide) b02 (G.bsymm _ _ b12) b14 w4.2 (G.bsymm _ _ b05))
              · exact Or.inr (cyc5 0 2 3 1 4 (by decide) b02 w2.2 (G.bsymm _ _ b13) b14 (G.bsymm _ _ b04))
            · exact Or.inr (cyc5 0 2 3 5 4 (by decide) b02 w2.2 b35 (G.bsymm _ _ w4.2) (G.bsymm _ _ b04))
        · exact Or.inr (cyc5 0 1 4 3 2 (by decide) w0.2 b14 (G.bsymm _ _ b34) (G.bsymm _ _ w2.2) (G.bsymm _ _ b02))
      · exact Or.inr (cyc5 0 1 4 5 2 (by decide) w0.2 b14 w4.2 (G.bsymm _ _ b25) (G.bsymm _ _ b02))

/-- Finite base for the five-cycle row. This proof has 179 leaves. -/
theorem seed56 (G : Game 7) : Has 7 5 G.red ∨ Has 7 6 G.blue := by
  have w0 := G.pair (a := 0) (b := 1) (by decide) (by decide) ⟨rfl,by decide⟩
  have w2 := G.pair (a := 2) (b := 3) (by decide) (by decide) ⟨rfl,by decide⟩
  have w4 := G.pair (a := 4) (b := 5) (by decide) (by decide) ⟨rfl,by decide⟩
  rcases G.cover 0 2 (by decide) (by decide) (by decide) with r02|b02
  · rcases G.cover 1 4 (by decide) (by decide) (by decide) with r14|b14
    · rcases G.cover 2 5 (by decide) (by decide) (by decide) with r25|b25
      · exact Or.inl (cyc5 0 1 4 5 2 (by decide) w0.1 r14 w4.1 (G.rsymm _ _ r25) (G.rsymm _ _ r02))
      · rcases G.cover 3 4 (by decide) (by decide) (by decide) with r34|b34
        · exact Or.inl (cyc5 0 1 4 3 2 (by decide) w0.1 r14 (G.rsymm _ _ r34) (G.rsymm _ _ w2.1) (G.rsymm _ _ r02))
        · rcases G.cover 3 5 (by decide) (by decide) (by decide) with r35|b35
          · rcases G.cover 0 4 (by decide) (by decide) (by decide) with r04|b04
            · exact Or.inl (cyc5 0 2 3 5 4 (by decide) r02 w2.1 r35 (G.rsymm _ _ w4.1) (G.rsymm _ _ r04))
            · rcases G.cover 1 5 (by decide) (by decide) (by decide) with r15|b15
              · exact Or.inl (cyc5 0 1 5 3 2 (by decide) w0.1 r15 (G.rsymm _ _ r35) (G.rsymm _ _ w2.1) (G.rsymm _ _ r02))
              · exact Or.inr (cyc6 0 1 5 2 3 4 (by decide) w0.2 b15 (G.bsymm _ _ b25) w2.2 b34 (G.bsymm _ _ b04))
          · rcases G.cover 0 4 (by decide) (by decide) (by decide) with r04|b04
            · rcases G.cover 1 3 (by decide) (by decide) (by decide) with r13|b13
              · exact Or.inl (cyc5 0 2 3 1 4 (by decide) r02 w2.1 (G.rsymm _ _ r13) r14 (G.rsymm _ _ r04))
              · rcases G.cover 0 6 (by decide) (by decide) (by decide) with r06|b06
                · rcases G.cover 5 6 (by decide) (by decide) (by decide) with r56|b56
                  · exact Or.inl (cyc5 0 1 4 5 6 (by decide) w0.1 r14 w4.1 r56 (G.rsymm _ _ r06))
                  · rcases G.cover 1 6 (by decide) (by decide) (by decide) with r16|b16
                    · rcases G.cover 2 4 (by decide) (by decide) (by decide) with r24|b24
                      · exact Or.inl (cyc5 0 2 4 1 6 (by decide) r02 r24 (G.rsymm _ _ r14) r16 (G.rsymm _ _ r06))
                      · rcases G.cover 0 5 (by decide) (by decide) (by decide) with r05|b05
                        · exact Or.inl (cyc5 0 5 4 1 6 (by decide) r05 (G.rsymm _ _ w4.1) (G.rsymm _ _ r14) r16 (G.rsymm _ _ r06))
                        · exact Or.inr (cyc6 0 1 3 2 4 5 (by decide) w0.2 b13 (G.bsymm _ _ w2.2) b24 w4.2 (G.bsymm _ _ b05))
                    · rcases G.cover 2 4 (by decide) (by decide) (by decide) with r24|b24
                      · rcases G.cover 0 3 (by decide) (by decide) (by decide) with r03|b03
                        · exact Or.inl (cyc5 0 1 4 2 3 (by decide) w0.1 r14 (G.rsymm _ _ r24) w2.1 (G.rsymm _ _ r03))
                        · exact Or.inr (cyc6 0 1 6 5 2 3 (by decide) w0.2 b16 (G.bsymm _ _ b56) (G.bsymm _ _ b25) w2.2 (G.bsymm _ _ b03))
                      · exact Or.inr (cyc6 1 3 2 4 5 6 (by decide) b13 (G.bsymm _ _ w2.2) b24 w4.2 b56 (G.bsymm _ _ b16))
                · rcases G.cover 4 6 (by decide) (by decide) (by decide) with r46|b46
                  · rcases G.cover 2 6 (by decide) (by decide) (by decide) with r26|b26
                    · exact Or.inl (cyc5 0 1 4 6 2 (by decide) w0.1 r14 r46 (G.rsymm _ _ r26) (G.rsymm _ _ r02))
                    · exact Or.inr (cyc6 0 1 3 5 2 6 (by decide) w0.2 b13 b35 (G.bsymm _ _ b25) b26 (G.bsymm _ _ b06))
                  · exact Or.inr (cyc6 0 1 3 5 4 6 (by decide) w0.2 b13 b35 (G.bsymm _ _ w4.2) b46 (G.bsymm _ _ b06))
            · rcases G.cover 1 2 (by decide) (by decide) (by decide) with r12|b12
              · rcases G.cover 1 5 (by decide) (by decide) (by decide) with r15|b15
                · rcases G.cover 2 4 (by decide) (by decide) (by decide) with r24|b24
                  · exact Or.inl (cyc5 0 1 5 4 2 (by decide) w0.1 r15 (G.rsymm _ _ w4.1) (G.rsymm _ _ r24) (G.rsymm _ _ r02))
                  · rcases G.cover 1 3 (by decide) (by decide) (by decide) with r13|b13
                    · rcases G.cover 0 5 (by decide) (by decide) (by decide) with r05|b05
                      · exact Or.inl (cyc5 0 2 1 4 5 (by decide) r02 (G.rsymm _ _ r12) r14 w4.1 (G.rsymm _ _ r05))
                      · rcases G.cover 2 6 (by decide) (by decide) (by decide) with r26|b26
                        · rcases G.cover 4 6 (by decide) (by decide) (by decide) with r46|b46
                          · exact Or.inl (cyc5 0 1 4 6 2 (by decide) w0.1 r14 r46 (G.rsymm _ _ r26) (G.rsymm _ _ r02))
                          · rcases G.cover 0 6 (by decide) (by decide) (by decide) with r06|b06
                            · exact Or.inl (cyc5 0 1 3 2 6 (by decide) w0.1 r13 (G.rsymm _ _ w2.1) r26 (G.rsymm _ _ r06))
                            · exact Or.inr (cyc6 0 5 2 3 4 6 (by decide) b05 (G.bsymm _ _ b25) w2.2 b34 b46 (G.bsymm _ _ b06))
                        · rcases G.cover 0 6 (by decide) (by decide) (by decide) with r06|b06
                          · rcases G.cover 1 6 (by decide) (by decide) (by decide) with r16|b16
                            · exact Or.inl (cyc5 0 2 3 1 6 (by decide) r02 w2.1 (G.rsymm _ _ r13) r16 (G.rsymm _ _ r06))
                            · exact Or.inr (cyc6 0 1 6 2 3 4 (by decide) w0.2 b16 (G.bsymm _ _ b26) w2.2 b34 (G.bsymm _ _ b04))
                          · exact Or.inr (cyc6 0 4 5 3 2 6 (by decide) b04 w4.2 (G.bsymm _ _ b35) (G.bsymm _ _ w2.2) b26 (G.bsymm _ _ b06))
                    · exact Or.inr (cyc6 0 1 3 2 5 4 (by decide) w0.2 b13 (G.bsymm _ _ w2.2) b25 (G.bsymm _ _ w4.2) (G.bsymm _ _ b04))
                · exact Or.inr (cyc6 0 1 5 2 3 4 (by decide) w0.2 b15 (G.bsymm _ _ b25) w2.2 b34 (G.bsymm _ _ b04))
              · exact Or.inr (cyc6 0 1 2 3 5 4 (by decide) w0.2 b12 w2.2 b35 (G.bsymm _ _ w4.2) (G.bsymm _ _ b04))
    · rcases G.cover 1 5 (by decide) (by decide) (by decide) with r15|b15
      · rcases G.cover 3 5 (by decide) (by decide) (by decide) with r35|b35
        · exact Or.inl (cyc5 0 1 5 3 2 (by decide) w0.1 r15 (G.rsymm _ _ r35) (G.rsymm _ _ w2.1) (G.rsymm _ _ r02))
        · rcases G.cover 2 4 (by decide) (by decide) (by decide) with r24|b24
          · exact Or.inl (cyc5 0 1 5 4 2 (by decide) w0.1 r15 (G.rsymm _ _ w4.1) (G.rsymm _ _ r24) (G.rsymm _ _ r02))
          · rcases G.cover 0 5 (by decide) (by decide) (by decide) with r05|b05
            · rcases G.cover 1 3 (by decide) (by decide) (by decide) with r13|b13
              · exact Or.inl (cyc5 0 2 3 1 5 (by decide) r02 w2.1 (G.rsymm _ _ r13) r15 (G.rsymm _ _ r05))
              · rcases G.cover 5 6 (by decide) (by decide) (by decide) with r56|b56
                · rcases G.cover 2 6 (by decide) (by decide) (by decide) with r26|b26
                  · exact Or.inl (cyc5 0 1 5 6 2 (by decide) w0.1 r15 r56 (G.rsymm _ _ r26) (G.rsymm _ _ r02))
                  · rcases G.cover 1 6 (by decide) (by decide) (by decide) with r16|b16
                    · rcases G.cover 3 6 (by decide) (by decide) (by decide) with r36|b36
                      · exact Or.inl (cyc5 0 1 6 3 2 (by decide) w0.1 r16 (G.rsymm _ _ r36) (G.rsymm _ _ w2.1) (G.rsymm _ _ r02))
                      · rcases G.cover 0 6 (by decide) (by decide) (by decide) with r06|b06
                        · rcases G.cover 2 5 (by decide) (by decide) (by decide) with r25|b25
                          · exact Or.inl (cyc5 0 1 6 5 2 (by decide) w0.1 r16 (G.rsymm _ _ r56) (G.rsymm _ _ r25) (G.rsymm _ _ r02))
                          · exact Or.inr (cyc6 1 3 6 2 5 4 (by decide) b13 b36 (G.bsymm _ _ b26) b25 (G.bsymm _ _ w4.2) (G.bsymm _ _ b14))
                        · exact Or.inr (cyc6 0 1 4 2 3 6 (by decide) w0.2 b14 (G.bsymm _ _ b24) w2.2 b36 (G.bsymm _ _ b06))
                    · exact Or.inr (cyc6 1 4 5 3 2 6 (by decide) b14 w4.2 (G.bsymm _ _ b35) (G.bsymm _ _ w2.2) b26 (G.bsymm _ _ b16))
                · rcases G.cover 1 6 (by decide) (by decide) (by decide) with r16|b16
                  · rcases G.cover 2 6 (by decide) (by decide) (by decide) with r26|b26
                    · exact Or.inl (cyc5 0 2 6 1 5 (by decide) r02 r26 (G.rsymm _ _ r16) r15 (G.rsymm _ _ r05))
                    · exact Or.inr (cyc6 1 3 2 6 5 4 (by decide) b13 (G.bsymm _ _ w2.2) b26 (G.bsymm _ _ b56) (G.bsymm _ _ w4.2) (G.bsymm _ _ b14))
                  · exact Or.inr (cyc6 1 3 2 4 5 6 (by decide) b13 (G.bsymm _ _ w2.2) b24 w4.2 b56 (G.bsymm _ _ b16))
            · exact Or.inr (cyc6 0 1 4 2 3 5 (by decide) w0.2 b14 (G.bsymm _ _ b24) w2.2 b35 (G.bsymm _ _ b05))
      · rcases G.cover 0 3 (by decide) (by decide) (by decide) with r03|b03
        · rcases G.cover 2 4 (by decide) (by decide) (by decide) with r24|b24
          · rcases G.cover 0 5 (by decide) (by decide) (by decide) with r05|b05
            · exact Or.inl (cyc5 0 3 2 4 5 (by decide) r03 (G.rsymm _ _ w2.1) r24 w4.1 (G.rsymm _ _ r05))
            · rcases G.cover 3 5 (by decide) (by decide) (by decide) with r35|b35
              · exact Or.inl (cyc5 0 2 4 5 3 (by decide) r02 r24 w4.1 (G.rsymm _ _ r35) (G.rsymm _ _ r03))
              · rcases G.cover 2 6 (by decide) (by decide) (by decide) with r26|b26
                · rcases G.cover 1 6 (by decide) (by decide) (by decide) with r16|b16
                  · exact Or.inl (cyc5 0 1 6 2 3 (by decide) w0.1 r16 (G.rsymm _ _ r26) w2.1 (G.rsymm _ _ r03))
                  · rcases G.cover 3 6 (by decide) (by decide) (by decide) with r36|b36
                    · rcases G.cover 0 4 (by decide) (by decide) (by decide) with r04|b04
                      · exact Or.inl (cyc5 0 3 6 2 4 (by decide) r03 r36 (G.rsymm _ _ r26) r24 (G.rsymm _ _ r04))
                      · rcases G.cover 1 2 (by decide) (by decide) (by decide) with r12|b12
                        · exact Or.inl (cyc5 0 1 2 6 3 (by decide) w0.1 r12 r26 (G.rsymm _ _ r36) (G.rsymm _ _ r03))
                        · exact Or.inr (cyc6 0 1 2 3 5 4 (by decide) w0.2 b12 w2.2 b35 (G.bsymm _ _ w4.2) (G.bsymm _ _ b04))
                    · rcases G.cover 0 4 (by decide) (by decide) (by decide) with r04|b04
                      · rcases G.cover 2 5 (by decide) (by decide) (by decide) with r25|b25
                        · exact Or.inl (cyc5 0 3 2 5 4 (by decide) r03 (G.rsymm _ _ w2.1) r25 (G.rsymm _ _ w4.1) (G.rsymm _ _ r04))
                        · exact Or.inr (cyc6 0 1 6 3 2 5 (by decide) w0.2 b16 (G.bsymm _ _ b36) (G.bsymm _ _ w2.2) b25 (G.bsymm _ _ b05))
                      · exact Or.inr (cyc6 0 1 6 3 5 4 (by decide) w0.2 b16 (G.bsymm _ _ b36) b35 (G.bsymm _ _ w4.2) (G.bsymm _ _ b04))
                · rcases G.cover 0 6 (by decide) (by decide) (by decide) with r06|b06
                  · rcases G.cover 4 6 (by decide) (by decide) (by decide) with r46|b46
                    · exact Or.inl (cyc5 0 3 2 4 6 (by decide) r03 (G.rsymm _ _ w2.1) r24 r46 (G.rsymm _ _ r06))
                    · exact Or.inr (cyc6 1 4 6 2 3 5 (by decide) b14 b46 (G.bsymm _ _ b26) w2.2 b35 (G.bsymm _ _ b15))
                  · exact Or.inr (cyc6 0 1 5 3 2 6 (by decide) w0.2 b15 (G.bsymm _ _ b35) (G.bsymm _ _ w2.2) b26 (G.bsymm _ _ b06))
          · rcases G.cover 3 6 (by decide) (by decide) (by decide) with r36|b36
            · rcases G.cover 1 6 (by decide) (by decide) (by decide) with r16|b16
              · exact Or.inl (cyc5 0 1 6 3 2 (by decide) w0.1 r16 (G.rsymm _ _ r36) (G.rsymm _ _ w2.1) (G.rsymm _ _ r02))
              · rcases G.cover 2 6 (by decide) (by decide) (by decide) with r26|b26
                · rcases G.cover 0 5 (by decide) (by decide) (by decide) with r05|b05
                  · rcases G.cover 5 6 (by decide) (by decide) (by decide) with r56|b56
                    · exact Or.inl (cyc5 0 2 3 6 5 (by decide) r02 w2.1 r36 (G.rsymm _ _ r56) (G.rsymm _ _ r05))
                    · rcases G.cover 4 6 (by decide) (by decide) (by decide) with r46|b46
                      · exact Or.inl (cyc5 0 2 6 4 5 (by decide) r02 r26 (G.rsymm _ _ r46) w4.1 (G.rsymm _ _ r05))
                      · rcases G.cover 3 5 (by decide) (by decide) (by decide) with r35|b35
                        · exact Or.inl (cyc5 0 2 6 3 5 (by decide) r02 r26 (G.rsymm _ _ r36) r35 (G.rsymm _ _ r05))
                        · exact Or.inr (cyc6 1 4 2 3 5 6 (by decide) b14 (G.bsymm _ _ b24) w2.2 b35 b56 (G.bsymm _ _ b16))
                  · rcases G.cover 1 3 (by decide) (by decide) (by decide) with r13|b13
                    · exact Or.inl (cyc5 0 1 3 6 2 (by decide) w0.1 r13 r36 (G.rsymm _ _ r26) (G.rsymm _ _ r02))
                    · exact Or.inr (cyc6 0 1 3 2 4 5 (by decide) w0.2 b13 (G.bsymm _ _ w2.2) b24 w4.2 (G.bsymm _ _ b05))
                · rcases G.cover 3 5 (by decide) (by decide) (by decide) with r35|b35
                  · rcases G.cover 0 4 (by decide) (by decide) (by decide) with r04|b04
                    · exact Or.inl (cyc5 0 2 3 5 4 (by decide) r02 w2.1 r35 (G.rsymm _ _ w4.1) (G.rsymm _ _ r04))
                    · rcases G.cover 0 5 (by decide) (by decide) (by decide) with r05|b05
                      · rcases G.cover 3 4 (by decide) (by decide) (by decide) with r34|b34
                        · exact Or.inl (cyc5 0 2 3 4 5 (by decide) r02 w2.1 r34 w4.1 (G.rsymm _ _ r05))
                        · exact Or.inr (cyc6 0 1 6 2 3 4 (by decide) w0.2 b16 (G.bsymm _ _ b26) w2.2 b34 (G.bsymm _ _ b04))
                      · exact Or.inr (cyc6 0 1 6 2 4 5 (by decide) w0.2 b16 (G.bsymm _ _ b26) b24 w4.2 (G.bsymm _ _ b05))
                  · exact Or.inr (cyc6 1 4 5 3 2 6 (by decide) b14 w4.2 (G.bsymm _ _ b35) (G.bsymm _ _ w2.2) b26 (G.bsymm _ _ b16))
            · rcases G.cover 0 6 (by decide) (by decide) (by decide) with r06|b06
              · rcases G.cover 1 6 (by decide) (by decide) (by decide) with r16|b16
                · rcases G.cover 5 6 (by decide) (by decide) (by decide) with r56|b56
                  · rcases G.cover 3 5 (by decide) (by decide) (by decide) with r35|b35
                    · exact Or.inl (cyc5 0 1 6 5 3 (by decide) w0.1 r16 (G.rsymm _ _ r56) (G.rsymm _ _ r35) (G.rsymm _ _ r03))
                    · rcases G.cover 2 5 (by decide) (by decide) (by decide) with r25|b25
                      · exact Or.inl (cyc5 0 1 6 5 2 (by decide) w0.1 r16 (G.rsymm _ _ r56) (G.rsymm _ _ r25) (G.rsymm _ _ r02))
                      · rcases G.cover 2 6 (by decide) (by decide) (by decide) with r26|b26
                        · exact Or.inl (cyc5 0 1 6 2 3 (by decide) w0.1 r16 (G.rsymm _ _ r26) w2.1 (G.rsymm _ _ r03))
                        · exact Or.inr (cyc6 1 4 2 6 3 5 (by decide) b14 (G.bsymm _ _ b24) b26 (G.bsymm _ _ b36) b35 (G.bsymm _ _ b15))
                  · exact Or.inr (cyc6 1 4 2 3 6 5 (by decide) b14 (G.bsymm _ _ b24) w2.2 b36 (G.bsymm _ _ b56) (G.bsymm _ _ b15))
                · exact Or.inr (cyc6 1 5 4 2 3 6 (by decide) b15 (G.bsymm _ _ w4.2) (G.bsymm _ _ b24) w2.2 b36 (G.bsymm _ _ b16))
              · exact Or.inr (cyc6 0 1 4 2 3 6 (by decide) w0.2 b14 (G.bsymm _ _ b24) w2.2 b36 (G.bsymm _ _ b06))
        · rcases G.cover 2 4 (by decide) (by decide) (by decide) with r24|b24
          · rcases G.cover 2 5 (by decide) (by decide) (by decide) with r25|b25
            · rcases G.cover 4 6 (by decide) (by decide) (by decide) with r46|b46
              · rcases G.cover 1 6 (by decide) (by decide) (by decide) with r16|b16
                · exact Or.inl (cyc5 0 1 6 4 2 (by decide) w0.1 r16 (G.rsymm _ _ r46) (G.rsymm _ _ r24) (G.rsymm _ _ r02))
                · rcases G.cover 0 6 (by decide) (by decide) (by decide) with r06|b06
                  · exact Or.inl (cyc5 0 2 5 4 6 (by decide) r02 r25 (G.rsymm _ _ w4.1) r46 (G.rsymm _ _ r06))
                  · rcases G.cover 3 4 (by decide) (by decide) (by decide) with r34|b34
                    · rcases G.cover 0 5 (by decide) (by decide) (by decide) with r05|b05
                      · exact Or.inl (cyc5 0 2 3 4 5 (by decide) r02 w2.1 r34 w4.1 (G.rsymm _ _ r05))
                      · rcases G.cover 3 6 (by decide) (by decide) (by decide) with r36|b36
                        · exact Or.inl (cyc5 2 3 6 4 5 (by decide) w2.1 r36 (G.rsymm _ _ r46) w4.1 (G.rsymm _ _ r25))
                        · exact Or.inr (cyc6 0 3 6 1 4 5 (by decide) b03 b36 (G.bsymm _ _ b16) b14 w4.2 (G.bsymm _ _ b05))
                    · exact Or.inr (cyc6 0 3 4 5 1 6 (by decide) b03 b34 w4.2 (G.bsymm _ _ b15) b16 (G.bsymm _ _ b06))
              · rcases G.cover 2 6 (by decide) (by decide) (by decide) with r26|b26
                · rcases G.cover 3 6 (by decide) (by decide) (by decide) with r36|b36
                  · rcases G.cover 5 6 (by decide) (by decide) (by decide) with r56|b56
                    · exact Or.inl (cyc5 2 3 6 5 4 (by decide) w2.1 r36 (G.rsymm _ _ r56) (G.rsymm _ _ w4.1) (G.rsymm _ _ r24))
                    · rcases G.cover 3 4 (by decide) (by decide) (by decide) with r34|b34
                      · exact Or.inl (cyc5 2 5 4 3 6 (by decide) r25 (G.rsymm _ _ w4.1) (G.rsymm _ _ r34) r36 (G.rsymm _ _ r26))
                      · exact Or.inr (cyc6 0 1 5 6 4 3 (by decide) w0.2 b15 b56 (G.bsymm _ _ b46) (G.bsymm _ _ b34) (G.bsymm _ _ b03))
                  · exact Or.inr (cyc6 0 1 5 4 6 3 (by decide) w0.2 b15 (G.bsymm _ _ w4.2) b46 (G.bsymm _ _ b36) (G.bsymm _ _ b03))
                · exact Or.inr (cyc6 0 1 4 6 2 3 (by decide) w0.2 b14 b46 (G.bsymm _ _ b26) w2.2 (G.bsymm _ _ b03))
            · exact Or.inr (cyc6 0 1 4 5 2 3 (by decide) w0.2 b14 w4.2 (G.bsymm _ _ b25) w2.2 (G.bsymm _ _ b03))
          · exact Or.inr (cyc6 0 1 5 4 2 3 (by decide) w0.2 b15 (G.bsymm _ _ w4.2) (G.bsymm _ _ b24) w2.2 (G.bsymm _ _ b03))
  · rcases G.cover 1 4 (by decide) (by decide) (by decide) with r14|b14
    · rcases G.cover 0 3 (by decide) (by decide) (by decide) with r03|b03
      · rcases G.cover 3 5 (by decide) (by decide) (by decide) with r35|b35
        · exact Or.inl (cyc5 0 1 4 5 3 (by decide) w0.1 r14 w4.1 (G.rsymm _ _ r35) (G.rsymm _ _ r03))
        · rcases G.cover 2 4 (by decide) (by decide) (by decide) with r24|b24
          · exact Or.inl (cyc5 0 1 4 2 3 (by decide) w0.1 r14 (G.rsymm _ _ r24) w2.1 (G.rsymm _ _ r03))
          · rcases G.cover 1 3 (by decide) (by decide) (by decide) with r13|b13
            · rcases G.cover 0 5 (by decide) (by decide) (by decide) with r05|b05
              · exact Or.inl (cyc5 0 3 1 4 5 (by decide) r03 (G.rsymm _ _ r13) r14 w4.1 (G.rsymm _ _ r05))
              · rcases G.cover 3 6 (by decide) (by decide) (by decide) with r36|b36
                · rcases G.cover 4 6 (by decide) (by decide) (by decide) with r46|b46
                  · exact Or.inl (cyc5 0 1 4 6 3 (by decide) w0.1 r14 r46 (G.rsymm _ _ r36) (G.rsymm _ _ r03))
                  · rcases G.cover 0 6 (by decide) (by decide) (by decide) with r06|b06
                    · rcases G.cover 5 6 (by decide) (by decide) (by decide) with r56|b56
                      · exact Or.inl (cyc5 0 1 4 5 6 (by decide) w0.1 r14 w4.1 r56 (G.rsymm _ _ r06))
                      · rcases G.cover 1 6 (by decide) (by decide) (by decide) with r16|b16
                        · rcases G.cover 3 4 (by decide) (by decide) (by decide) with r34|b34
                          · exact Or.inl (cyc5 0 1 4 3 6 (by decide) w0.1 r14 (G.rsymm _ _ r34) r36 (G.rsymm _ _ r06))
                          · exact Or.inr (cyc6 0 2 3 4 6 5 (by decide) b02 w2.2 b34 b46 (G.bsymm _ _ b56) (G.bsymm _ _ b05))
                        · exact Or.inr (cyc6 0 1 6 5 3 2 (by decide) w0.2 b16 (G.bsymm _ _ b56) (G.bsymm _ _ b35) (G.bsymm _ _ w2.2) (G.bsymm _ _ b02))
                    · exact Or.inr (cyc6 0 2 3 5 4 6 (by decide) b02 w2.2 b35 (G.bsymm _ _ w4.2) b46 (G.bsymm _ _ b06))
                · rcases G.cover 0 6 (by decide) (by decide) (by decide) with r06|b06
                  · rcases G.cover 4 6 (by decide) (by decide) (by decide) with r46|b46
                    · exact Or.inl (cyc5 0 3 1 4 6 (by decide) r03 (G.rsymm _ _ r13) r14 r46 (G.rsymm _ _ r06))
                    · exact Or.inr (cyc6 0 2 3 6 4 5 (by decide) b02 w2.2 b36 (G.bsymm _ _ b46) w4.2 (G.bsymm _ _ b05))
                  · exact Or.inr (cyc6 0 5 4 2 3 6 (by decide) b05 (G.bsymm _ _ w4.2) (G.bsymm _ _ b24) w2.2 b36 (G.bsymm _ _ b06))
            · exact Or.inr (cyc6 0 1 3 5 4 2 (by decide) w0.2 b13 b35 (G.bsymm _ _ w4.2) (G.bsymm _ _ b24) (G.bsymm _ _ b02))
      · rcases G.cover 1 5 (by decide) (by decide) (by decide) with r15|b15
        · rcases G.cover 2 4 (by decide) (by decide) (by decide) with r24|b24
          · rcases G.cover 1 3 (by decide) (by decide) (by decide) with r13|b13
            · exact Or.inl (cyc5 1 3 2 4 5 (by decide) r13 (G.rsymm _ _ w2.1) r24 w4.1 (G.rsymm _ _ r15))
            · rcases G.cover 3 5 (by decide) (by decide) (by decide) with r35|b35
              · exact Or.inl (cyc5 1 4 2 3 5 (by decide) r14 (G.rsymm _ _ r24) w2.1 r35 (G.rsymm _ _ r15))
              · rcases G.cover 4 6 (by decide) (by decide) (by decide) with r46|b46
                · rcases G.cover 0 6 (by decide) (by decide) (by decide) with r06|b06
                  · exact Or.inl (cyc5 0 1 5 4 6 (by decide) w0.1 r15 (G.rsymm _ _ w4.1) r46 (G.rsymm _ _ r06))
                  · rcases G.cover 5 6 (by decide) (by decide) (by decide) with r56|b56
                    · rcases G.cover 1 2 (by decide) (by decide) (by decide) with r12|b12
                      · exact Or.inl (cyc5 1 2 4 6 5 (by decide) r12 r24 r46 (G.rsymm _ _ r56) (G.rsymm _ _ r15))
                      · rcases G.cover 0 4 (by decide) (by decide) (by decide) with r04|b04
                        · exact Or.inl (cyc5 0 1 5 6 4 (by decide) w0.1 r15 r56 (G.rsymm _ _ r46) (G.rsymm _ _ r04))
                        · exact Or.inr (cyc6 0 1 2 3 5 4 (by decide) w0.2 b12 w2.2 b35 (G.bsymm _ _ w4.2) (G.bsymm _ _ b04))
                    · rcases G.cover 1 2 (by decide) (by decide) (by decide) with r12|b12
                      · rcases G.cover 3 4 (by decide) (by decide) (by decide) with r34|b34
                        · exact Or.inl (cyc5 1 2 3 4 5 (by decide) r12 w2.1 r34 w4.1 (G.rsymm _ _ r15))
                        · exact Or.inr (cyc6 0 1 3 4 5 6 (by decide) w0.2 b13 b34 w4.2 b56 (G.bsymm _ _ b06))
                      · exact Or.inr (cyc6 0 1 2 3 5 6 (by decide) w0.2 b12 w2.2 b35 b56 (G.bsymm _ _ b06))
                · rcases G.cover 1 6 (by decide) (by decide) (by decide) with r16|b16
                  · rcases G.cover 2 6 (by decide) (by decide) (by decide) with r26|b26
                    · exact Or.inl (cyc5 1 5 4 2 6 (by decide) r15 (G.rsymm _ _ w4.1) (G.rsymm _ _ r24) r26 (G.rsymm _ _ r16))
                    · exact Or.inr (cyc6 0 2 6 4 5 3 (by decide) b02 b26 (G.bsymm _ _ b46) w4.2 (G.bsymm _ _ b35) (G.bsymm _ _ b03))
                  · exact Or.inr (cyc6 0 1 6 4 5 3 (by decide) w0.2 b16 (G.bsymm _ _ b46) w4.2 (G.bsymm _ _ b35) (G.bsymm _ _ b03))
          · rcases G.cover 5 6 (by decide) (by decide) (by decide) with r56|b56
            · rcases G.cover 0 6 (by decide) (by decide) (by decide) with r06|b06
              · exact Or.inl (cyc5 0 1 4 5 6 (by decide) w0.1 r14 w4.1 r56 (G.rsymm _ _ r06))
              · rcases G.cover 4 6 (by decide) (by decide) (by decide) with r46|b46
                · rcases G.cover 1 3 (by decide) (by decide) (by decide) with r13|b13
                  · rcases G.cover 3 6 (by decide) (by decide) (by decide) with r36|b36
                    · exact Or.inl (cyc5 1 3 6 4 5 (by decide) r13 r36 (G.rsymm _ _ r46) w4.1 (G.rsymm _ _ r15))
                    · rcases G.cover 2 6 (by decide) (by decide) (by decide) with r26|b26
                      · exact Or.inl (cyc5 1 3 2 6 4 (by decide) r13 (G.rsymm _ _ w2.1) r26 (G.rsymm _ _ r46) (G.rsymm _ _ r14))
                      · rcases G.cover 3 5 (by decide) (by decide) (by decide) with r35|b35
                        · exact Or.inl (cyc5 1 3 5 6 4 (by decide) r13 r35 r56 (G.rsymm _ _ r46) (G.rsymm _ _ r14))
                        · exact Or.inr (cyc6 0 2 4 5 3 6 (by decide) b02 b24 w4.2 (G.bsymm _ _ b35) b36 (G.bsymm _ _ b06))
                  · rcases G.cover 0 5 (by decide) (by decide) (by decide) with r05|b05
                    · exact Or.inl (cyc5 0 1 4 6 5 (by decide) w0.1 r14 r46 (G.rsymm _ _ r56) (G.rsymm _ _ r05))
                    · exact Or.inr (cyc6 0 1 3 2 4 5 (by decide) w0.2 b13 (G.bsymm _ _ w2.2) b24 w4.2 (G.bsymm _ _ b05))
                · rcases G.cover 3 5 (by decide) (by decide) (by decide) with r35|b35
                  · rcases G.cover 1 2 (by decide) (by decide) (by decide) with r12|b12
                    · exact Or.inl (cyc5 1 2 3 5 4 (by decide) r12 w2.1 r35 (G.rsymm _ _ w4.1) (G.rsymm _ _ r14))
                    · rcases G.cover 1 3 (by decide) (by decide) (by decide) with r13|b13
                      · rcases G.cover 2 5 (by decide) (by decide) (by decide) with r25|b25
                        · exact Or.inl (cyc5 1 3 2 5 4 (by decide) r13 (G.rsymm _ _ w2.1) r25 (G.rsymm _ _ w4.1) (G.rsymm _ _ r14))
                        · exact Or.inr (cyc6 0 1 2 5 4 6 (by decide) w0.2 b12 b25 (G.bsymm _ _ w4.2) b46 (G.bsymm _ _ b06))
                      · exact Or.inr (cyc6 0 1 3 2 4 6 (by decide) w0.2 b13 (G.bsymm _ _ w2.2) b24 b46 (G.bsymm _ _ b06))
                  · exact Or.inr (cyc6 0 2 3 5 4 6 (by decide) b02 w2.2 b35 (G.bsymm _ _ w4.2) b46 (G.bsymm _ _ b06))
            · rcases G.cover 1 6 (by decide) (by decide) (by decide) with r16|b16
              · rcases G.cover 0 6 (by decide) (by decide) (by decide) with r06|b06
                · rcases G.cover 3 6 (by decide) (by decide) (by decide) with r36|b36
                  · rcases G.cover 3 5 (by decide) (by decide) (by decide) with r35|b35
                    · exact Or.inl (cyc5 0 1 5 3 6 (by decide) w0.1 r15 (G.rsymm _ _ r35) r36 (G.rsymm _ _ r06))
                    · rcases G.cover 3 4 (by decide) (by decide) (by decide) with r34|b34
                      · exact Or.inl (cyc5 0 1 4 3 6 (by decide) w0.1 r14 (G.rsymm _ _ r34) r36 (G.rsymm _ _ r06))
                      · rcases G.cover 4 6 (by decide) (by decide) (by decide) with r46|b46
                        · exact Or.inl (cyc5 0 1 5 4 6 (by decide) w0.1 r15 (G.rsymm _ _ w4.1) r46 (G.rsymm _ _ r06))
                        · exact Or.inr (cyc6 0 2 4 6 5 3 (by decide) b02 b24 b46 (G.bsymm _ _ b56) (G.bsymm _ _ b35) (G.bsymm _ _ b03))
                  · exact Or.inr (cyc6 0 2 4 5 6 3 (by decide) b02 b24 w4.2 b56 (G.bsymm _ _ b36) (G.bsymm _ _ b03))
                · exact Or.inr (cyc6 0 3 2 4 5 6 (by decide) b03 (G.bsymm _ _ w2.2) b24 w4.2 b56 (G.bsymm _ _ b06))
              · exact Or.inr (cyc6 0 1 6 5 4 2 (by decide) w0.2 b16 (G.bsymm _ _ b56) (G.bsymm _ _ w4.2) (G.bsymm _ _ b24) (G.bsymm _ _ b02))
        · rcases G.cover 2 4 (by decide) (by decide) (by decide) with r24|b24
          · rcases G.cover 3 4 (by decide) (by decide) (by decide) with r34|b34
            · rcases G.cover 2 6 (by decide) (by decide) (by decide) with r26|b26
              · rcases G.cover 0 6 (by decide) (by decide) (by decide) with r06|b06
                · exact Or.inl (cyc5 0 1 4 2 6 (by decide) w0.1 r14 (G.rsymm _ _ r24) r26 (G.rsymm _ _ r06))
                · rcases G.cover 1 6 (by decide) (by decide) (by decide) with r16|b16
                  · exact Or.inl (cyc5 1 4 3 2 6 (by decide) r14 (G.rsymm _ _ r34) (G.rsymm _ _ w2.1) r26 (G.rsymm _ _ r16))
                  · rcases G.cover 2 5 (by decide) (by decide) (by decide) with r25|b25
                    · rcases G.cover 1 3 (by decide) (by decide) (by decide) with r13|b13
                      · exact Or.inl (cyc5 1 3 2 5 4 (by decide) r13 (G.rsymm _ _ w2.1) r25 (G.rsymm _ _ w4.1) (G.rsymm _ _ r14))
                      · rcases G.cover 5 6 (by decide) (by decide) (by decide) with r56|b56
                        · exact Or.inl (cyc5 2 3 4 5 6 (by decide) w2.1 r34 w4.1 r56 (G.rsymm _ _ r26))
                        · exact Or.inr (cyc6 0 2 3 1 5 6 (by decide) b02 w2.2 (G.bsymm _ _ b13) b15 b56 (G.bsymm _ _ b06))
                    · exact Or.inr (cyc6 0 3 2 5 1 6 (by decide) b03 (G.bsymm _ _ w2.2) b25 (G.bsymm _ _ b15) b16 (G.bsymm _ _ b06))
              · rcases G.cover 4 6 (by decide) (by decide) (by decide) with r46|b46
                · rcases G.cover 5 6 (by decide) (by decide) (by decide) with r56|b56
                  · rcases G.cover 3 6 (by decide) (by decide) (by decide) with r36|b36
                    · exact Or.inl (cyc5 2 3 6 5 4 (by decide) w2.1 r36 (G.rsymm _ _ r56) (G.rsymm _ _ w4.1) (G.rsymm _ _ r24))
                    · rcases G.cover 2 5 (by decide) (by decide) (by decide) with r25|b25
                      · exact Or.inl (cyc5 2 3 4 6 5 (by decide) w2.1 r34 r46 (G.rsymm _ _ r56) (G.rsymm _ _ r25))
                      · exact Or.inr (cyc6 0 1 5 2 6 3 (by decide) w0.2 b15 (G.bsymm _ _ b25) b26 (G.bsymm _ _ b36) (G.bsymm _ _ b03))
                  · exact Or.inr (cyc6 0 1 5 6 2 3 (by decide) w0.2 b15 b56 (G.bsymm _ _ b26) w2.2 (G.bsymm _ _ b03))
                · exact Or.inr (cyc6 0 1 5 4 6 2 (by decide) w0.2 b15 (G.bsymm _ _ w4.2) b46 (G.bsymm _ _ b26) (G.bsymm _ _ b02))
            · exact Or.inr (cyc6 0 1 5 4 3 2 (by decide) w0.2 b15 (G.bsymm _ _ w4.2) (G.bsymm _ _ b34) (G.bsymm _ _ w2.2) (G.bsymm _ _ b02))
          · exact Or.inr (cyc6 0 1 5 4 2 3 (by decide) w0.2 b15 (G.bsymm _ _ w4.2) (G.bsymm _ _ b24) w2.2 (G.bsymm _ _ b03))
    · rcases G.cover 3 5 (by decide) (by decide) (by decide) with r35|b35
      · rcases G.cover 3 6 (by decide) (by decide) (by decide) with r36|b36
        · rcases G.cover 0 6 (by decide) (by decide) (by decide) with r06|b06
          · rcases G.cover 0 4 (by decide) (by decide) (by decide) with r04|b04
            · exact Or.inl (cyc5 0 4 5 3 6 (by decide) r04 w4.1 (G.rsymm _ _ r35) r36 (G.rsymm _ _ r06))
            · rcases G.cover 1 5 (by decide) (by decide) (by decide) with r15|b15
              · exact Or.inl (cyc5 0 1 5 3 6 (by decide) w0.1 r15 (G.rsymm _ _ r35) r36 (G.rsymm _ _ r06))
              · rcases G.cover 1 3 (by decide) (by decide) (by decide) with r13|b13
                · rcases G.cover 2 6 (by decide) (by decide) (by decide) with r26|b26
                  · exact Or.inl (cyc5 0 1 3 2 6 (by decide) w0.1 r13 (G.rsymm _ _ w2.1) r26 (G.rsymm _ _ r06))
                  · rcases G.cover 5 6 (by decide) (by decide) (by decide) with r56|b56
                    · exact Or.inl (cyc5 0 1 3 5 6 (by decide) w0.1 r13 r35 r56 (G.rsymm _ _ r06))
                    · exact Or.inr (cyc6 0 1 4 5 6 2 (by decide) w0.2 b14 w4.2 b56 (G.bsymm _ _ b26) (G.bsymm _ _ b02))
                · exact Or.inr (cyc6 0 2 3 1 5 4 (by decide) b02 w2.2 (G.bsymm _ _ b13) b15 (G.bsymm _ _ w4.2) (G.bsymm _ _ b04))
          · rcases G.cover 5 6 (by decide) (by decide) (by decide) with r56|b56
            · rcases G.cover 2 4 (by decide) (by decide) (by decide) with r24|b24
              · exact Or.inl (cyc5 2 3 6 5 4 (by decide) w2.1 r36 (G.rsymm _ _ r56) (G.rsymm _ _ w4.1) (G.rsymm _ _ r24))
              · rcases G.cover 1 6 (by decide) (by decide) (by decide) with r16|b16
                · rcases G.cover 0 3 (by decide) (by decide) (by decide) with r03|b03
                  · exact Or.inl (cyc5 0 1 6 5 3 (by decide) w0.1 r16 (G.rsymm _ _ r56) (G.rsymm _ _ r35) (G.rsymm _ _ r03))
                  · rcases G.cover 1 5 (by decide) (by decide) (by decide) with r15|b15
                    · rcases G.cover 1 2 (by decide) (by decide) (by decide) with r12|b12
                      · exact Or.inl (cyc5 1 2 3 5 6 (by decide) r12 w2.1 r35 r56 (G.rsymm _ _ r16))
                      · rcases G.cover 4 6 (by decide) (by decide) (by decide) with r46|b46
                        · rcases G.cover 1 3 (by decide) (by decide) (by decide) with r13|b13
                          · exact Or.inl (cyc5 1 3 5 4 6 (by decide) r13 r35 (G.rsymm _ _ w4.1) r46 (G.rsymm _ _ r16))
                          · rcases G.cover 0 5 (by decide) (by decide) (by decide) with r05|b05
                            · exact Or.inl (cyc5 0 1 6 4 5 (by decide) w0.1 r16 (G.rsymm _ _ r46) w4.1 (G.rsymm _ _ r05))
                            · exact Or.inr (cyc6 0 1 3 2 4 5 (by decide) w0.2 b13 (G.bsymm _ _ w2.2) b24 w4.2 (G.bsymm _ _ b05))
                        · exact Or.inr (cyc6 0 3 2 1 4 6 (by decide) b03 (G.bsymm _ _ w2.2) (G.bsymm _ _ b12) b14 b46 (G.bsymm _ _ b06))
                    · exact Or.inr (cyc6 0 1 5 4 2 3 (by decide) w0.2 b15 (G.bsymm _ _ w4.2) (G.bsymm _ _ b24) w2.2 (G.bsymm _ _ b03))
                · rcases G.cover 2 5 (by decide) (by decide) (by decide) with r25|b25
                  · rcases G.cover 3 4 (by decide) (by decide) (by decide) with r34|b34
                    · rcases G.cover 2 6 (by decide) (by decide) (by decide) with r26|b26
                      · exact Or.inl (cyc5 2 3 4 5 6 (by decide) w2.1 r34 w4.1 r56 (G.rsymm _ _ r26))
                      · rcases G.cover 0 5 (by decide) (by decide) (by decide) with r05|b05
                        · rcases G.cover 1 3 (by decide) (by decide) (by decide) with r13|b13
                          · exact Or.inl (cyc5 0 1 3 2 5 (by decide) w0.1 r13 (G.rsymm _ _ w2.1) r25 (G.rsymm _ _ r05))
                          · rcases G.cover 4 6 (by decide) (by decide) (by decide) with r46|b46
                            · exact Or.inl (cyc5 2 3 6 4 5 (by decide) w2.1 r36 (G.rsymm _ _ r46) w4.1 (G.rsymm _ _ r25))
                            · exact Or.inr (cyc6 0 1 3 2 4 6 (by decide) w0.2 b13 (G.bsymm _ _ w2.2) b24 b46 (G.bsymm _ _ b06))
                        · exact Or.inr (cyc6 0 1 6 2 4 5 (by decide) w0.2 b16 (G.bsymm _ _ b26) b24 w4.2 (G.bsymm _ _ b05))
                    · exact Or.inr (cyc6 0 2 3 4 1 6 (by decide) b02 w2.2 b34 (G.bsymm _ _ b14) b16 (G.bsymm _ _ b06))
                  · exact Or.inr (cyc6 0 2 5 4 1 6 (by decide) b02 b25 (G.bsymm _ _ w4.2) (G.bsymm _ _ b14) b16 (G.bsymm _ _ b06))
            · rcases G.cover 3 4 (by decide) (by decide) (by decide) with r34|b34
              · rcases G.cover 2 6 (by decide) (by decide) (by decide) with r26|b26
                · rcases G.cover 2 5 (by decide) (by decide) (by decide) with r25|b25
                  · exact Or.inl (cyc5 2 5 4 3 6 (by decide) r25 (G.rsymm _ _ w4.1) (G.rsymm _ _ r34) r36 (G.rsymm _ _ r26))
                  · rcases G.cover 4 6 (by decide) (by decide) (by decide) with r46|b46
                    · exact Or.inl (cyc5 2 3 5 4 6 (by decide) w2.1 r35 (G.rsymm _ _ w4.1) r46 (G.rsymm _ _ r26))
                    · exact Or.inr (cyc6 0 1 4 6 5 2 (by decide) w0.2 b14 b46 (G.bsymm _ _ b56) (G.bsymm _ _ b25) (G.bsymm _ _ b02))
                · exact Or.inr (cyc6 0 1 4 5 6 2 (by decide) w0.2 b14 w4.2 b56 (G.bsymm _ _ b26) (G.bsymm _ _ b02))
              · exact Or.inr (cyc6 0 2 3 4 5 6 (by decide) b02 w2.2 b34 w4.2 b56 (G.bsymm _ _ b06))
        · rcases G.cover 4 6 (by decide) (by decide) (by decide) with r46|b46
          · rcases G.cover 5 6 (by decide) (by decide) (by decide) with r56|b56
            · rcases G.cover 2 6 (by decide) (by decide) (by decide) with r26|b26
              · exact Or.inl (cyc5 2 3 5 4 6 (by decide) w2.1 r35 (G.rsymm _ _ w4.1) r46 (G.rsymm _ _ r26))
              · rcases G.cover 3 4 (by decide) (by decide) (by decide) with r34|b34
                · rcases G.cover 1 6 (by decide) (by decide) (by decide) with r16|b16
                  · rcases G.cover 1 3 (by decide) (by decide) (by decide) with r13|b13
                    · exact Or.inl (cyc5 1 3 4 5 6 (by decide) r13 r34 w4.1 r56 (G.rsymm _ _ r16))
                    · rcases G.cover 0 3 (by decide) (by decide) (by decide) with r03|b03
                      · exact Or.inl (cyc5 0 1 6 4 3 (by decide) w0.1 r16 (G.rsymm _ _ r46) (G.rsymm _ _ r34) (G.rsymm _ _ r03))
                      · rcases G.cover 2 5 (by decide) (by decide) (by decide) with r25|b25
                        · exact Or.inl (cyc5 2 3 4 6 5 (by decide) w2.1 r34 r46 (G.rsymm _ _ r56) (G.rsymm _ _ r25))
                        · exact Or.inr (cyc6 0 1 4 5 2 3 (by decide) w0.2 b14 w4.2 (G.bsymm _ _ b25) w2.2 (G.bsymm _ _ b03))
                  · rcases G.cover 2 5 (by decide) (by decide) (by decide) with r25|b25
                    · exact Or.inl (cyc5 2 3 4 6 5 (by decide) w2.1 r34 r46 (G.rsymm _ _ r56) (G.rsymm _ _ r25))
                    · exact Or.inr (cyc6 1 4 5 2 3 6 (by decide) b14 w4.2 (G.bsymm _ _ b25) w2.2 b36 (G.bsymm _ _ b16))
                · exact Or.inr (cyc6 0 1 4 3 6 2 (by decide) w0.2 b14 (G.bsymm _ _ b34) b36 (G.bsymm _ _ b26) (G.bsymm _ _ b02))
            · rcases G.cover 2 6 (by decide) (by decide) (by decide) with r26|b26
              · exact Or.inl (cyc5 2 3 5 4 6 (by decide) w2.1 r35 (G.rsymm _ _ w4.1) r46 (G.rsymm _ _ r26))
              · exact Or.inr (cyc6 0 1 4 5 6 2 (by decide) w0.2 b14 w4.2 b56 (G.bsymm _ _ b26) (G.bsymm _ _ b02))
          · exact Or.inr (cyc6 0 1 4 6 3 2 (by decide) w0.2 b14 b46 (G.bsymm _ _ b36) (G.bsymm _ _ w2.2) (G.bsymm _ _ b02))
      · exact Or.inr (cyc6 0 1 4 5 3 2 (by decide) w0.2 b14 w4.2 (G.bsymm _ _ b35) (G.bsymm _ _ w2.2) (G.bsymm _ _ b02))

/-- Finite base for the five-cycle row. This proof has 149 leaves. -/
theorem seed57 (G : Game 8) : Has 8 5 G.red ∨ Has 8 7 G.blue := by
  have w0 := G.pair (a := 0) (b := 1) (by decide) (by decide) ⟨rfl,by decide⟩
  have w2 := G.pair (a := 2) (b := 3) (by decide) (by decide) ⟨rfl,by decide⟩
  have w4 := G.pair (a := 4) (b := 5) (by decide) (by decide) ⟨rfl,by decide⟩
  have w6 := G.pair (a := 6) (b := 7) (by decide) (by decide) ⟨rfl,by decide⟩
  rcases G.cover 0 2 (by decide) (by decide) (by decide) with r02|b02
  · rcases G.cover 1 4 (by decide) (by decide) (by decide) with r14|b14
    · rcases G.cover 2 5 (by decide) (by decide) (by decide) with r25|b25
      · exact Or.inl (cyc5 0 1 4 5 2 (by decide) w0.1 r14 w4.1 (G.rsymm _ _ r25) (G.rsymm _ _ r02))
      · rcases G.cover 3 4 (by decide) (by decide) (by decide) with r34|b34
        · exact Or.inl (cyc5 0 1 4 3 2 (by decide) w0.1 r14 (G.rsymm _ _ r34) (G.rsymm _ _ w2.1) (G.rsymm _ _ r02))
        · rcases G.cover 3 5 (by decide) (by decide) (by decide) with r35|b35
          · rcases G.cover 0 4 (by decide) (by decide) (by decide) with r04|b04
            · exact Or.inl (cyc5 0 2 3 5 4 (by decide) r02 w2.1 r35 (G.rsymm _ _ w4.1) (G.rsymm _ _ r04))
            · rcases G.cover 1 2 (by decide) (by decide) (by decide) with r12|b12
              · exact Or.inl (cyc5 1 2 3 5 4 (by decide) r12 w2.1 r35 (G.rsymm _ _ w4.1) (G.rsymm _ _ r14))
              · rcases G.cover 0 3 (by decide) (by decide) (by decide) with r03|b03
                · exact Or.inl (cyc5 0 1 4 5 3 (by decide) w0.1 r14 w4.1 (G.rsymm _ _ r35) (G.rsymm _ _ r03))
                · rcases G.cover 1 5 (by decide) (by decide) (by decide) with r15|b15
                  · exact Or.inl (cyc5 0 1 5 3 2 (by decide) w0.1 r15 (G.rsymm _ _ r35) (G.rsymm _ _ w2.1) (G.rsymm _ _ r02))
                  · rcases G.cover 0 6 (by decide) (by decide) (by decide) with r06|b06
                    · rcases G.cover 5 6 (by decide) (by decide) (by decide) with r56|b56
                      · exact Or.inl (cyc5 0 1 4 5 6 (by decide) w0.1 r14 w4.1 r56 (G.rsymm _ _ r06))
                      · rcases G.cover 4 7 (by decide) (by decide) (by decide) with r47|b47
                        · exact Or.inl (cyc5 0 1 4 7 6 (by decide) w0.1 r14 r47 (G.rsymm _ _ w6.1) (G.rsymm _ _ r06))
                        · exact Or.inr (cyc7 0 1 2 5 6 7 4 (by decide) w0.2 b12 b25 b56 w6.2 (G.bsymm _ _ b47) (G.bsymm _ _ b04))
                    · rcases G.cover 1 7 (by decide) (by decide) (by decide) with r17|b17
                      · rcases G.cover 3 7 (by decide) (by decide) (by decide) with r37|b37
                        · exact Or.inl (cyc5 0 1 7 3 2 (by decide) w0.1 r17 (G.rsymm _ _ r37) (G.rsymm _ _ w2.1) (G.rsymm _ _ r02))
                        · exact Or.inr (cyc7 0 1 5 2 3 7 6 (by decide) w0.2 b15 (G.bsymm _ _ b25) w2.2 b37 (G.bsymm _ _ w6.2) (G.bsymm _ _ b06))
                      · exact Or.inr (cyc7 0 3 2 5 1 7 6 (by decide) b03 (G.bsymm _ _ w2.2) b25 (G.bsymm _ _ b15) b17 (G.bsymm _ _ w6.2) (G.bsymm _ _ b06))
          · rcases G.cover 0 6 (by decide) (by decide) (by decide) with r06|b06
            · rcases G.cover 4 7 (by decide) (by decide) (by decide) with r47|b47
              · exact Or.inl (cyc5 0 1 4 7 6 (by decide) w0.1 r14 r47 (G.rsymm _ _ w6.1) (G.rsymm _ _ r06))
              · rcases G.cover 5 6 (by decide) (by decide) (by decide) with r56|b56
                · exact Or.inl (cyc5 0 1 4 5 6 (by decide) w0.1 r14 w4.1 r56 (G.rsymm _ _ r06))
                · rcases G.cover 3 7 (by decide) (by decide) (by decide) with r37|b37
                  · exact Or.inl (cyc5 0 2 3 7 6 (by decide) r02 w2.1 r37 (G.rsymm _ _ w6.1) (G.rsymm _ _ r06))
                  · rcases G.cover 1 6 (by decide) (by decide) (by decide) with r16|b16
                    · rcases G.cover 1 3 (by decide) (by decide) (by decide) with r13|b13
                      · exact Or.inl (cyc5 0 2 3 1 6 (by decide) r02 w2.1 (G.rsymm _ _ r13) r16 (G.rsymm _ _ r06))
                      · rcases G.cover 0 7 (by decide) (by decide) (by decide) with r07|b07
                        · rcases G.cover 0 4 (by decide) (by decide) (by decide) with r04|b04
                          · exact Or.inl (cyc5 0 4 1 6 7 (by decide) r04 (G.rsymm _ _ r14) r16 w6.1 (G.rsymm _ _ r07))
                          · exact Or.inr (cyc7 0 1 3 7 6 5 4 (by decide) w0.2 b13 b37 (G.bsymm _ _ w6.2) (G.bsymm _ _ b56) (G.bsymm _ _ w4.2) (G.bsymm _ _ b04))
                        · exact Or.inr (cyc7 0 1 3 2 5 4 7 (by decide) w0.2 b13 (G.bsymm _ _ w2.2) b25 (G.bsymm _ _ w4.2) b47 (G.bsymm _ _ b07))
                    · rcases G.cover 1 2 (by decide) (by decide) (by decide) with r12|b12
                      · rcases G.cover 0 5 (by decide) (by decide) (by decide) with r05|b05
                        · exact Or.inl (cyc5 0 2 1 4 5 (by decide) r02 (G.rsymm _ _ r12) r14 w4.1 (G.rsymm _ _ r05))
                        · exact Or.inr (cyc7 0 1 6 7 3 2 5 (by decide) w0.2 b16 w6.2 (G.bsymm _ _ b37) (G.bsymm _ _ w2.2) b25 (G.bsymm _ _ b05))
                      · exact Or.inr (cyc7 1 2 3 5 4 7 6 (by decide) b12 w2.2 b35 (G.bsymm _ _ w4.2) b47 (G.bsymm _ _ w6.2) (G.bsymm _ _ b16))
            · rcases G.cover 1 2 (by decide) (by decide) (by decide) with r12|b12
              · rcases G.cover 0 5 (by decide) (by decide) (by decide) with r05|b05
                · exact Or.inl (cyc5 0 2 1 4 5 (by decide) r02 (G.rsymm _ _ r12) r14 w4.1 (G.rsymm _ _ r05))
                · rcases G.cover 2 7 (by decide) (by decide) (by decide) with r27|b27
                  · rcases G.cover 4 7 (by decide) (by decide) (by decide) with r47|b47
                    · exact Or.inl (cyc5 0 1 4 7 2 (by decide) w0.1 r14 r47 (G.rsymm _ _ r27) (G.rsymm _ _ r02))
                    · exact Or.inr (cyc7 0 5 2 3 4 7 6 (by decide) b05 (G.bsymm _ _ b25) w2.2 b34 b47 (G.bsymm _ _ w6.2) (G.bsymm _ _ b06))
                  · exact Or.inr (cyc7 0 5 4 3 2 7 6 (by decide) b05 (G.bsymm _ _ w4.2) (G.bsymm _ _ b34) (G.bsymm _ _ w2.2) b27 (G.bsymm _ _ w6.2) (G.bsymm _ _ b06))
              · rcases G.cover 4 7 (by decide) (by decide) (by decide) with r47|b47
                · rcases G.cover 4 6 (by decide) (by decide) (by decide) with r46|b46
                  · rcases G.cover 3 7 (by decide) (by decide) (by decide) with r37|b37
                    · rcases G.cover 2 6 (by decide) (by decide) (by decide) with r26|b26
                      · exact Or.inl (cyc5 0 1 4 6 2 (by decide) w0.1 r14 r46 (G.rsymm _ _ r26) (G.rsymm _ _ r02))
                      · rcases G.cover 1 3 (by decide) (by decide) (by decide) with r13|b13
                        · exact Or.inl (cyc5 1 3 7 6 4 (by decide) r13 r37 (G.rsymm _ _ w6.1) (G.rsymm _ _ r46) (G.rsymm _ _ r14))
                        · exact Or.inr (cyc7 0 1 3 4 5 2 6 (by decide) w0.2 b13 b34 w4.2 (G.bsymm _ _ b25) b26 (G.bsymm _ _ b06))
                    · exact Or.inr (cyc7 0 1 2 5 3 7 6 (by decide) w0.2 b12 b25 (G.bsymm _ _ b35) b37 (G.bsymm _ _ w6.2) (G.bsymm _ _ b06))
                  · exact Or.inr (cyc7 0 1 2 3 5 4 6 (by decide) w0.2 b12 w2.2 b35 (G.bsymm _ _ w4.2) b46 (G.bsymm _ _ b06))
                · exact Or.inr (cyc7 0 1 2 3 4 7 6 (by decide) w0.2 b12 w2.2 b34 b47 (G.bsymm _ _ w6.2) (G.bsymm _ _ b06))
    · rcases G.cover 3 6 (by decide) (by decide) (by decide) with r36|b36
      · rcases G.cover 0 7 (by decide) (by decide) (by decide) with r07|b07
        · exact Or.inl (cyc5 0 2 3 6 7 (by decide) r02 w2.1 r36 w6.1 (G.rsymm _ _ r07))
        · rcases G.cover 1 6 (by decide) (by decide) (by decide) with r16|b16
          · exact Or.inl (cyc5 0 1 6 3 2 (by decide) w0.1 r16 (G.rsymm _ _ r36) (G.rsymm _ _ w2.1) (G.rsymm _ _ r02))
          · rcases G.cover 3 5 (by decide) (by decide) (by decide) with r35|b35
            · rcases G.cover 0 4 (by decide) (by decide) (by decide) with r04|b04
              · exact Or.inl (cyc5 0 2 3 5 4 (by decide) r02 w2.1 r35 (G.rsymm _ _ w4.1) (G.rsymm _ _ r04))
              · rcases G.cover 1 5 (by decide) (by decide) (by decide) with r15|b15
                · exact Or.inl (cyc5 0 1 5 3 2 (by decide) w0.1 r15 (G.rsymm _ _ r35) (G.rsymm _ _ w2.1) (G.rsymm _ _ r02))
                · rcases G.cover 4 7 (by decide) (by decide) (by decide) with r47|b47
                  · exact Or.inl (cyc5 3 5 4 7 6 (by decide) r35 (G.rsymm _ _ w4.1) r47 (G.rsymm _ _ w6.1) (G.rsymm _ _ r36))
                  · rcases G.cover 2 6 (by decide) (by decide) (by decide) with r26|b26
                    · rcases G.cover 2 4 (by decide) (by decide) (by decide) with r24|b24
                      · exact Or.inl (cyc5 2 4 5 3 6 (by decide) r24 w4.1 (G.rsymm _ _ r35) r36 (G.rsymm _ _ r26))
                      · rcases G.cover 3 7 (by decide) (by decide) (by decide) with r37|b37
                        · rcases G.cover 0 3 (by decide) (by decide) (by decide) with r03|b03
                          · exact Or.inl (cyc5 0 2 6 7 3 (by decide) r02 r26 w6.1 (G.rsymm _ _ r37) (G.rsymm _ _ r03))
                          · exact Or.inr (cyc7 0 1 6 7 4 2 3 (by decide) w0.2 b16 w6.2 (G.bsymm _ _ b47) (G.bsymm _ _ b24) w2.2 (G.bsymm _ _ b03))
                        · exact Or.inr (cyc7 0 1 5 4 2 3 7 (by decide) w0.2 b15 (G.bsymm _ _ w4.2) (G.bsymm _ _ b24) w2.2 b37 (G.bsymm _ _ b07))
                    · rcases G.cover 2 5 (by decide) (by decide) (by decide) with r25|b25
                      · rcases G.cover 1 3 (by decide) (by decide) (by decide) with r13|b13
                        · exact Or.inl (cyc5 0 1 3 5 2 (by decide) w0.1 r13 r35 (G.rsymm _ _ r25) (G.rsymm _ _ r02))
                        · exact Or.inr (cyc7 0 1 3 2 6 7 4 (by decide) w0.2 b13 (G.bsymm _ _ w2.2) b26 w6.2 (G.bsymm _ _ b47) (G.bsymm _ _ b04))
                      · exact Or.inr (cyc7 0 1 4 5 2 6 7 (by decide) w0.2 b14 w4.2 (G.bsymm _ _ b25) b26 w6.2 (G.bsymm _ _ b07))
            · rcases G.cover 2 7 (by decide) (by decide) (by decide) with r27|b27
              · rcases G.cover 0 3 (by decide) (by decide) (by decide) with r03|b03
                · exact Or.inl (cyc5 0 2 7 6 3 (by decide) r02 r27 (G.rsymm _ _ w6.1) (G.rsymm _ _ r36) (G.rsymm _ _ r03))
                · exact Or.inr (cyc7 0 3 5 4 1 6 7 (by decide) b03 b35 (G.bsymm _ _ w4.2) (G.bsymm _ _ b14) b16 w6.2 (G.bsymm _ _ b07))
              · exact Or.inr (cyc7 0 1 4 5 3 2 7 (by decide) w0.2 b14 w4.2 (G.bsymm _ _ b35) (G.bsymm _ _ w2.2) b27 (G.bsymm _ _ b07))
      · rcases G.cover 1 7 (by decide) (by decide) (by decide) with r17|b17
        · rcases G.cover 3 7 (by decide) (by decide) (by decide) with r37|b37
          · exact Or.inl (cyc5 0 1 7 3 2 (by decide) w0.1 r17 (G.rsymm _ _ r37) (G.rsymm _ _ w2.1) (G.rsymm _ _ r02))
          · rcases G.cover 2 6 (by decide) (by decide) (by decide) with r26|b26
            · exact Or.inl (cyc5 0 1 7 6 2 (by decide) w0.1 r17 (G.rsymm _ _ w6.1) (G.rsymm _ _ r26) (G.rsymm _ _ r02))
            · rcases G.cover 0 7 (by decide) (by decide) (by decide) with r07|b07
              · rcases G.cover 1 3 (by decide) (by decide) (by decide) with r13|b13
                · exact Or.inl (cyc5 0 2 3 1 7 (by decide) r02 w2.1 (G.rsymm _ _ r13) r17 (G.rsymm _ _ r07))
                · rcases G.cover 5 7 (by decide) (by decide) (by decide) with r57|b57
                  · rcases G.cover 2 5 (by decide) (by decide) (by decide) with r25|b25
                    · exact Or.inl (cyc5 0 1 7 5 2 (by decide) w0.1 r17 (G.rsymm _ _ r57) (G.rsymm _ _ r25) (G.rsymm _ _ r02))
                    · exact Or.inr (cyc7 1 3 7 6 2 5 4 (by decide) b13 b37 (G.bsymm _ _ w6.2) (G.bsymm _ _ b26) b25 (G.bsymm _ _ w4.2) (G.bsymm _ _ b14))
                  · exact Or.inr (cyc7 1 3 2 6 7 5 4 (by decide) b13 (G.bsymm _ _ w2.2) b26 w6.2 (G.bsymm _ _ b57) (G.bsymm _ _ w4.2) (G.bsymm _ _ b14))
              · rcases G.cover 2 5 (by decide) (by decide) (by decide) with r25|b25
                · rcases G.cover 2 4 (by decide) (by decide) (by decide) with r24|b24
                  · rcases G.cover 5 6 (by decide) (by decide) (by decide) with r56|b56
                    · rcases G.cover 4 7 (by decide) (by decide) (by decide) with r47|b47
                      · exact Or.inl (cyc5 0 1 7 4 2 (by decide) w0.1 r17 (G.rsymm _ _ r47) (G.rsymm _ _ r24) (G.rsymm _ _ r02))
                      · rcases G.cover 0 6 (by decide) (by decide) (by decide) with r06|b06
                        · exact Or.inl (cyc5 0 2 4 5 6 (by decide) r02 r24 w4.1 r56 (G.rsymm _ _ r06))
                        · exact Or.inr (cyc7 0 1 4 7 3 2 6 (by decide) w0.2 b14 b47 (G.bsymm _ _ b37) (G.bsymm _ _ w2.2) b26 (G.bsymm _ _ b06))
                    · exact Or.inr (cyc7 0 1 4 5 6 3 7 (by decide) w0.2 b14 w4.2 b56 (G.bsymm _ _ b36) b37 (G.bsymm _ _ b07))
                  · exact Or.inr (cyc7 0 1 4 2 3 6 7 (by decide) w0.2 b14 (G.bsymm _ _ b24) w2.2 b36 w6.2 (G.bsymm _ _ b07))
                · exact Or.inr (cyc7 0 1 4 5 2 3 7 (by decide) w0.2 b14 w4.2 (G.bsymm _ _ b25) w2.2 b37 (G.bsymm _ _ b07))
        · rcases G.cover 2 5 (by decide) (by decide) (by decide) with r25|b25
          · rcases G.cover 3 5 (by decide) (by decide) (by decide) with r35|b35
            · rcases G.cover 0 4 (by decide) (by decide) (by decide) with r04|b04
              · exact Or.inl (cyc5 0 2 3 5 4 (by decide) r02 w2.1 r35 (G.rsymm _ _ w4.1) (G.rsymm _ _ r04))
              · rcases G.cover 2 4 (by decide) (by decide) (by decide) with r24|b24
                · rcases G.cover 1 5 (by decide) (by decide) (by decide) with r15|b15
                  · exact Or.inl (cyc5 0 1 5 3 2 (by decide) w0.1 r15 (G.rsymm _ _ r35) (G.rsymm _ _ w2.1) (G.rsymm _ _ r02))
                  · rcases G.cover 0 3 (by decide) (by decide) (by decide) with r03|b03
                    · exact Or.inl (cyc5 0 2 4 5 3 (by decide) r02 r24 w4.1 (G.rsymm _ _ r35) (G.rsymm _ _ r03))
                    · exact Or.inr (cyc7 0 3 6 7 1 5 4 (by decide) b03 b36 w6.2 (G.bsymm _ _ b17) b15 (G.bsymm _ _ w4.2) (G.bsymm _ _ b04))
                · exact Or.inr (cyc7 0 1 7 6 3 2 4 (by decide) w0.2 b17 (G.bsymm _ _ w6.2) (G.bsymm _ _ b36) (G.bsymm _ _ w2.2) b24 (G.bsymm _ _ b04))
            · rcases G.cover 0 4 (by decide) (by decide) (by decide) with r04|b04
              · rcases G.cover 0 7 (by decide) (by decide) (by decide) with r07|b07
                · rcases G.cover 5 6 (by decide) (by decide) (by decide) with r56|b56
                  · exact Or.inl (cyc5 0 4 5 6 7 (by decide) r04 w4.1 r56 w6.1 (G.rsymm _ _ r07))
                  · rcases G.cover 2 7 (by decide) (by decide) (by decide) with r27|b27
                    · exact Or.inl (cyc5 0 4 5 2 7 (by decide) r04 w4.1 (G.rsymm _ _ r25) r27 (G.rsymm _ _ r07))
                    · exact Or.inr (cyc7 1 4 5 6 3 2 7 (by decide) b14 w4.2 b56 (G.bsymm _ _ b36) (G.bsymm _ _ w2.2) b27 (G.bsymm _ _ b17))
                · exact Or.inr (cyc7 0 1 4 5 3 6 7 (by decide) w0.2 b14 w4.2 (G.bsymm _ _ b35) b36 w6.2 (G.bsymm _ _ b07))
              · exact Or.inr (cyc7 0 1 7 6 3 5 4 (by decide) w0.2 b17 (G.bsymm _ _ w6.2) (G.bsymm _ _ b36) b35 (G.bsymm _ _ w4.2) (G.bsymm _ _ b04))
          · exact Or.inr (cyc7 1 4 5 2 3 6 7 (by decide) b14 w4.2 (G.bsymm _ _ b25) w2.2 b36 w6.2 (G.bsymm _ _ b17))
  · rcases G.cover 4 6 (by decide) (by decide) (by decide) with r46|b46
    · rcases G.cover 1 5 (by decide) (by decide) (by decide) with r15|b15
      · rcases G.cover 1 7 (by decide) (by decide) (by decide) with r17|b17
        · exact Or.inl (cyc5 1 5 4 6 7 (by decide) r15 (G.rsymm _ _ w4.1) r46 w6.1 (G.rsymm _ _ r17))
        · rcases G.cover 0 6 (by decide) (by decide) (by decide) with r06|b06
          · exact Or.inl (cyc5 0 1 5 4 6 (by decide) w0.1 r15 (G.rsymm _ _ w4.1) r46 (G.rsymm _ _ r06))
          · rcases G.cover 3 4 (by decide) (by decide) (by decide) with r34|b34
            · rcases G.cover 1 2 (by decide) (by decide) (by decide) with r12|b12
              · exact Or.inl (cyc5 1 2 3 4 5 (by decide) r12 w2.1 r34 w4.1 (G.rsymm _ _ r15))
              · rcases G.cover 0 3 (by decide) (by decide) (by decide) with r03|b03
                · exact Or.inl (cyc5 0 1 5 4 3 (by decide) w0.1 r15 (G.rsymm _ _ w4.1) (G.rsymm _ _ r34) (G.rsymm _ _ r03))
                · rcases G.cover 2 7 (by decide) (by decide) (by decide) with r27|b27
                  · exact Or.inl (cyc5 2 3 4 6 7 (by decide) w2.1 r34 r46 w6.1 (G.rsymm _ _ r27))
                  · rcases G.cover 5 6 (by decide) (by decide) (by decide) with r56|b56
                    · rcases G.cover 2 5 (by decide) (by decide) (by decide) with r25|b25
                      · exact Or.inl (cyc5 2 3 4 6 5 (by decide) w2.1 r34 r46 (G.rsymm _ _ r56) (G.rsymm _ _ r25))
                      · rcases G.cover 4 7 (by decide) (by decide) (by decide) with r47|b47
                        · rcases G.cover 1 4 (by decide) (by decide) (by decide) with r14|b14
                          · exact Or.inl (cyc5 1 4 7 6 5 (by decide) r14 r47 (G.rsymm _ _ w6.1) (G.rsymm _ _ r56) (G.rsymm _ _ r15))
                          · exact Or.inr (cyc7 0 1 4 5 2 7 6 (by decide) w0.2 b14 w4.2 (G.bsymm _ _ b25) b27 (G.bsymm _ _ w6.2) (G.bsymm _ _ b06))
                        · exact Or.inr (cyc7 0 1 2 5 4 7 6 (by decide) w0.2 b12 b25 (G.bsymm _ _ w4.2) b47 (G.bsymm _ _ w6.2) (G.bsymm _ _ b06))
                    · rcases G.cover 3 5 (by decide) (by decide) (by decide) with r35|b35
                      · rcases G.cover 0 4 (by decide) (by decide) (by decide) with r04|b04
                        · exact Or.inl (cyc5 0 1 5 3 4 (by decide) w0.1 r15 (G.rsymm _ _ r35) r34 (G.rsymm _ _ r04))
                        · exact Or.inr (cyc7 0 1 2 7 6 5 4 (by decide) w0.2 b12 b27 (G.bsymm _ _ w6.2) (G.bsymm _ _ b56) (G.bsymm _ _ w4.2) (G.bsymm _ _ b04))
                      · exact Or.inr (cyc7 0 1 7 6 5 3 2 (by decide) w0.2 b17 (G.bsymm _ _ w6.2) (G.bsymm _ _ b56) (G.bsymm _ _ b35) (G.bsymm _ _ w2.2) (G.bsymm _ _ b02))
            · rcases G.cover 5 7 (by decide) (by decide) (by decide) with r57|b57
              · rcases G.cover 1 4 (by decide) (by decide) (by decide) with r14|b14
                · exact Or.inl (cyc5 1 4 6 7 5 (by decide) r14 r46 w6.1 (G.rsymm _ _ r57) (G.rsymm _ _ r15))
                · exact Or.inr (cyc7 0 2 3 4 1 7 6 (by decide) b02 w2.2 b34 (G.bsymm _ _ b14) b17 (G.bsymm _ _ w6.2) (G.bsymm _ _ b06))
              · exact Or.inr (cyc7 0 1 7 5 4 3 2 (by decide) w0.2 b17 (G.bsymm _ _ b57) (G.bsymm _ _ w4.2) (G.bsymm _ _ b34) (G.bsymm _ _ w2.2) (G.bsymm _ _ b02))
      · rcases G.cover 3 7 (by decide) (by decide) (by decide) with r37|b37
        · rcases G.cover 2 4 (by decide) (by decide) (by decide) with r24|b24
          · exact Or.inl (cyc5 2 3 7 6 4 (by decide) w2.1 r37 (G.rsymm _ _ w6.1) (G.rsymm _ _ r46) (G.rsymm _ _ r24))
          · rcases G.cover 3 5 (by decide) (by decide) (by decide) with r35|b35
            · exact Or.inl (cyc5 3 5 4 6 7 (by decide) r35 (G.rsymm _ _ w4.1) r46 w6.1 (G.rsymm _ _ r37))
            · rcases G.cover 0 7 (by decide) (by decide) (by decide) with r07|b07
              · rcases G.cover 1 4 (by decide) (by decide) (by decide) with r14|b14
                · exact Or.inl (cyc5 0 1 4 6 7 (by decide) w0.1 r14 r46 w6.1 (G.rsymm _ _ r07))
                · rcases G.cover 0 5 (by decide) (by decide) (by decide) with r05|b05
                  · exact Or.inl (cyc5 0 5 4 6 7 (by decide) r05 (G.rsymm _ _ w4.1) r46 w6.1 (G.rsymm _ _ r07))
                  · rcases G.cover 1 2 (by decide) (by decide) (by decide) with r12|b12
                    · exact Or.inl (cyc5 0 1 2 3 7 (by decide) w0.1 r12 w2.1 r37 (G.rsymm _ _ r07))
                    · rcases G.cover 3 6 (by decide) (by decide) (by decide) with r36|b36
                      · rcases G.cover 1 6 (by decide) (by decide) (by decide) with r16|b16
                        · exact Or.inl (cyc5 0 1 6 3 7 (by decide) w0.1 r16 (G.rsymm _ _ r36) r37 (G.rsymm _ _ r07))
                        · rcases G.cover 5 7 (by decide) (by decide) (by decide) with r57|b57
                          · exact Or.inl (cyc5 3 6 4 5 7 (by decide) r36 (G.rsymm _ _ r46) w4.1 r57 (G.rsymm _ _ r37))
                          · exact Or.inr (cyc7 0 1 6 7 5 3 2 (by decide) w0.2 b16 w6.2 (G.bsymm _ _ b57) (G.bsymm _ _ b35) (G.bsymm _ _ w2.2) (G.bsymm _ _ b02))
                      · rcases G.cover 4 7 (by decide) (by decide) (by decide) with r47|b47
                        · rcases G.cover 0 6 (by decide) (by decide) (by decide) with r06|b06
                          · rcases G.cover 1 7 (by decide) (by decide) (by decide) with r17|b17
                            · exact Or.inl (cyc5 0 1 7 4 6 (by decide) w0.1 r17 (G.rsymm _ _ r47) r46 (G.rsymm _ _ r06))
                            · exact Or.inr (cyc7 1 5 4 2 3 6 7 (by decide) b15 (G.bsymm _ _ w4.2) (G.bsymm _ _ b24) w2.2 b36 w6.2 (G.bsymm _ _ b17))
                          · exact Or.inr (cyc7 0 1 5 4 2 3 6 (by decide) w0.2 b15 (G.bsymm _ _ w4.2) (G.bsymm _ _ b24) w2.2 b36 (G.bsymm _ _ b06))
                        · exact Or.inr (cyc7 0 1 4 7 6 3 2 (by decide) w0.2 b14 b47 (G.bsymm _ _ w6.2) (G.bsymm _ _ b36) (G.bsymm _ _ w2.2) (G.bsymm _ _ b02))
              · rcases G.cover 1 6 (by decide) (by decide) (by decide) with r16|b16
                · rcases G.cover 2 6 (by decide) (by decide) (by decide) with r26|b26
                  · rcases G.cover 0 3 (by decide) (by decide) (by decide) with r03|b03
                    · exact Or.inl (cyc5 0 1 6 2 3 (by decide) w0.1 r16 (G.rsymm _ _ r26) w2.1 (G.rsymm _ _ r03))
                    · rcases G.cover 1 7 (by decide) (by decide) (by decide) with r17|b17
                      · exact Or.inl (cyc5 1 6 2 3 7 (by decide) r16 (G.rsymm _ _ r26) w2.1 r37 (G.rsymm _ _ r17))
                      · exact Or.inr (cyc7 0 3 2 4 5 1 7 (by decide) b03 (G.bsymm _ _ w2.2) b24 w4.2 (G.bsymm _ _ b15) b17 (G.bsymm _ _ b07))
                  · exact Or.inr (cyc7 0 1 5 3 2 6 7 (by decide) w0.2 b15 (G.bsymm _ _ b35) (G.bsymm _ _ w2.2) b26 w6.2 (G.bsymm _ _ b07))
                · exact Or.inr (cyc7 0 2 3 5 1 6 7 (by decide) b02 w2.2 b35 (G.bsymm _ _ b15) b16 w6.2 (G.bsymm _ _ b07))
        · rcases G.cover 4 7 (by decide) (by decide) (by decide) with r47|b47
          · rcases G.cover 5 6 (by decide) (by decide) (by decide) with r56|b56
            · rcases G.cover 0 5 (by decide) (by decide) (by decide) with r05|b05
              · rcases G.cover 0 7 (by decide) (by decide) (by decide) with r07|b07
                · exact Or.inl (cyc5 0 5 4 6 7 (by decide) r05 (G.rsymm _ _ w4.1) r46 w6.1 (G.rsymm _ _ r07))
                · rcases G.cover 1 7 (by decide) (by decide) (by decide) with r17|b17
                  · exact Or.inl (cyc5 0 1 7 4 5 (by decide) w0.1 r17 (G.rsymm _ _ r47) w4.1 (G.rsymm _ _ r05))
                  · rcases G.cover 0 4 (by decide) (by decide) (by decide) with r04|b04
                    · exact Or.inl (cyc5 0 4 7 6 5 (by decide) r04 r47 (G.rsymm _ _ w6.1) (G.rsymm _ _ r56) (G.rsymm _ _ r05))
                    · exact Or.inr (cyc7 0 2 3 7 1 5 4 (by decide) b02 w2.2 b37 (G.bsymm _ _ b17) b15 (G.bsymm _ _ w4.2) (G.bsymm _ _ b04))
              · rcases G.cover 1 6 (by decide) (by decide) (by decide) with r16|b16
                · rcases G.cover 0 4 (by decide) (by decide) (by decide) with r04|b04
                  · exact Or.inl (cyc5 0 1 6 5 4 (by decide) w0.1 r16 (G.rsymm _ _ r56) (G.rsymm _ _ w4.1) (G.rsymm _ _ r04))
                  · rcases G.cover 1 7 (by decide) (by decide) (by decide) with r17|b17
                    · exact Or.inl (cyc5 1 6 5 4 7 (by decide) r16 (G.rsymm _ _ r56) (G.rsymm _ _ w4.1) r47 (G.rsymm _ _ r17))
                    · exact Or.inr (cyc7 0 2 3 7 1 5 4 (by decide) b02 w2.2 b37 (G.bsymm _ _ b17) b15 (G.bsymm _ _ w4.2) (G.bsymm _ _ b04))
                · exact Or.inr (cyc7 0 2 3 7 6 1 5 (by decide) b02 w2.2 b37 (G.bsymm _ _ w6.2) (G.bsymm _ _ b16) b15 (G.bsymm _ _ b05))
            · exact Or.inr (cyc7 0 1 5 6 7 3 2 (by decide) w0.2 b15 b56 w6.2 (G.bsymm _ _ b37) (G.bsymm _ _ w2.2) (G.bsymm _ _ b02))
          · exact Or.inr (cyc7 0 1 5 4 7 3 2 (by decide) w0.2 b15 (G.bsymm _ _ w4.2) b47 (G.bsymm _ _ b37) (G.bsymm _ _ w2.2) (G.bsymm _ _ b02))
    · rcases G.cover 1 5 (by decide) (by decide) (by decide) with r15|b15
      · rcases G.cover 0 7 (by decide) (by decide) (by decide) with r07|b07
        · rcases G.cover 4 7 (by decide) (by decide) (by decide) with r47|b47
          · exact Or.inl (cyc5 0 1 5 4 7 (by decide) w0.1 r15 (G.rsymm _ _ w4.1) r47 (G.rsymm _ _ r07))
          · rcases G.cover 5 6 (by decide) (by decide) (by decide) with r56|b56
            · exact Or.inl (cyc5 0 1 5 6 7 (by decide) w0.1 r15 r56 w6.1 (G.rsymm _ _ r07))
            · rcases G.cover 1 7 (by decide) (by decide) (by decide) with r17|b17
              · rcases G.cover 0 4 (by decide) (by decide) (by decide) with r04|b04
                · exact Or.inl (cyc5 0 4 5 1 7 (by decide) r04 w4.1 (G.rsymm _ _ r15) r17 (G.rsymm _ _ r07))
                · rcases G.cover 3 7 (by decide) (by decide) (by decide) with r37|b37
                  · rcases G.cover 3 5 (by decide) (by decide) (by decide) with r35|b35
                    · exact Or.inl (cyc5 0 1 5 3 7 (by decide) w0.1 r15 (G.rsymm _ _ r35) r37 (G.rsymm _ _ r07))
                    · exact Or.inr (cyc7 0 2 3 5 6 7 4 (by decide) b02 w2.2 b35 b56 w6.2 (G.bsymm _ _ b47) (G.bsymm _ _ b04))
                  · exact Or.inr (cyc7 0 2 3 7 6 5 4 (by decide) b02 w2.2 b37 (G.bsymm _ _ w6.2) (G.bsymm _ _ b56) (G.bsymm _ _ w4.2) (G.bsymm _ _ b04))
              · rcases G.cover 3 5 (by decide) (by decide) (by decide) with r35|b35
                · rcases G.cover 2 5 (by decide) (by decide) (by decide) with r25|b25
                  · rcases G.cover 3 6 (by decide) (by decide) (by decide) with r36|b36
                    · rcases G.cover 2 7 (by decide) (by decide) (by decide) with r27|b27
                      · exact Or.inl (cyc5 0 1 5 2 7 (by decide) w0.1 r15 (G.rsymm _ _ r25) r27 (G.rsymm _ _ r07))
                      · rcases G.cover 1 6 (by decide) (by decide) (by decide) with r16|b16
                        · exact Or.inl (cyc5 1 5 2 3 6 (by decide) r15 (G.rsymm _ _ r25) w2.1 r36 (G.rsymm _ _ r16))
                        · exact Or.inr (cyc7 0 1 6 5 4 7 2 (by decide) w0.2 b16 (G.bsymm _ _ b56) (G.bsymm _ _ w4.2) b47 (G.bsymm _ _ b27) (G.bsymm _ _ b02))
                    · exact Or.inr (cyc7 0 1 7 4 6 3 2 (by decide) w0.2 b17 (G.bsymm _ _ b47) b46 (G.bsymm _ _ b36) (G.bsymm _ _ w2.2) (G.bsymm _ _ b02))
                  · exact Or.inr (cyc7 0 1 7 6 4 5 2 (by decide) w0.2 b17 (G.bsymm _ _ w6.2) (G.bsymm _ _ b46) w4.2 (G.bsymm _ _ b25) (G.bsymm _ _ b02))
                · exact Or.inr (cyc7 0 1 7 4 5 3 2 (by decide) w0.2 b17 (G.bsymm _ _ b47) w4.2 (G.bsymm _ _ b35) (G.bsymm _ _ w2.2) (G.bsymm _ _ b02))
        · rcases G.cover 3 5 (by decide) (by decide) (by decide) with r35|b35
          · rcases G.cover 3 4 (by decide) (by decide) (by decide) with r34|b34
            · rcases G.cover 1 2 (by decide) (by decide) (by decide) with r12|b12
              · exact Or.inl (cyc5 1 2 3 4 5 (by decide) r12 w2.1 r34 w4.1 (G.rsymm _ _ r15))
              · rcases G.cover 2 5 (by decide) (by decide) (by decide) with r25|b25
                · rcases G.cover 0 3 (by decide) (by decide) (by decide) with r03|b03
                  · exact Or.inl (cyc5 0 1 5 2 3 (by decide) w0.1 r15 (G.rsymm _ _ r25) w2.1 (G.rsymm _ _ r03))
                  · rcases G.cover 1 4 (by decide) (by decide) (by decide) with r14|b14
                    · exact Or.inl (cyc5 1 4 3 2 5 (by decide) r14 (G.rsymm _ _ r34) (G.rsymm _ _ w2.1) r25 (G.rsymm _ _ r15))
                    · exact Or.inr (cyc7 0 3 2 1 4 6 7 (by decide) b03 (G.bsymm _ _ w2.2) (G.bsymm _ _ b12) b14 b46 w6.2 (G.bsymm _ _ b07))
                · exact Or.inr (cyc7 0 1 2 5 4 6 7 (by decide) w0.2 b12 b25 (G.bsymm _ _ w4.2) b46 w6.2 (G.bsymm _ _ b07))
            · rcases G.cover 1 2 (by decide) (by decide) (by decide) with r12|b12
              · rcases G.cover 1 7 (by decide) (by decide) (by decide) with r17|b17
                · rcases G.cover 3 6 (by decide) (by decide) (by decide) with r36|b36
                  · exact Or.inl (cyc5 1 2 3 6 7 (by decide) r12 w2.1 r36 w6.1 (G.rsymm _ _ r17))
                  · rcases G.cover 5 7 (by decide) (by decide) (by decide) with r57|b57
                    · exact Or.inl (cyc5 1 2 3 5 7 (by decide) r12 w2.1 r35 r57 (G.rsymm _ _ r17))
                    · exact Or.inr (cyc7 0 2 3 6 4 5 7 (by decide) b02 w2.2 b36 (G.bsymm _ _ b46) w4.2 b57 (G.bsymm _ _ b07))
                · exact Or.inr (cyc7 0 1 7 6 4 3 2 (by decide) w0.2 b17 (G.bsymm _ _ w6.2) (G.bsymm _ _ b46) (G.bsymm _ _ b34) (G.bsymm _ _ w2.2) (G.bsymm _ _ b02))
              · exact Or.inr (cyc7 0 1 2 3 4 6 7 (by decide) w0.2 b12 w2.2 b34 b46 w6.2 (G.bsymm _ _ b07))
          · exact Or.inr (cyc7 0 2 3 5 4 6 7 (by decide) b02 w2.2 b35 (G.bsymm _ _ w4.2) b46 w6.2 (G.bsymm _ _ b07))
      · rcases G.cover 2 7 (by decide) (by decide) (by decide) with r27|b27
        · rcases G.cover 3 6 (by decide) (by decide) (by decide) with r36|b36
          · rcases G.cover 3 7 (by decide) (by decide) (by decide) with r37|b37
            · rcases G.cover 1 2 (by decide) (by decide) (by decide) with r12|b12
              · rcases G.cover 1 6 (by decide) (by decide) (by decide) with r16|b16
                · exact Or.inl (cyc5 1 2 3 7 6 (by decide) r12 w2.1 r37 (G.rsymm _ _ w6.1) (G.rsymm _ _ r16))
                · rcases G.cover 0 6 (by decide) (by decide) (by decide) with r06|b06
                  · exact Or.inl (cyc5 0 1 2 3 6 (by decide) w0.1 r12 w2.1 r36 (G.rsymm _ _ r06))
                  · rcases G.cover 1 3 (by decide) (by decide) (by decide) with r13|b13
                    · exact Or.inl (cyc5 1 2 7 6 3 (by decide) r12 r27 (G.rsymm _ _ w6.1) (G.rsymm _ _ r36) (G.rsymm _ _ r13))
                    · exact Or.inr (cyc7 0 2 3 1 5 4 6 (by decide) b02 w2.2 (G.bsymm _ _ b13) b15 (G.bsymm _ _ w4.2) b46 (G.bsymm _ _ b06))
              · rcases G.cover 0 7 (by decide) (by decide) (by decide) with r07|b07
                · rcases G.cover 1 3 (by decide) (by decide) (by decide) with r13|b13
                  · exact Or.inl (cyc5 0 1 3 2 7 (by decide) w0.1 r13 (G.rsymm _ _ w2.1) r27 (G.rsymm _ _ r07))
                  · rcases G.cover 0 6 (by decide) (by decide) (by decide) with r06|b06
                    · exact Or.inl (cyc5 0 6 3 2 7 (by decide) r06 (G.rsymm _ _ r36) (G.rsymm _ _ w2.1) r27 (G.rsymm _ _ r07))
                    · exact Or.inr (cyc7 0 2 3 1 5 4 6 (by decide) b02 w2.2 (G.bsymm _ _ b13) b15 (G.bsymm _ _ w4.2) b46 (G.bsymm _ _ b06))
                · exact Or.inr (cyc7 0 2 1 5 4 6 7 (by decide) b02 (G.bsymm _ _ b12) b15 (G.bsymm _ _ w4.2) b46 w6.2 (G.bsymm _ _ b07))
            · rcases G.cover 1 2 (by decide) (by decide) (by decide) with r12|b12
              · rcases G.cover 0 6 (by decide) (by decide) (by decide) with r06|b06
                · exact Or.inl (cyc5 0 1 2 3 6 (by decide) w0.1 r12 w2.1 r36 (G.rsymm _ _ r06))
                · rcases G.cover 1 3 (by decide) (by decide) (by decide) with r13|b13
                  · exact Or.inl (cyc5 1 2 7 6 3 (by decide) r12 r27 (G.rsymm _ _ w6.1) (G.rsymm _ _ r36) (G.rsymm _ _ r13))
                  · exact Or.inr (cyc7 0 2 3 1 5 4 6 (by decide) b02 w2.2 (G.bsymm _ _ b13) b15 (G.bsymm _ _ w4.2) b46 (G.bsymm _ _ b06))
              · exact Or.inr (cyc7 1 2 3 7 6 4 5 (by decide) b12 w2.2 b37 (G.bsymm _ _ w6.2) (G.bsymm _ _ b46) w4.2 (G.bsymm _ _ b15))
          · exact Or.inr (cyc7 0 1 5 4 6 3 2 (by decide) w0.2 b15 (G.bsymm _ _ w4.2) b46 (G.bsymm _ _ b36) (G.bsymm _ _ w2.2) (G.bsymm _ _ b02))
        · exact Or.inr (cyc7 0 1 5 4 6 7 2 (by decide) w0.2 b15 (G.bsymm _ _ w4.2) b46 w6.2 (G.bsymm _ _ b27) (G.bsymm _ _ b02))

/-- Finite base for the five-cycle row. This proof has 546 leaves. -/
theorem seed58 (G : Game 9) : Has 9 5 G.red ∨ Has 9 8 G.blue := by
  have w0 := G.pair (a := 0) (b := 1) (by decide) (by decide) ⟨rfl,by decide⟩
  have w2 := G.pair (a := 2) (b := 3) (by decide) (by decide) ⟨rfl,by decide⟩
  have w4 := G.pair (a := 4) (b := 5) (by decide) (by decide) ⟨rfl,by decide⟩
  have w6 := G.pair (a := 6) (b := 7) (by decide) (by decide) ⟨rfl,by decide⟩
  rcases G.cover 0 2 (by decide) (by decide) (by decide) with r02|b02
  · rcases G.cover 1 4 (by decide) (by decide) (by decide) with r14|b14
    · rcases G.cover 2 5 (by decide) (by decide) (by decide) with r25|b25
      · exact Or.inl (cyc5 0 1 4 5 2 (by decide) w0.1 r14 w4.1 (G.rsymm _ _ r25) (G.rsymm _ _ r02))
      · rcases G.cover 3 4 (by decide) (by decide) (by decide) with r34|b34
        · exact Or.inl (cyc5 0 1 4 3 2 (by decide) w0.1 r14 (G.rsymm _ _ r34) (G.rsymm _ _ w2.1) (G.rsymm _ _ r02))
        · rcases G.cover 3 5 (by decide) (by decide) (by decide) with r35|b35
          · rcases G.cover 0 4 (by decide) (by decide) (by decide) with r04|b04
            · exact Or.inl (cyc5 0 2 3 5 4 (by decide) r02 w2.1 r35 (G.rsymm _ _ w4.1) (G.rsymm _ _ r04))
            · rcases G.cover 1 5 (by decide) (by decide) (by decide) with r15|b15
              · exact Or.inl (cyc5 0 1 5 3 2 (by decide) w0.1 r15 (G.rsymm _ _ r35) (G.rsymm _ _ w2.1) (G.rsymm _ _ r02))
              · rcases G.cover 0 3 (by decide) (by decide) (by decide) with r03|b03
                · exact Or.inl (cyc5 0 1 4 5 3 (by decide) w0.1 r14 w4.1 (G.rsymm _ _ r35) (G.rsymm _ _ r03))
                · rcases G.cover 1 2 (by decide) (by decide) (by decide) with r12|b12
                  · exact Or.inl (cyc5 1 2 3 5 4 (by decide) r12 w2.1 r35 (G.rsymm _ _ w4.1) (G.rsymm _ _ r14))
                  · rcases G.cover 0 6 (by decide) (by decide) (by decide) with r06|b06
                    · rcases G.cover 5 6 (by decide) (by decide) (by decide) with r56|b56
                      · exact Or.inl (cyc5 0 1 4 5 6 (by decide) w0.1 r14 w4.1 r56 (G.rsymm _ _ r06))
                      · rcases G.cover 4 7 (by decide) (by decide) (by decide) with r47|b47
                        · exact Or.inl (cyc5 0 1 4 7 6 (by decide) w0.1 r14 r47 (G.rsymm _ _ w6.1) (G.rsymm _ _ r06))
                        · exact Or.inr (cyc8 0 1 2 5 6 7 4 3 (by decide) w0.2 b12 b25 b56 w6.2 (G.bsymm _ _ b47) (G.bsymm _ _ b34) (G.bsymm _ _ b03))
                    · rcases G.cover 1 7 (by decide) (by decide) (by decide) with r17|b17
                      · rcases G.cover 3 7 (by decide) (by decide) (by decide) with r37|b37
                        · exact Or.inl (cyc5 0 1 7 3 2 (by decide) w0.1 r17 (G.rsymm _ _ r37) (G.rsymm _ _ w2.1) (G.rsymm _ _ r02))
                        · exact Or.inr (cyc8 0 1 2 5 4 3 7 6 (by decide) w0.2 b12 b25 (G.bsymm _ _ w4.2) (G.bsymm _ _ b34) b37 (G.bsymm _ _ w6.2) (G.bsymm _ _ b06))
                      · exact Or.inr (cyc8 0 3 4 5 2 1 7 6 (by decide) b03 b34 w4.2 (G.bsymm _ _ b25) (G.bsymm _ _ b12) b17 (G.bsymm _ _ w6.2) (G.bsymm _ _ b06))
          · rcases G.cover 0 6 (by decide) (by decide) (by decide) with r06|b06
            · rcases G.cover 4 7 (by decide) (by decide) (by decide) with r47|b47
              · exact Or.inl (cyc5 0 1 4 7 6 (by decide) w0.1 r14 r47 (G.rsymm _ _ w6.1) (G.rsymm _ _ r06))
              · rcases G.cover 5 6 (by decide) (by decide) (by decide) with r56|b56
                · exact Or.inl (cyc5 0 1 4 5 6 (by decide) w0.1 r14 w4.1 r56 (G.rsymm _ _ r06))
                · rcases G.cover 3 7 (by decide) (by decide) (by decide) with r37|b37
                  · exact Or.inl (cyc5 0 2 3 7 6 (by decide) r02 w2.1 r37 (G.rsymm _ _ w6.1) (G.rsymm _ _ r06))
                  · rcases G.cover 1 2 (by decide) (by decide) (by decide) with r12|b12
                    · rcases G.cover 4 6 (by decide) (by decide) (by decide) with r46|b46
                      · exact Or.inl (cyc5 0 2 1 4 6 (by decide) r02 (G.rsymm _ _ r12) r14 r46 (G.rsymm _ _ r06))
                      · rcases G.cover 1 7 (by decide) (by decide) (by decide) with r17|b17
                        · exact Or.inl (cyc5 0 2 1 7 6 (by decide) r02 (G.rsymm _ _ r12) r17 (G.rsymm _ _ w6.1) (G.rsymm _ _ r06))
                        · rcases G.cover 0 4 (by decide) (by decide) (by decide) with r04|b04
                          · rcases G.cover 0 3 (by decide) (by decide) (by decide) with r03|b03
                            · exact Or.inl (cyc5 0 3 2 1 4 (by decide) r03 (G.rsymm _ _ w2.1) (G.rsymm _ _ r12) r14 (G.rsymm _ _ r04))
                            · exact Or.inr (cyc8 0 1 7 6 4 5 2 3 (by decide) w0.2 b17 (G.bsymm _ _ w6.2) (G.bsymm _ _ b46) w4.2 (G.bsymm _ _ b25) w2.2 (G.bsymm _ _ b03))
                          · exact Or.inr (cyc8 0 1 7 6 5 2 3 4 (by decide) w0.2 b17 (G.bsymm _ _ w6.2) (G.bsymm _ _ b56) (G.bsymm _ _ b25) w2.2 b34 (G.bsymm _ _ b04))
                    · rcases G.cover 0 4 (by decide) (by decide) (by decide) with r04|b04
                      · rcases G.cover 0 7 (by decide) (by decide) (by decide) with r07|b07
                        · rcases G.cover 5 7 (by decide) (by decide) (by decide) with r57|b57
                          · exact Or.inl (cyc5 0 1 4 5 7 (by decide) w0.1 r14 w4.1 r57 (G.rsymm _ _ r07))
                          · rcases G.cover 0 3 (by decide) (by decide) (by decide) with r03|b03
                            · rcases G.cover 4 6 (by decide) (by decide) (by decide) with r46|b46
                              · exact Or.inl (cyc5 0 1 4 6 7 (by decide) w0.1 r14 r46 w6.1 (G.rsymm _ _ r07))
                              · rcases G.cover 0 5 (by decide) (by decide) (by decide) with r05|b05
                                · rcases G.cover 2 4 (by decide) (by decide) (by decide) with r24|b24
                                  · exact Or.inl (cyc5 0 1 4 2 3 (by decide) w0.1 r14 (G.rsymm _ _ r24) w2.1 (G.rsymm _ _ r03))
                                  · rcases G.cover 1 3 (by decide) (by decide) (by decide) with r13|b13
                                    · exact Or.inl (cyc5 0 2 3 1 4 (by decide) r02 w2.1 (G.rsymm _ _ r13) r14 (G.rsymm _ _ r04))
                                    · rcases G.cover 0 8 (by decide) (by decide) (by decide) with r08|b08
                                      · rcases G.cover 1 8 (by decide) (by decide) (by decide) with r18|b18
                                        · exact Or.inl (cyc5 0 5 4 1 8 (by decide) r05 (G.rsymm _ _ w4.1) (G.rsymm _ _ r14) r18 (G.rsymm _ _ r08))
                                        · rcases G.cover 6 8 (by decide) (by decide) (by decide) with r68|b68
                                          · rcases G.cover 7 8 (by decide) (by decide) (by decide) with r78|b78
                                            · rcases G.cover 4 8 (by decide) (by decide) (by decide) with r48|b48
                                              · exact Or.inl (cyc5 0 1 4 8 6 (by decide) w0.1 r14 r48 (G.rsymm _ _ r68) (G.rsymm _ _ r06))
                                              · exact Or.inr (cyc8 1 2 3 7 6 5 4 8 (by decide) b12 w2.2 b37 (G.bsymm _ _ w6.2) (G.bsymm _ _ b56) (G.bsymm _ _ w4.2) b48 (G.bsymm _ _ b18))
                                            · exact Or.inr (cyc8 1 2 3 4 5 6 7 8 (by decide) b12 w2.2 b34 w4.2 b56 w6.2 b78 (G.bsymm _ _ b18))
                                          · exact Or.inr (cyc8 1 2 3 4 5 7 6 8 (by decide) b12 w2.2 b34 w4.2 b57 (G.bsymm _ _ w6.2) b68 (G.bsymm _ _ b18))
                                      · rcases G.cover 6 8 (by decide) (by decide) (by decide) with r68|b68
                                        · rcases G.cover 7 8 (by decide) (by decide) (by decide) with r78|b78
                                          · rcases G.cover 4 8 (by decide) (by decide) (by decide) with r48|b48
                                            · exact Or.inl (cyc5 0 1 4 8 6 (by decide) w0.1 r14 r48 (G.rsymm _ _ r68) (G.rsymm _ _ r06))
                                            · exact Or.inr (cyc8 0 1 2 3 7 5 4 8 (by decide) w0.2 b12 w2.2 b37 (G.bsymm _ _ b57) (G.bsymm _ _ w4.2) b48 (G.bsymm _ _ b08))
                                          · exact Or.inr (cyc8 0 1 2 3 4 5 7 8 (by decide) w0.2 b12 w2.2 b34 w4.2 b57 b78 (G.bsymm _ _ b08))
                                        · exact Or.inr (cyc8 0 1 2 3 4 5 6 8 (by decide) w0.2 b12 w2.2 b34 w4.2 b56 b68 (G.bsymm _ _ b08))
                                · exact Or.inr (cyc8 0 1 2 3 7 6 4 5 (by decide) w0.2 b12 w2.2 b37 (G.bsymm _ _ w6.2) (G.bsymm _ _ b46) w4.2 (G.bsymm _ _ b05))
                            · exact Or.inr (cyc8 0 1 2 5 6 7 4 3 (by decide) w0.2 b12 b25 b56 w6.2 (G.bsymm _ _ b47) (G.bsymm _ _ b34) (G.bsymm _ _ b03))
                        · exact Or.inr (cyc8 0 1 2 3 4 5 6 7 (by decide) w0.2 b12 w2.2 b34 w4.2 b56 w6.2 (G.bsymm _ _ b07))
                      · exact Or.inr (cyc8 0 1 2 3 7 6 5 4 (by decide) w0.2 b12 w2.2 b37 (G.bsymm _ _ w6.2) (G.bsymm _ _ b56) (G.bsymm _ _ w4.2) (G.bsymm _ _ b04))
            · rcases G.cover 1 2 (by decide) (by decide) (by decide) with r12|b12
              · rcases G.cover 0 5 (by decide) (by decide) (by decide) with r05|b05
                · exact Or.inl (cyc5 0 2 1 4 5 (by decide) r02 (G.rsymm _ _ r12) r14 w4.1 (G.rsymm _ _ r05))
                · rcases G.cover 0 7 (by decide) (by decide) (by decide) with r07|b07
                  · rcases G.cover 4 7 (by decide) (by decide) (by decide) with r47|b47
                    · exact Or.inl (cyc5 0 2 1 4 7 (by decide) r02 (G.rsymm _ _ r12) r14 r47 (G.rsymm _ _ r07))
                    · rcases G.cover 1 6 (by decide) (by decide) (by decide) with r16|b16
                      · exact Or.inl (cyc5 0 2 1 6 7 (by decide) r02 (G.rsymm _ _ r12) r16 w6.1 (G.rsymm _ _ r07))
                      · exact Or.inr (cyc8 0 1 6 7 4 3 2 5 (by decide) w0.2 b16 w6.2 (G.bsymm _ _ b47) (G.bsymm _ _ b34) (G.bsymm _ _ w2.2) b25 (G.bsymm _ _ b05))
                  · rcases G.cover 2 6 (by decide) (by decide) (by decide) with r26|b26
                    · rcases G.cover 4 6 (by decide) (by decide) (by decide) with r46|b46
                      · exact Or.inl (cyc5 0 1 4 6 2 (by decide) w0.1 r14 r46 (G.rsymm _ _ r26) (G.rsymm _ _ r02))
                      · rcases G.cover 1 7 (by decide) (by decide) (by decide) with r17|b17
                        · exact Or.inl (cyc5 0 1 7 6 2 (by decide) w0.1 r17 (G.rsymm _ _ w6.1) (G.rsymm _ _ r26) (G.rsymm _ _ r02))
                        · exact Or.inr (cyc8 0 1 7 6 4 3 2 5 (by decide) w0.2 b17 (G.bsymm _ _ w6.2) (G.bsymm _ _ b46) (G.bsymm _ _ b34) (G.bsymm _ _ w2.2) b25 (G.bsymm _ _ b05))
                    · rcases G.cover 1 7 (by decide) (by decide) (by decide) with r17|b17
                      · rcases G.cover 1 3 (by decide) (by decide) (by decide) with r13|b13
                        · rcases G.cover 3 7 (by decide) (by decide) (by decide) with r37|b37
                          · exact Or.inl (cyc5 0 1 7 3 2 (by decide) w0.1 r17 (G.rsymm _ _ r37) (G.rsymm _ _ w2.1) (G.rsymm _ _ r02))
                          · rcases G.cover 1 6 (by decide) (by decide) (by decide) with r16|b16
                            · rcases G.cover 2 7 (by decide) (by decide) (by decide) with r27|b27
                              · exact Or.inl (cyc5 0 1 6 7 2 (by decide) w0.1 r16 w6.1 (G.rsymm _ _ r27) (G.rsymm _ _ r02))
                              · rcases G.cover 1 5 (by decide) (by decide) (by decide) with r15|b15
                                · rcases G.cover 2 4 (by decide) (by decide) (by decide) with r24|b24
                                  · exact Or.inl (cyc5 0 1 5 4 2 (by decide) w0.1 r15 (G.rsymm _ _ w4.1) (G.rsymm _ _ r24) (G.rsymm _ _ r02))
                                  · rcases G.cover 0 4 (by decide) (by decide) (by decide) with r04|b04
                                    · exact Or.inl (cyc5 0 2 1 5 4 (by decide) r02 (G.rsymm _ _ r12) r15 (G.rsymm _ _ w4.1) (G.rsymm _ _ r04))
                                    · rcases G.cover 6 8 (by decide) (by decide) (by decide) with r68|b68
                                      · rcases G.cover 2 8 (by decide) (by decide) (by decide) with r28|b28
                                        · exact Or.inl (cyc5 0 1 6 8 2 (by decide) w0.1 r16 r68 (G.rsymm _ _ r28) (G.rsymm _ _ r02))
                                        · rcases G.cover 1 8 (by decide) (by decide) (by decide) with r18|b18
                                          · rcases G.cover 4 8 (by decide) (by decide) (by decide) with r48|b48
                                            · exact Or.inl (cyc5 1 4 8 6 7 (by decide) r14 r48 (G.rsymm _ _ r68) w6.1 (G.rsymm _ _ r17))
                                            · exact Or.inr (cyc8 0 5 4 8 2 3 7 6 (by decide) b05 (G.bsymm _ _ w4.2) b48 (G.bsymm _ _ b28) w2.2 b37 (G.bsymm _ _ w6.2) (G.bsymm _ _ b06))
                                          · exact Or.inr (cyc8 0 1 8 2 4 3 7 6 (by decide) w0.2 b18 (G.bsymm _ _ b28) b24 (G.bsymm _ _ b34) b37 (G.bsymm _ _ w6.2) (G.bsymm _ _ b06))
                                      · rcases G.cover 1 8 (by decide) (by decide) (by decide) with r18|b18
                                        · rcases G.cover 4 8 (by decide) (by decide) (by decide) with r48|b48
                                          · rcases G.cover 3 8 (by decide) (by decide) (by decide) with r38|b38
                                            · exact Or.inl (cyc5 0 1 8 3 2 (by decide) w0.1 r18 (G.rsymm _ _ r38) (G.rsymm _ _ w2.1) (G.rsymm _ _ r02))
                                            · exact Or.inr (cyc8 0 4 5 2 3 8 6 7 (by decide) b04 w4.2 (G.bsymm _ _ b25) w2.2 b38 (G.bsymm _ _ b68) w6.2 (G.bsymm _ _ b07))
                                          · exact Or.inr (cyc8 0 4 8 6 7 2 3 5 (by decide) b04 b48 (G.bsymm _ _ b68) w6.2 (G.bsymm _ _ b27) w2.2 b35 (G.bsymm _ _ b05))
                                        · exact Or.inr (cyc8 0 1 8 6 2 3 4 5 (by decide) w0.2 b18 (G.bsymm _ _ b68) (G.bsymm _ _ b26) w2.2 b34 w4.2 (G.bsymm _ _ b05))
                                · exact Or.inr (cyc8 0 1 5 4 3 2 6 7 (by decide) w0.2 b15 (G.bsymm _ _ w4.2) (G.bsymm _ _ b34) (G.bsymm _ _ w2.2) b26 w6.2 (G.bsymm _ _ b07))
                            · exact Or.inr (cyc8 0 1 6 2 5 4 3 7 (by decide) w0.2 b16 (G.bsymm _ _ b26) b25 (G.bsymm _ _ w4.2) (G.bsymm _ _ b34) b37 (G.bsymm _ _ b07))
                        · exact Or.inr (cyc8 0 1 3 4 5 2 6 7 (by decide) w0.2 b13 b34 w4.2 (G.bsymm _ _ b25) b26 w6.2 (G.bsymm _ _ b07))
                      · exact Or.inr (cyc8 0 1 7 6 2 3 4 5 (by decide) w0.2 b17 (G.bsymm _ _ w6.2) (G.bsymm _ _ b26) w2.2 b34 w4.2 (G.bsymm _ _ b05))
              · rcases G.cover 4 7 (by decide) (by decide) (by decide) with r47|b47
                · rcases G.cover 2 7 (by decide) (by decide) (by decide) with r27|b27
                  · exact Or.inl (cyc5 0 1 4 7 2 (by decide) w0.1 r14 r47 (G.rsymm _ _ r27) (G.rsymm _ _ r02))
                  · rcases G.cover 1 5 (by decide) (by decide) (by decide) with r15|b15
                    · rcases G.cover 0 7 (by decide) (by decide) (by decide) with r07|b07
                      · exact Or.inl (cyc5 0 1 5 4 7 (by decide) w0.1 r15 (G.rsymm _ _ w4.1) r47 (G.rsymm _ _ r07))
                      · rcases G.cover 4 6 (by decide) (by decide) (by decide) with r46|b46
                        · rcases G.cover 5 6 (by decide) (by decide) (by decide) with r56|b56
                          · exact Or.inl (cyc5 1 4 7 6 5 (by decide) r14 r47 (G.rsymm _ _ w6.1) (G.rsymm _ _ r56) (G.rsymm _ _ r15))
                          · exact Or.inr (cyc8 0 1 2 3 4 5 6 7 (by decide) w0.2 b12 w2.2 b34 w4.2 b56 w6.2 (G.bsymm _ _ b07))
                        · exact Or.inr (cyc8 0 1 2 3 5 4 6 7 (by decide) w0.2 b12 w2.2 b35 (G.bsymm _ _ w4.2) b46 w6.2 (G.bsymm _ _ b07))
                    · exact Or.inr (cyc8 0 1 5 4 3 2 7 6 (by decide) w0.2 b15 (G.bsymm _ _ w4.2) (G.bsymm _ _ b34) (G.bsymm _ _ w2.2) b27 (G.bsymm _ _ w6.2) (G.bsymm _ _ b06))
                · exact Or.inr (cyc8 0 1 2 3 5 4 7 6 (by decide) w0.2 b12 w2.2 b35 (G.bsymm _ _ w4.2) b47 (G.bsymm _ _ w6.2) (G.bsymm _ _ b06))
    · rcases G.cover 3 6 (by decide) (by decide) (by decide) with r36|b36
      · rcases G.cover 0 7 (by decide) (by decide) (by decide) with r07|b07
        · exact Or.inl (cyc5 0 2 3 6 7 (by decide) r02 w2.1 r36 w6.1 (G.rsymm _ _ r07))
        · rcases G.cover 1 6 (by decide) (by decide) (by decide) with r16|b16
          · exact Or.inl (cyc5 0 1 6 3 2 (by decide) w0.1 r16 (G.rsymm _ _ r36) (G.rsymm _ _ w2.1) (G.rsymm _ _ r02))
          · rcases G.cover 1 7 (by decide) (by decide) (by decide) with r17|b17
            · rcases G.cover 2 6 (by decide) (by decide) (by decide) with r26|b26
              · exact Or.inl (cyc5 0 1 7 6 2 (by decide) w0.1 r17 (G.rsymm _ _ w6.1) (G.rsymm _ _ r26) (G.rsymm _ _ r02))
              · rcases G.cover 0 3 (by decide) (by decide) (by decide) with r03|b03
                · exact Or.inl (cyc5 0 1 7 6 3 (by decide) w0.1 r17 (G.rsymm _ _ w6.1) (G.rsymm _ _ r36) (G.rsymm _ _ r03))
                · rcases G.cover 5 7 (by decide) (by decide) (by decide) with r57|b57
                  · rcases G.cover 2 5 (by decide) (by decide) (by decide) with r25|b25
                    · exact Or.inl (cyc5 2 3 6 7 5 (by decide) w2.1 r36 w6.1 (G.rsymm _ _ r57) (G.rsymm _ _ r25))
                    · exact Or.inr (cyc8 0 3 2 5 4 1 6 7 (by decide) b03 (G.bsymm _ _ w2.2) b25 (G.bsymm _ _ w4.2) (G.bsymm _ _ b14) b16 w6.2 (G.bsymm _ _ b07))
                  · exact Or.inr (cyc8 0 1 4 5 7 6 2 3 (by decide) w0.2 b14 w4.2 b57 (G.bsymm _ _ w6.2) (G.bsymm _ _ b26) w2.2 (G.bsymm _ _ b03))
            · rcases G.cover 3 5 (by decide) (by decide) (by decide) with r35|b35
              · rcases G.cover 0 4 (by decide) (by decide) (by decide) with r04|b04
                · exact Or.inl (cyc5 0 2 3 5 4 (by decide) r02 w2.1 r35 (G.rsymm _ _ w4.1) (G.rsymm _ _ r04))
                · rcases G.cover 1 5 (by decide) (by decide) (by decide) with r15|b15
                  · exact Or.inl (cyc5 0 1 5 3 2 (by decide) w0.1 r15 (G.rsymm _ _ r35) (G.rsymm _ _ w2.1) (G.rsymm _ _ r02))
                  · rcases G.cover 4 7 (by decide) (by decide) (by decide) with r47|b47
                    · exact Or.inl (cyc5 3 5 4 7 6 (by decide) r35 (G.rsymm _ _ w4.1) r47 (G.rsymm _ _ w6.1) (G.rsymm _ _ r36))
                    · rcases G.cover 0 3 (by decide) (by decide) (by decide) with r03|b03
                      · rcases G.cover 2 4 (by decide) (by decide) (by decide) with r24|b24
                        · exact Or.inl (cyc5 0 2 4 5 3 (by decide) r02 r24 w4.1 (G.rsymm _ _ r35) (G.rsymm _ _ r03))
                        · rcases G.cover 2 7 (by decide) (by decide) (by decide) with r27|b27
                          · exact Or.inl (cyc5 0 2 7 6 3 (by decide) r02 r27 (G.rsymm _ _ w6.1) (G.rsymm _ _ r36) (G.rsymm _ _ r03))
                          · rcases G.cover 3 8 (by decide) (by decide) (by decide) with r38|b38
                            · rcases G.cover 1 8 (by decide) (by decide) (by decide) with r18|b18
                              · exact Or.inl (cyc5 0 1 8 3 2 (by decide) w0.1 r18 (G.rsymm _ _ r38) (G.rsymm _ _ w2.1) (G.rsymm _ _ r02))
                              · rcases G.cover 5 8 (by decide) (by decide) (by decide) with r58|b58
                                · rcases G.cover 2 8 (by decide) (by decide) (by decide) with r28|b28
                                  · exact Or.inl (cyc5 0 2 8 5 3 (by decide) r02 r28 (G.rsymm _ _ r58) (G.rsymm _ _ r35) (G.rsymm _ _ r03))
                                  · rcases G.cover 5 6 (by decide) (by decide) (by decide) with r56|b56
                                    · rcases G.cover 0 8 (by decide) (by decide) (by decide) with r08|b08
                                      · exact Or.inl (cyc5 0 2 3 5 8 (by decide) r02 w2.1 r35 r58 (G.rsymm _ _ r08))
                                      · exact Or.inr (cyc8 0 4 5 1 6 7 2 8 (by decide) b04 w4.2 (G.bsymm _ _ b15) b16 w6.2 (G.bsymm _ _ b27) b28 (G.bsymm _ _ b08))
                                    · exact Or.inr (cyc8 0 1 8 2 4 5 6 7 (by decide) w0.2 b18 (G.bsymm _ _ b28) b24 w4.2 b56 w6.2 (G.bsymm _ _ b07))
                                · rcases G.cover 2 8 (by decide) (by decide) (by decide) with r28|b28
                                  · rcases G.cover 6 8 (by decide) (by decide) (by decide) with r68|b68
                                    · exact Or.inl (cyc5 0 2 8 6 3 (by decide) r02 r28 (G.rsymm _ _ r68) (G.rsymm _ _ r36) (G.rsymm _ _ r03))
                                    · exact Or.inr (cyc8 0 1 5 8 6 7 2 4 (by decide) w0.2 b15 b58 (G.bsymm _ _ b68) w6.2 (G.bsymm _ _ b27) b24 (G.bsymm _ _ b04))
                                  · exact Or.inr (cyc8 0 1 6 7 2 8 5 4 (by decide) w0.2 b16 w6.2 (G.bsymm _ _ b27) b28 (G.bsymm _ _ b58) (G.bsymm _ _ w4.2) (G.bsymm _ _ b04))
                            · rcases G.cover 5 8 (by decide) (by decide) (by decide) with r58|b58
                              · rcases G.cover 6 8 (by decide) (by decide) (by decide) with r68|b68
                                · rcases G.cover 0 8 (by decide) (by decide) (by decide) with r08|b08
                                  · exact Or.inl (cyc5 0 2 3 5 8 (by decide) r02 w2.1 r35 r58 (G.rsymm _ _ r08))
                                  · exact Or.inr (cyc8 0 1 5 4 7 2 3 8 (by decide) w0.2 b15 (G.bsymm _ _ w4.2) b47 (G.bsymm _ _ b27) w2.2 b38 (G.bsymm _ _ b08))
                                · exact Or.inr (cyc8 0 1 4 2 3 8 6 7 (by decide) w0.2 b14 (G.bsymm _ _ b24) w2.2 b38 (G.bsymm _ _ b68) w6.2 (G.bsymm _ _ b07))
                              · exact Or.inr (cyc8 0 1 4 5 8 3 2 7 (by decide) w0.2 b14 w4.2 b58 (G.bsymm _ _ b38) (G.bsymm _ _ w2.2) b27 (G.bsymm _ _ b07))
                      · rcases G.cover 2 5 (by decide) (by decide) (by decide) with r25|b25
                        · rcases G.cover 2 6 (by decide) (by decide) (by decide) with r26|b26
                          · rcases G.cover 4 6 (by decide) (by decide) (by decide) with r46|b46
                            · exact Or.inl (cyc5 2 3 5 4 6 (by decide) w2.1 r35 (G.rsymm _ _ w4.1) r46 (G.rsymm _ _ r26))
                            · rcases G.cover 2 7 (by decide) (by decide) (by decide) with r27|b27
                              · exact Or.inl (cyc5 2 5 3 6 7 (by decide) r25 (G.rsymm _ _ r35) r36 w6.1 (G.rsymm _ _ r27))
                              · exact Or.inr (cyc8 0 1 5 4 6 7 2 3 (by decide) w0.2 b15 (G.bsymm _ _ w4.2) b46 w6.2 (G.bsymm _ _ b27) w2.2 (G.bsymm _ _ b03))
                          · exact Or.inr (cyc8 0 1 5 4 7 6 2 3 (by decide) w0.2 b15 (G.bsymm _ _ w4.2) b47 (G.bsymm _ _ w6.2) (G.bsymm _ _ b26) w2.2 (G.bsymm _ _ b03))
                        · exact Or.inr (cyc8 0 1 6 7 4 5 2 3 (by decide) w0.2 b16 w6.2 (G.bsymm _ _ b47) w4.2 (G.bsymm _ _ b25) w2.2 (G.bsymm _ _ b03))
              · rcases G.cover 2 6 (by decide) (by decide) (by decide) with r26|b26
                · rcases G.cover 1 3 (by decide) (by decide) (by decide) with r13|b13
                  · exact Or.inl (cyc5 0 1 3 6 2 (by decide) w0.1 r13 r36 (G.rsymm _ _ r26) (G.rsymm _ _ r02))
                  · rcases G.cover 2 4 (by decide) (by decide) (by decide) with r24|b24
                    · rcases G.cover 5 6 (by decide) (by decide) (by decide) with r56|b56
                      · exact Or.inl (cyc5 2 3 6 5 4 (by decide) w2.1 r36 (G.rsymm _ _ r56) (G.rsymm _ _ w4.1) (G.rsymm _ _ r24))
                      · rcases G.cover 4 7 (by decide) (by decide) (by decide) with r47|b47
                        · exact Or.inl (cyc5 2 3 6 7 4 (by decide) w2.1 r36 w6.1 (G.rsymm _ _ r47) (G.rsymm _ _ r24))
                        · rcases G.cover 5 7 (by decide) (by decide) (by decide) with r57|b57
                          · exact Or.inl (cyc5 2 4 5 7 6 (by decide) r24 w4.1 r57 (G.rsymm _ _ w6.1) (G.rsymm _ _ r26))
                          · rcases G.cover 2 8 (by decide) (by decide) (by decide) with r28|b28
                            · rcases G.cover 7 8 (by decide) (by decide) (by decide) with r78|b78
                              · exact Or.inl (cyc5 2 3 6 7 8 (by decide) w2.1 r36 w6.1 r78 (G.rsymm _ _ r28))
                              · rcases G.cover 3 8 (by decide) (by decide) (by decide) with r38|b38
                                · rcases G.cover 0 8 (by decide) (by decide) (by decide) with r08|b08
                                  · exact Or.inl (cyc5 0 2 6 3 8 (by decide) r02 r26 (G.rsymm _ _ r36) r38 (G.rsymm _ _ r08))
                                  · rcases G.cover 0 3 (by decide) (by decide) (by decide) with r03|b03
                                    · rcases G.cover 6 8 (by decide) (by decide) (by decide) with r68|b68
                                      · exact Or.inl (cyc5 0 2 6 8 3 (by decide) r02 r26 r68 (G.rsymm _ _ r38) (G.rsymm _ _ r03))
                                      · exact Or.inr (cyc8 0 1 3 5 4 7 6 8 (by decide) w0.2 b13 b35 (G.bsymm _ _ w4.2) b47 (G.bsymm _ _ w6.2) b68 (G.bsymm _ _ b08))
                                    · exact Or.inr (cyc8 0 3 1 4 5 6 7 8 (by decide) b03 (G.bsymm _ _ b13) b14 w4.2 b56 w6.2 b78 (G.bsymm _ _ b08))
                                · rcases G.cover 0 8 (by decide) (by decide) (by decide) with r08|b08
                                  · rcases G.cover 0 6 (by decide) (by decide) (by decide) with r06|b06
                                    · exact Or.inl (cyc5 0 6 3 2 8 (by decide) r06 (G.rsymm _ _ r36) (G.rsymm _ _ w2.1) r28 (G.rsymm _ _ r08))
                                    · exact Or.inr (cyc8 0 1 4 5 3 8 7 6 (by decide) w0.2 b14 w4.2 (G.bsymm _ _ b35) b38 (G.bsymm _ _ b78) (G.bsymm _ _ w6.2) (G.bsymm _ _ b06))
                                  · exact Or.inr (cyc8 0 1 6 7 4 5 3 8 (by decide) w0.2 b16 w6.2 (G.bsymm _ _ b47) w4.2 (G.bsymm _ _ b35) b38 (G.bsymm _ _ b08))
                            · rcases G.cover 0 8 (by decide) (by decide) (by decide) with r08|b08
                              · rcases G.cover 6 8 (by decide) (by decide) (by decide) with r68|b68
                                · exact Or.inl (cyc5 0 2 3 6 8 (by decide) r02 w2.1 r36 r68 (G.rsymm _ _ r08))
                                · exact Or.inr (cyc8 1 3 2 8 6 7 5 4 (by decide) b13 (G.bsymm _ _ w2.2) b28 (G.bsymm _ _ b68) w6.2 (G.bsymm _ _ b57) (G.bsymm _ _ w4.2) (G.bsymm _ _ b14))
                              · exact Or.inr (cyc8 0 1 6 7 5 3 2 8 (by decide) w0.2 b16 w6.2 (G.bsymm _ _ b57) (G.bsymm _ _ b35) (G.bsymm _ _ w2.2) b28 (G.bsymm _ _ b08))
                    · rcases G.cover 5 6 (by decide) (by decide) (by decide) with r56|b56
                      · rcases G.cover 0 5 (by decide) (by decide) (by decide) with r05|b05
                        · exact Or.inl (cyc5 0 2 3 6 5 (by decide) r02 w2.1 r36 (G.rsymm _ _ r56) (G.rsymm _ _ r05))
                        · exact Or.inr (cyc8 0 5 4 2 3 1 6 7 (by decide) b05 (G.bsymm _ _ w4.2) (G.bsymm _ _ b24) w2.2 (G.bsymm _ _ b13) b16 w6.2 (G.bsymm _ _ b07))
                      · exact Or.inr (cyc8 0 1 3 2 4 5 6 7 (by decide) w0.2 b13 (G.bsymm _ _ w2.2) b24 w4.2 b56 w6.2 (G.bsymm _ _ b07))
                · exact Or.inr (cyc8 0 1 4 5 3 2 6 7 (by decide) w0.2 b14 w4.2 (G.bsymm _ _ b35) (G.bsymm _ _ w2.2) b26 w6.2 (G.bsymm _ _ b07))
      · rcases G.cover 1 5 (by decide) (by decide) (by decide) with r15|b15
        · rcases G.cover 2 4 (by decide) (by decide) (by decide) with r24|b24
          · exact Or.inl (cyc5 0 1 5 4 2 (by decide) w0.1 r15 (G.rsymm _ _ w4.1) (G.rsymm _ _ r24) (G.rsymm _ _ r02))
          · rcases G.cover 3 5 (by decide) (by decide) (by decide) with r35|b35
            · exact Or.inl (cyc5 0 1 5 3 2 (by decide) w0.1 r15 (G.rsymm _ _ r35) (G.rsymm _ _ w2.1) (G.rsymm _ _ r02))
            · rcases G.cover 0 7 (by decide) (by decide) (by decide) with r07|b07
              · rcases G.cover 5 6 (by decide) (by decide) (by decide) with r56|b56
                · exact Or.inl (cyc5 0 1 5 6 7 (by decide) w0.1 r15 r56 w6.1 (G.rsymm _ _ r07))
                · rcases G.cover 4 7 (by decide) (by decide) (by decide) with r47|b47
                  · exact Or.inl (cyc5 0 1 5 4 7 (by decide) w0.1 r15 (G.rsymm _ _ w4.1) r47 (G.rsymm _ _ r07))
                  · rcases G.cover 0 5 (by decide) (by decide) (by decide) with r05|b05
                    · rcases G.cover 1 3 (by decide) (by decide) (by decide) with r13|b13
                      · exact Or.inl (cyc5 0 2 3 1 5 (by decide) r02 w2.1 (G.rsymm _ _ r13) r15 (G.rsymm _ _ r05))
                      · rcases G.cover 1 6 (by decide) (by decide) (by decide) with r16|b16
                        · exact Or.inl (cyc5 0 5 1 6 7 (by decide) r05 (G.rsymm _ _ r15) r16 w6.1 (G.rsymm _ _ r07))
                        · rcases G.cover 3 4 (by decide) (by decide) (by decide) with r34|b34
                          · exact Or.inl (cyc5 0 2 3 4 5 (by decide) r02 w2.1 r34 w4.1 (G.rsymm _ _ r05))
                          · rcases G.cover 0 8 (by decide) (by decide) (by decide) with r08|b08
                            · rcases G.cover 4 8 (by decide) (by decide) (by decide) with r48|b48
                              · exact Or.inl (cyc5 0 1 5 4 8 (by decide) w0.1 r15 (G.rsymm _ _ w4.1) r48 (G.rsymm _ _ r08))
                              · rcases G.cover 2 8 (by decide) (by decide) (by decide) with r28|b28
                                · rcases G.cover 5 8 (by decide) (by decide) (by decide) with r58|b58
                                  · exact Or.inl (cyc5 0 1 5 8 2 (by decide) w0.1 r15 r58 (G.rsymm _ _ r28) (G.rsymm _ _ r02))
                                  · rcases G.cover 2 7 (by decide) (by decide) (by decide) with r27|b27
                                    · rcases G.cover 7 8 (by decide) (by decide) (by decide) with r78|b78
                                      · rcases G.cover 1 8 (by decide) (by decide) (by decide) with r18|b18
                                        · exact Or.inl (cyc5 0 1 8 2 7 (by decide) w0.1 r18 (G.rsymm _ _ r28) r27 (G.rsymm _ _ r07))
                                        · exact Or.inr (cyc8 1 3 2 4 7 6 5 8 (by decide) b13 (G.bsymm _ _ w2.2) b24 b47 (G.bsymm _ _ w6.2) (G.bsymm _ _ b56) b58 (G.bsymm _ _ b18))
                                      · exact Or.inr (cyc8 1 3 2 4 5 8 7 6 (by decide) b13 (G.bsymm _ _ w2.2) b24 w4.2 b58 (G.bsymm _ _ b78) (G.bsymm _ _ w6.2) (G.bsymm _ _ b16))
                                    · exact Or.inr (cyc8 1 3 2 7 6 5 8 4 (by decide) b13 (G.bsymm _ _ w2.2) b27 (G.bsymm _ _ w6.2) (G.bsymm _ _ b56) b58 (G.bsymm _ _ b48) (G.bsymm _ _ b14))
                                · rcases G.cover 7 8 (by decide) (by decide) (by decide) with r78|b78
                                  · rcases G.cover 5 8 (by decide) (by decide) (by decide) with r58|b58
                                    · exact Or.inl (cyc5 0 1 5 8 7 (by decide) w0.1 r15 r58 (G.rsymm _ _ r78) (G.rsymm _ _ r07))
                                    · exact Or.inr (cyc8 1 3 2 8 5 4 7 6 (by decide) b13 (G.bsymm _ _ w2.2) b28 (G.bsymm _ _ b58) (G.bsymm _ _ w4.2) b47 (G.bsymm _ _ w6.2) (G.bsymm _ _ b16))
                                  · exact Or.inr (cyc8 1 3 2 8 7 6 5 4 (by decide) b13 (G.bsymm _ _ w2.2) b28 (G.bsymm _ _ b78) (G.bsymm _ _ w6.2) (G.bsymm _ _ b56) (G.bsymm _ _ w4.2) (G.bsymm _ _ b14))
                            · rcases G.cover 2 8 (by decide) (by decide) (by decide) with r28|b28
                              · rcases G.cover 7 8 (by decide) (by decide) (by decide) with r78|b78
                                · rcases G.cover 5 8 (by decide) (by decide) (by decide) with r58|b58
                                  · exact Or.inl (cyc5 0 1 5 8 2 (by decide) w0.1 r15 r58 (G.rsymm _ _ r28) (G.rsymm _ _ r02))
                                  · exact Or.inr (cyc8 0 1 3 6 7 4 5 8 (by decide) w0.2 b13 b36 w6.2 (G.bsymm _ _ b47) w4.2 b58 (G.bsymm _ _ b08))
                                · exact Or.inr (cyc8 0 1 3 4 5 6 7 8 (by decide) w0.2 b13 b34 w4.2 b56 w6.2 b78 (G.bsymm _ _ b08))
                              · exact Or.inr (cyc8 0 1 4 5 6 3 2 8 (by decide) w0.2 b14 w4.2 b56 (G.bsymm _ _ b36) (G.bsymm _ _ w2.2) b28 (G.bsymm _ _ b08))
                    · rcases G.cover 2 7 (by decide) (by decide) (by decide) with r27|b27
                      · rcases G.cover 1 2 (by decide) (by decide) (by decide) with r12|b12
                        · rcases G.cover 5 7 (by decide) (by decide) (by decide) with r57|b57
                          · exact Or.inl (cyc5 0 1 5 7 2 (by decide) w0.1 r15 r57 (G.rsymm _ _ r27) (G.rsymm _ _ r02))
                          · exact Or.inr (cyc8 0 1 4 2 3 6 7 5 (by decide) w0.2 b14 (G.bsymm _ _ b24) w2.2 b36 w6.2 (G.bsymm _ _ b57) (G.bsymm _ _ b05))
                        · exact Or.inr (cyc8 0 1 2 3 6 7 4 5 (by decide) w0.2 b12 w2.2 b36 w6.2 (G.bsymm _ _ b47) w4.2 (G.bsymm _ _ b05))
                      · exact Or.inr (cyc8 0 1 4 2 7 6 3 5 (by decide) w0.2 b14 (G.bsymm _ _ b24) b27 (G.bsymm _ _ w6.2) (G.bsymm _ _ b36) b35 (G.bsymm _ _ b05))
              · rcases G.cover 2 5 (by decide) (by decide) (by decide) with r25|b25
                · rcases G.cover 2 6 (by decide) (by decide) (by decide) with r26|b26
                  · rcases G.cover 1 7 (by decide) (by decide) (by decide) with r17|b17
                    · exact Or.inl (cyc5 0 1 7 6 2 (by decide) w0.1 r17 (G.rsymm _ _ w6.1) (G.rsymm _ _ r26) (G.rsymm _ _ r02))
                    · rcases G.cover 5 6 (by decide) (by decide) (by decide) with r56|b56
                      · exact Or.inl (cyc5 0 1 5 6 2 (by decide) w0.1 r15 r56 (G.rsymm _ _ r26) (G.rsymm _ _ r02))
                      · exact Or.inr (cyc8 0 1 4 2 3 5 6 7 (by decide) w0.2 b14 (G.bsymm _ _ b24) w2.2 b35 b56 w6.2 (G.bsymm _ _ b07))
                  · exact Or.inr (cyc8 0 1 4 5 3 2 6 7 (by decide) w0.2 b14 w4.2 (G.bsymm _ _ b35) (G.bsymm _ _ w2.2) b26 w6.2 (G.bsymm _ _ b07))
                · exact Or.inr (cyc8 0 1 4 5 2 3 6 7 (by decide) w0.2 b14 w4.2 (G.bsymm _ _ b25) w2.2 b36 w6.2 (G.bsymm _ _ b07))
        · rcases G.cover 0 7 (by decide) (by decide) (by decide) with r07|b07
          · rcases G.cover 2 6 (by decide) (by decide) (by decide) with r26|b26
            · rcases G.cover 1 7 (by decide) (by decide) (by decide) with r17|b17
              · exact Or.inl (cyc5 0 1 7 6 2 (by decide) w0.1 r17 (G.rsymm _ _ w6.1) (G.rsymm _ _ r26) (G.rsymm _ _ r02))
              · rcases G.cover 0 3 (by decide) (by decide) (by decide) with r03|b03
                · exact Or.inl (cyc5 0 3 2 6 7 (by decide) r03 (G.rsymm _ _ w2.1) r26 w6.1 (G.rsymm _ _ r07))
                · rcases G.cover 1 2 (by decide) (by decide) (by decide) with r12|b12
                  · exact Or.inl (cyc5 0 1 2 6 7 (by decide) w0.1 r12 r26 w6.1 (G.rsymm _ _ r07))
                  · rcases G.cover 2 4 (by decide) (by decide) (by decide) with r24|b24
                    · rcases G.cover 5 7 (by decide) (by decide) (by decide) with r57|b57
                      · exact Or.inl (cyc5 2 4 5 7 6 (by decide) r24 w4.1 r57 (G.rsymm _ _ w6.1) (G.rsymm _ _ r26))
                      · rcases G.cover 0 4 (by decide) (by decide) (by decide) with r04|b04
                        · exact Or.inl (cyc5 0 4 2 6 7 (by decide) r04 (G.rsymm _ _ r24) r26 w6.1 (G.rsymm _ _ r07))
                        · exact Or.inr (cyc8 0 1 2 3 6 7 5 4 (by decide) w0.2 b12 w2.2 b36 w6.2 (G.bsymm _ _ b57) (G.bsymm _ _ w4.2) (G.bsymm _ _ b04))
                    · rcases G.cover 0 5 (by decide) (by decide) (by decide) with r05|b05
                      · rcases G.cover 4 6 (by decide) (by decide) (by decide) with r46|b46
                        · exact Or.inl (cyc5 0 5 4 6 7 (by decide) r05 (G.rsymm _ _ w4.1) r46 w6.1 (G.rsymm _ _ r07))
                        · rcases G.cover 5 7 (by decide) (by decide) (by decide) with r57|b57
                          · exact Or.inl (cyc5 0 2 6 7 5 (by decide) r02 r26 w6.1 (G.rsymm _ _ r57) (G.rsymm _ _ r05))
                          · exact Or.inr (cyc8 0 1 2 4 5 7 6 3 (by decide) w0.2 b12 b24 w4.2 b57 (G.bsymm _ _ w6.2) (G.bsymm _ _ b36) (G.bsymm _ _ b03))
                      · exact Or.inr (cyc8 0 1 7 6 3 2 4 5 (by decide) w0.2 b17 (G.bsymm _ _ w6.2) (G.bsymm _ _ b36) (G.bsymm _ _ w2.2) b24 w4.2 (G.bsymm _ _ b05))
            · rcases G.cover 3 7 (by decide) (by decide) (by decide) with r37|b37
              · rcases G.cover 1 2 (by decide) (by decide) (by decide) with r12|b12
                · exact Or.inl (cyc5 0 1 2 3 7 (by decide) w0.1 r12 w2.1 r37 (G.rsymm _ _ r07))
                · rcases G.cover 0 6 (by decide) (by decide) (by decide) with r06|b06
                  · exact Or.inl (cyc5 0 2 3 7 6 (by decide) r02 w2.1 r37 (G.rsymm _ _ w6.1) (G.rsymm _ _ r06))
                  · rcases G.cover 1 7 (by decide) (by decide) (by decide) with r17|b17
                    · exact Or.inl (cyc5 0 1 7 3 2 (by decide) w0.1 r17 (G.rsymm _ _ r37) (G.rsymm _ _ w2.1) (G.rsymm _ _ r02))
                    · rcases G.cover 4 7 (by decide) (by decide) (by decide) with r47|b47
                      · rcases G.cover 2 5 (by decide) (by decide) (by decide) with r25|b25
                        · exact Or.inl (cyc5 2 3 7 4 5 (by decide) w2.1 r37 (G.rsymm _ _ r47) w4.1 (G.rsymm _ _ r25))
                        · rcases G.cover 0 4 (by decide) (by decide) (by decide) with r04|b04
                          · exact Or.inl (cyc5 0 2 3 7 4 (by decide) r02 w2.1 r37 (G.rsymm _ _ r47) (G.rsymm _ _ r04))
                          · exact Or.inr (cyc8 0 1 7 6 3 2 5 4 (by decide) w0.2 b17 (G.bsymm _ _ w6.2) (G.bsymm _ _ b36) (G.bsymm _ _ w2.2) b25 (G.bsymm _ _ w4.2) (G.bsymm _ _ b04))
                      · rcases G.cover 0 5 (by decide) (by decide) (by decide) with r05|b05
                        · rcases G.cover 0 3 (by decide) (by decide) (by decide) with r03|b03
                          · rcases G.cover 3 5 (by decide) (by decide) (by decide) with r35|b35
                            · rcases G.cover 2 5 (by decide) (by decide) (by decide) with r25|b25
                              · exact Or.inl (cyc5 0 5 2 3 7 (by decide) r05 (G.rsymm _ _ r25) w2.1 r37 (G.rsymm _ _ r07))
                              · exact Or.inr (cyc8 0 1 7 4 5 2 3 6 (by decide) w0.2 b17 (G.bsymm _ _ b47) w4.2 (G.bsymm _ _ b25) w2.2 b36 (G.bsymm _ _ b06))
                            · exact Or.inr (cyc8 0 1 2 3 5 4 7 6 (by decide) w0.2 b12 w2.2 b35 (G.bsymm _ _ w4.2) b47 (G.bsymm _ _ w6.2) (G.bsymm _ _ b06))
                          · exact Or.inr (cyc8 0 1 5 4 7 6 2 3 (by decide) w0.2 b15 (G.bsymm _ _ w4.2) b47 (G.bsymm _ _ w6.2) (G.bsymm _ _ b26) w2.2 (G.bsymm _ _ b03))
                        · exact Or.inr (cyc8 0 1 2 3 6 7 4 5 (by decide) w0.2 b12 w2.2 b36 w6.2 (G.bsymm _ _ b47) w4.2 (G.bsymm _ _ b05))
              · rcases G.cover 0 3 (by decide) (by decide) (by decide) with r03|b03
                · rcases G.cover 2 4 (by decide) (by decide) (by decide) with r24|b24
                  · rcases G.cover 4 7 (by decide) (by decide) (by decide) with r47|b47
                    · exact Or.inl (cyc5 0 3 2 4 7 (by decide) r03 (G.rsymm _ _ w2.1) r24 r47 (G.rsymm _ _ r07))
                    · rcases G.cover 0 5 (by decide) (by decide) (by decide) with r05|b05
                      · exact Or.inl (cyc5 0 3 2 4 5 (by decide) r03 (G.rsymm _ _ w2.1) r24 w4.1 (G.rsymm _ _ r05))
                      · rcases G.cover 0 6 (by decide) (by decide) (by decide) with r06|b06
                        · rcases G.cover 4 6 (by decide) (by decide) (by decide) with r46|b46
                          · exact Or.inl (cyc5 0 2 4 6 7 (by decide) r02 r24 r46 w6.1 (G.rsymm _ _ r07))
                          · rcases G.cover 1 2 (by decide) (by decide) (by decide) with r12|b12
                            · rcases G.cover 2 5 (by decide) (by decide) (by decide) with r25|b25
                              · rcases G.cover 5 6 (by decide) (by decide) (by decide) with r56|b56
                                · exact Or.inl (cyc5 0 1 2 5 6 (by decide) w0.1 r12 r25 r56 (G.rsymm _ _ r06))
                                · exact Or.inr (cyc8 0 1 4 7 3 2 6 5 (by decide) w0.2 b14 b47 (G.bsymm _ _ b37) (G.bsymm _ _ w2.2) b26 (G.bsymm _ _ b56) (G.bsymm _ _ b05))
                              · exact Or.inr (cyc8 0 1 4 6 7 3 2 5 (by decide) w0.2 b14 b46 w6.2 (G.bsymm _ _ b37) (G.bsymm _ _ w2.2) b25 (G.bsymm _ _ b05))
                            · exact Or.inr (cyc8 0 1 2 3 6 7 4 5 (by decide) w0.2 b12 w2.2 b36 w6.2 (G.bsymm _ _ b47) w4.2 (G.bsymm _ _ b05))
                        · exact Or.inr (cyc8 0 1 5 4 7 3 2 6 (by decide) w0.2 b15 (G.bsymm _ _ w4.2) b47 (G.bsymm _ _ b37) (G.bsymm _ _ w2.2) b26 (G.bsymm _ _ b06))
                  · rcases G.cover 0 6 (by decide) (by decide) (by decide) with r06|b06
                    · rcases G.cover 2 7 (by decide) (by decide) (by decide) with r27|b27
                      · exact Or.inl (cyc5 0 3 2 7 6 (by decide) r03 (G.rsymm _ _ w2.1) r27 (G.rsymm _ _ w6.1) (G.rsymm _ _ r06))
                      · rcases G.cover 0 8 (by decide) (by decide) (by decide) with r08|b08
                        · rcases G.cover 0 5 (by decide) (by decide) (by decide) with r05|b05
                          · rcases G.cover 3 4 (by decide) (by decide) (by decide) with r34|b34
                            · exact Or.inl (cyc5 0 2 3 4 5 (by decide) r02 w2.1 r34 w4.1 (G.rsymm _ _ r05))
                            · rcases G.cover 4 6 (by decide) (by decide) (by decide) with r46|b46
                              · exact Or.inl (cyc5 0 5 4 6 7 (by decide) r05 (G.rsymm _ _ w4.1) r46 w6.1 (G.rsymm _ _ r07))
                              · rcases G.cover 4 7 (by decide) (by decide) (by decide) with r47|b47
                                · exact Or.inl (cyc5 0 5 4 7 6 (by decide) r05 (G.rsymm _ _ w4.1) r47 (G.rsymm _ _ w6.1) (G.rsymm _ _ r06))
                                · rcases G.cover 1 8 (by decide) (by decide) (by decide) with r18|b18
                                  · rcases G.cover 2 8 (by decide) (by decide) (by decide) with r28|b28
                                    · exact Or.inl (cyc5 0 1 8 2 3 (by decide) w0.1 r18 (G.rsymm _ _ r28) w2.1 (G.rsymm _ _ r03))
                                    · rcases G.cover 5 8 (by decide) (by decide) (by decide) with r58|b58
                                      · rcases G.cover 3 8 (by decide) (by decide) (by decide) with r38|b38
                                        · exact Or.inl (cyc5 0 1 8 3 2 (by decide) w0.1 r18 (G.rsymm _ _ r38) (G.rsymm _ _ w2.1) (G.rsymm _ _ r02))
                                        · rcases G.cover 5 6 (by decide) (by decide) (by decide) with r56|b56
                                          · exact Or.inl (cyc5 0 1 8 5 6 (by decide) w0.1 r18 (G.rsymm _ _ r58) r56 (G.rsymm _ _ r06))
                                          · exact Or.inr (cyc8 1 4 2 8 3 7 6 5 (by decide) b14 (G.bsymm _ _ b24) b28 (G.bsymm _ _ b38) b37 (G.bsymm _ _ w6.2) (G.bsymm _ _ b56) (G.bsymm _ _ b15))
                                      · exact Or.inr (cyc8 1 4 6 7 3 2 8 5 (by decide) b14 b46 w6.2 (G.bsymm _ _ b37) (G.bsymm _ _ w2.2) b28 (G.bsymm _ _ b58) (G.bsymm _ _ b15))
                                  · rcases G.cover 2 8 (by decide) (by decide) (by decide) with r28|b28
                                    · rcases G.cover 6 8 (by decide) (by decide) (by decide) with r68|b68
                                      · exact Or.inl (cyc5 0 2 8 6 7 (by decide) r02 r28 (G.rsymm _ _ r68) w6.1 (G.rsymm _ _ r07))
                                      · exact Or.inr (cyc8 1 5 4 2 3 7 6 8 (by decide) b15 (G.bsymm _ _ w4.2) (G.bsymm _ _ b24) w2.2 b37 (G.bsymm _ _ w6.2) b68 (G.bsymm _ _ b18))
                                    · exact Or.inr (cyc8 1 5 4 6 7 3 2 8 (by decide) b15 (G.bsymm _ _ w4.2) b46 w6.2 (G.bsymm _ _ b37) (G.bsymm _ _ w2.2) b28 (G.bsymm _ _ b18))
                          · rcases G.cover 5 6 (by decide) (by decide) (by decide) with r56|b56
                            · rcases G.cover 3 5 (by decide) (by decide) (by decide) with r35|b35
                              · exact Or.inl (cyc5 0 2 3 5 6 (by decide) r02 w2.1 r35 r56 (G.rsymm _ _ r06))
                              · exact Or.inr (cyc8 0 1 4 2 6 7 3 5 (by decide) w0.2 b14 (G.bsymm _ _ b24) b26 w6.2 (G.bsymm _ _ b37) b35 (G.bsymm _ _ b05))
                            · exact Or.inr (cyc8 0 1 4 2 3 7 6 5 (by decide) w0.2 b14 (G.bsymm _ _ b24) w2.2 b37 (G.bsymm _ _ w6.2) (G.bsymm _ _ b56) (G.bsymm _ _ b05))
                        · rcases G.cover 6 8 (by decide) (by decide) (by decide) with r68|b68
                          · rcases G.cover 3 8 (by decide) (by decide) (by decide) with r38|b38
                            · exact Or.inl (cyc5 0 2 3 8 6 (by decide) r02 w2.1 r38 (G.rsymm _ _ r68) (G.rsymm _ _ r06))
                            · exact Or.inr (cyc8 0 1 4 2 6 7 3 8 (by decide) w0.2 b14 (G.bsymm _ _ b24) b26 w6.2 (G.bsymm _ _ b37) b38 (G.bsymm _ _ b08))
                          · exact Or.inr (cyc8 0 1 4 2 3 7 6 8 (by decide) w0.2 b14 (G.bsymm _ _ b24) w2.2 b37 (G.bsymm _ _ w6.2) b68 (G.bsymm _ _ b08))
                    · exact Or.inr (cyc8 0 1 5 4 2 3 7 6 (by decide) w0.2 b15 (G.bsymm _ _ w4.2) (G.bsymm _ _ b24) w2.2 b37 (G.bsymm _ _ w6.2) (G.bsymm _ _ b06))
                · rcases G.cover 4 7 (by decide) (by decide) (by decide) with r47|b47
                  · rcases G.cover 2 5 (by decide) (by decide) (by decide) with r25|b25
                    · exact Or.inl (cyc5 0 2 5 4 7 (by decide) r02 r25 (G.rsymm _ _ w4.1) r47 (G.rsymm _ _ r07))
                    · exact Or.inr (cyc8 0 1 4 5 2 6 7 3 (by decide) w0.2 b14 w4.2 (G.bsymm _ _ b25) b26 w6.2 (G.bsymm _ _ b37) (G.bsymm _ _ b03))
                  · exact Or.inr (cyc8 0 1 5 4 7 6 2 3 (by decide) w0.2 b15 (G.bsymm _ _ w4.2) b47 (G.bsymm _ _ w6.2) (G.bsymm _ _ b26) w2.2 (G.bsymm _ _ b03))
          · rcases G.cover 2 4 (by decide) (by decide) (by decide) with r24|b24
            · rcases G.cover 2 5 (by decide) (by decide) (by decide) with r25|b25
              · rcases G.cover 3 7 (by decide) (by decide) (by decide) with r37|b37
                · rcases G.cover 4 7 (by decide) (by decide) (by decide) with r47|b47
                  · exact Or.inl (cyc5 2 3 7 4 5 (by decide) w2.1 r37 (G.rsymm _ _ r47) w4.1 (G.rsymm _ _ r25))
                  · rcases G.cover 5 7 (by decide) (by decide) (by decide) with r57|b57
                    · exact Or.inl (cyc5 2 3 7 5 4 (by decide) w2.1 r37 (G.rsymm _ _ r57) (G.rsymm _ _ w4.1) (G.rsymm _ _ r24))
                    · rcases G.cover 0 6 (by decide) (by decide) (by decide) with r06|b06
                      · exact Or.inl (cyc5 0 2 3 7 6 (by decide) r02 w2.1 r37 (G.rsymm _ _ w6.1) (G.rsymm _ _ r06))
                      · rcases G.cover 1 2 (by decide) (by decide) (by decide) with r12|b12
                        · rcases G.cover 2 7 (by decide) (by decide) (by decide) with r27|b27
                          · rcases G.cover 4 6 (by decide) (by decide) (by decide) with r46|b46
                            · exact Or.inl (cyc5 2 3 7 6 4 (by decide) w2.1 r37 (G.rsymm _ _ w6.1) (G.rsymm _ _ r46) (G.rsymm _ _ r24))
                            · rcases G.cover 5 6 (by decide) (by decide) (by decide) with r56|b56
                              · exact Or.inl (cyc5 2 3 7 6 5 (by decide) w2.1 r37 (G.rsymm _ _ w6.1) (G.rsymm _ _ r56) (G.rsymm _ _ r25))
                              · rcases G.cover 1 6 (by decide) (by decide) (by decide) with r16|b16
                                · exact Or.inl (cyc5 0 1 6 7 2 (by decide) w0.1 r16 w6.1 (G.rsymm _ _ r27) (G.rsymm _ _ r02))
                                · rcases G.cover 0 3 (by decide) (by decide) (by decide) with r03|b03
                                  · exact Or.inl (cyc5 0 1 2 7 3 (by decide) w0.1 r12 r27 (G.rsymm _ _ r37) (G.rsymm _ _ r03))
                                  · rcases G.cover 2 6 (by decide) (by decide) (by decide) with r26|b26
                                    · rcases G.cover 2 8 (by decide) (by decide) (by decide) with r28|b28
                                      · rcases G.cover 3 8 (by decide) (by decide) (by decide) with r38|b38
                                        · exact Or.inl (cyc5 2 6 7 3 8 (by decide) r26 w6.1 (G.rsymm _ _ r37) r38 (G.rsymm _ _ r28))
                                        · rcases G.cover 4 8 (by decide) (by decide) (by decide) with r48|b48
                                          · rcases G.cover 5 8 (by decide) (by decide) (by decide) with r58|b58
                                            · rcases G.cover 7 8 (by decide) (by decide) (by decide) with r78|b78
                                              · exact Or.inl (cyc5 2 3 7 8 4 (by decide) w2.1 r37 r78 (G.rsymm _ _ r48) (G.rsymm _ _ r24))
                                              · exact Or.inr (cyc8 0 1 4 5 6 7 8 3 (by decide) w0.2 b14 w4.2 b56 w6.2 b78 (G.bsymm _ _ b38) (G.bsymm _ _ b03))
                                            · exact Or.inr (cyc8 0 1 4 5 8 3 6 7 (by decide) w0.2 b14 w4.2 b58 (G.bsymm _ _ b38) b36 w6.2 (G.bsymm _ _ b07))
                                          · exact Or.inr (cyc8 0 1 5 4 8 3 6 7 (by decide) w0.2 b15 (G.bsymm _ _ w4.2) b48 (G.bsymm _ _ b38) b36 w6.2 (G.bsymm _ _ b07))
                                      · rcases G.cover 7 8 (by decide) (by decide) (by decide) with r78|b78
                                        · rcases G.cover 4 8 (by decide) (by decide) (by decide) with r48|b48
                                          · exact Or.inl (cyc5 2 3 7 8 4 (by decide) w2.1 r37 r78 (G.rsymm _ _ r48) (G.rsymm _ _ r24))
                                          · exact Or.inr (cyc8 0 1 4 8 2 3 6 7 (by decide) w0.2 b14 b48 (G.bsymm _ _ b28) w2.2 b36 w6.2 (G.bsymm _ _ b07))
                                        · exact Or.inr (cyc8 0 1 4 5 7 8 2 3 (by decide) w0.2 b14 w4.2 b57 b78 (G.bsymm _ _ b28) w2.2 (G.bsymm _ _ b03))
                                    · exact Or.inr (cyc8 0 1 4 5 7 6 2 3 (by decide) w0.2 b14 w4.2 b57 (G.bsymm _ _ w6.2) (G.bsymm _ _ b26) w2.2 (G.bsymm _ _ b03))
                          · exact Or.inr (cyc8 0 1 4 5 7 2 3 6 (by decide) w0.2 b14 w4.2 b57 (G.bsymm _ _ b27) w2.2 b36 (G.bsymm _ _ b06))
                        · exact Or.inr (cyc8 0 6 3 2 1 4 5 7 (by decide) b06 (G.bsymm _ _ b36) (G.bsymm _ _ w2.2) (G.bsymm _ _ b12) b14 w4.2 b57 (G.bsymm _ _ b07))
                · rcases G.cover 4 8 (by decide) (by decide) (by decide) with r48|b48
                  · rcases G.cover 3 8 (by decide) (by decide) (by decide) with r38|b38
                    · exact Or.inl (cyc5 2 3 8 4 5 (by decide) w2.1 r38 (G.rsymm _ _ r48) w4.1 (G.rsymm _ _ r25))
                    · rcases G.cover 5 8 (by decide) (by decide) (by decide) with r58|b58
                      · rcases G.cover 0 8 (by decide) (by decide) (by decide) with r08|b08
                        · exact Or.inl (cyc5 0 2 4 5 8 (by decide) r02 r24 w4.1 r58 (G.rsymm _ _ r08))
                        · rcases G.cover 1 8 (by decide) (by decide) (by decide) with r18|b18
                          · exact Or.inl (cyc5 0 1 8 4 2 (by decide) w0.1 r18 (G.rsymm _ _ r48) (G.rsymm _ _ r24) (G.rsymm _ _ r02))
                          · rcases G.cover 4 6 (by decide) (by decide) (by decide) with r46|b46
                            · rcases G.cover 5 6 (by decide) (by decide) (by decide) with r56|b56
                              · rcases G.cover 0 4 (by decide) (by decide) (by decide) with r04|b04
                                · exact Or.inl (cyc5 0 2 5 6 4 (by decide) r02 r25 r56 (G.rsymm _ _ r46) (G.rsymm _ _ r04))
                                · exact Or.inr (cyc8 0 4 5 1 8 3 6 7 (by decide) b04 w4.2 (G.bsymm _ _ b15) b18 (G.bsymm _ _ b38) b36 w6.2 (G.bsymm _ _ b07))
                              · exact Or.inr (cyc8 0 1 4 5 6 7 3 8 (by decide) w0.2 b14 w4.2 b56 w6.2 (G.bsymm _ _ b37) b38 (G.bsymm _ _ b08))
                            · exact Or.inr (cyc8 0 1 5 4 6 7 3 8 (by decide) w0.2 b15 (G.bsymm _ _ w4.2) b46 w6.2 (G.bsymm _ _ b37) b38 (G.bsymm _ _ b08))
                      · exact Or.inr (cyc8 0 1 4 5 8 3 6 7 (by decide) w0.2 b14 w4.2 b58 (G.bsymm _ _ b38) b36 w6.2 (G.bsymm _ _ b07))
                  · rcases G.cover 2 8 (by decide) (by decide) (by decide) with r28|b28
                    · rcases G.cover 6 8 (by decide) (by decide) (by decide) with r68|b68
                      · rcases G.cover 5 6 (by decide) (by decide) (by decide) with r56|b56
                        · exact Or.inl (cyc5 2 4 5 6 8 (by decide) r24 w4.1 r56 r68 (G.rsymm _ _ r28))
                        · rcases G.cover 3 8 (by decide) (by decide) (by decide) with r38|b38
                          · rcases G.cover 4 6 (by decide) (by decide) (by decide) with r46|b46
                            · exact Or.inl (cyc5 2 3 8 6 4 (by decide) w2.1 r38 (G.rsymm _ _ r68) (G.rsymm _ _ r46) (G.rsymm _ _ r24))
                            · rcases G.cover 5 8 (by decide) (by decide) (by decide) with r58|b58
                              · exact Or.inl (cyc5 2 3 8 5 4 (by decide) w2.1 r38 (G.rsymm _ _ r58) (G.rsymm _ _ w4.1) (G.rsymm _ _ r24))
                              · exact Or.inr (cyc8 0 1 4 8 5 6 3 7 (by decide) w0.2 b14 b48 (G.bsymm _ _ b58) b56 (G.bsymm _ _ b36) b37 (G.bsymm _ _ b07))
                          · exact Or.inr (cyc8 0 1 5 4 8 3 6 7 (by decide) w0.2 b15 (G.bsymm _ _ w4.2) b48 (G.bsymm _ _ b38) b36 w6.2 (G.bsymm _ _ b07))
                      · exact Or.inr (cyc8 0 1 5 4 8 6 3 7 (by decide) w0.2 b15 (G.bsymm _ _ w4.2) b48 (G.bsymm _ _ b68) (G.bsymm _ _ b36) b37 (G.bsymm _ _ b07))
                    · exact Or.inr (cyc8 0 1 4 8 2 3 6 7 (by decide) w0.2 b14 b48 (G.bsymm _ _ b28) w2.2 b36 w6.2 (G.bsymm _ _ b07))
              · exact Or.inr (cyc8 0 1 4 5 2 3 6 7 (by decide) w0.2 b14 w4.2 (G.bsymm _ _ b25) w2.2 b36 w6.2 (G.bsymm _ _ b07))
            · exact Or.inr (cyc8 0 1 5 4 2 3 6 7 (by decide) w0.2 b15 (G.bsymm _ _ w4.2) (G.bsymm _ _ b24) w2.2 b36 w6.2 (G.bsymm _ _ b07))
  · rcases G.cover 4 6 (by decide) (by decide) (by decide) with r46|b46
    · rcases G.cover 1 5 (by decide) (by decide) (by decide) with r15|b15
      · rcases G.cover 1 7 (by decide) (by decide) (by decide) with r17|b17
        · exact Or.inl (cyc5 1 5 4 6 7 (by decide) r15 (G.rsymm _ _ w4.1) r46 w6.1 (G.rsymm _ _ r17))
        · rcases G.cover 0 6 (by decide) (by decide) (by decide) with r06|b06
          · exact Or.inl (cyc5 0 1 5 4 6 (by decide) w0.1 r15 (G.rsymm _ _ w4.1) r46 (G.rsymm _ _ r06))
          · rcases G.cover 0 7 (by decide) (by decide) (by decide) with r07|b07
            · rcases G.cover 5 6 (by decide) (by decide) (by decide) with r56|b56
              · exact Or.inl (cyc5 0 1 5 6 7 (by decide) w0.1 r15 r56 w6.1 (G.rsymm _ _ r07))
              · rcases G.cover 1 4 (by decide) (by decide) (by decide) with r14|b14
                · exact Or.inl (cyc5 0 1 4 6 7 (by decide) w0.1 r14 r46 w6.1 (G.rsymm _ _ r07))
                · rcases G.cover 3 7 (by decide) (by decide) (by decide) with r37|b37
                  · rcases G.cover 3 5 (by decide) (by decide) (by decide) with r35|b35
                    · exact Or.inl (cyc5 3 5 4 6 7 (by decide) r35 (G.rsymm _ _ w4.1) r46 w6.1 (G.rsymm _ _ r37))
                    · exact Or.inr (cyc8 0 2 3 5 4 1 7 6 (by decide) b02 w2.2 b35 (G.bsymm _ _ w4.2) (G.bsymm _ _ b14) b17 (G.bsymm _ _ w6.2) (G.bsymm _ _ b06))
                  · exact Or.inr (cyc8 0 1 4 5 6 7 3 2 (by decide) w0.2 b14 w4.2 b56 w6.2 (G.bsymm _ _ b37) (G.bsymm _ _ w2.2) (G.bsymm _ _ b02))
            · rcases G.cover 3 4 (by decide) (by decide) (by decide) with r34|b34
              · rcases G.cover 1 2 (by decide) (by decide) (by decide) with r12|b12
                · exact Or.inl (cyc5 1 2 3 4 5 (by decide) r12 w2.1 r34 w4.1 (G.rsymm _ _ r15))
                · rcases G.cover 0 3 (by decide) (by decide) (by decide) with r03|b03
                  · exact Or.inl (cyc5 0 1 5 4 3 (by decide) w0.1 r15 (G.rsymm _ _ w4.1) (G.rsymm _ _ r34) (G.rsymm _ _ r03))
                  · rcases G.cover 2 7 (by decide) (by decide) (by decide) with r27|b27
                    · exact Or.inl (cyc5 2 3 4 6 7 (by decide) w2.1 r34 r46 w6.1 (G.rsymm _ _ r27))
                    · rcases G.cover 1 4 (by decide) (by decide) (by decide) with r14|b14
                      · rcases G.cover 2 5 (by decide) (by decide) (by decide) with r25|b25
                        · exact Or.inl (cyc5 1 4 3 2 5 (by decide) r14 (G.rsymm _ _ r34) (G.rsymm _ _ w2.1) r25 (G.rsymm _ _ r15))
                        · rcases G.cover 5 7 (by decide) (by decide) (by decide) with r57|b57
                          · exact Or.inl (cyc5 1 4 6 7 5 (by decide) r14 r46 w6.1 (G.rsymm _ _ r57) (G.rsymm _ _ r15))
                          · rcases G.cover 4 8 (by decide) (by decide) (by decide) with r48|b48
                            · rcases G.cover 0 8 (by decide) (by decide) (by decide) with r08|b08
                              · exact Or.inl (cyc5 0 1 5 4 8 (by decide) w0.1 r15 (G.rsymm _ _ w4.1) r48 (G.rsymm _ _ r08))
                              · rcases G.cover 3 8 (by decide) (by decide) (by decide) with r38|b38
                                · rcases G.cover 5 8 (by decide) (by decide) (by decide) with r58|b58
                                  · exact Or.inl (cyc5 1 4 3 8 5 (by decide) r14 (G.rsymm _ _ r34) r38 (G.rsymm _ _ r58) (G.rsymm _ _ r15))
                                  · rcases G.cover 3 6 (by decide) (by decide) (by decide) with r36|b36
                                    · rcases G.cover 1 8 (by decide) (by decide) (by decide) with r18|b18
                                      · exact Or.inl (cyc5 1 5 4 3 8 (by decide) r15 (G.rsymm _ _ w4.1) (G.rsymm _ _ r34) r38 (G.rsymm _ _ r18))
                                      · exact Or.inr (cyc8 0 3 2 1 8 5 7 6 (by decide) b03 (G.bsymm _ _ w2.2) (G.bsymm _ _ b12) b18 (G.bsymm _ _ b58) b57 (G.bsymm _ _ w6.2) (G.bsymm _ _ b06))
                                    · exact Or.inr (cyc8 0 1 2 3 6 7 5 8 (by decide) w0.2 b12 w2.2 b36 w6.2 (G.bsymm _ _ b57) b58 (G.bsymm _ _ b08))
                                · rcases G.cover 5 8 (by decide) (by decide) (by decide) with r58|b58
                                  · rcases G.cover 6 8 (by decide) (by decide) (by decide) with r68|b68
                                    · exact Or.inl (cyc5 1 4 6 8 5 (by decide) r14 r46 r68 (G.rsymm _ _ r58) (G.rsymm _ _ r15))
                                    · exact Or.inr (cyc8 0 1 2 5 7 6 8 3 (by decide) w0.2 b12 b25 b57 (G.bsymm _ _ w6.2) b68 (G.bsymm _ _ b38) (G.bsymm _ _ b03))
                                  · exact Or.inr (cyc8 0 1 2 3 8 5 7 6 (by decide) w0.2 b12 w2.2 b38 (G.bsymm _ _ b58) b57 (G.bsymm _ _ w6.2) (G.bsymm _ _ b06))
                            · rcases G.cover 3 8 (by decide) (by decide) (by decide) with r38|b38
                              · rcases G.cover 6 8 (by decide) (by decide) (by decide) with r68|b68
                                · rcases G.cover 1 8 (by decide) (by decide) (by decide) with r18|b18
                                  · exact Or.inl (cyc5 1 5 4 3 8 (by decide) r15 (G.rsymm _ _ w4.1) (G.rsymm _ _ r34) r38 (G.rsymm _ _ r18))
                                  · exact Or.inr (cyc8 0 1 8 4 5 2 7 6 (by decide) w0.2 b18 (G.bsymm _ _ b48) w4.2 (G.bsymm _ _ b25) b27 (G.bsymm _ _ w6.2) (G.bsymm _ _ b06))
                                · exact Or.inr (cyc8 0 1 2 5 4 8 6 7 (by decide) w0.2 b12 b25 (G.bsymm _ _ w4.2) b48 (G.bsymm _ _ b68) w6.2 (G.bsymm _ _ b07))
                              · exact Or.inr (cyc8 0 1 2 3 8 4 5 7 (by decide) w0.2 b12 w2.2 b38 (G.bsymm _ _ b48) w4.2 b57 (G.bsymm _ _ b07))
                      · rcases G.cover 3 5 (by decide) (by decide) (by decide) with r35|b35
                        · rcases G.cover 5 6 (by decide) (by decide) (by decide) with r56|b56
                          · rcases G.cover 2 6 (by decide) (by decide) (by decide) with r26|b26
                            · exact Or.inl (cyc5 2 3 4 5 6 (by decide) w2.1 r34 w4.1 r56 (G.rsymm _ _ r26))
                            · rcases G.cover 5 7 (by decide) (by decide) (by decide) with r57|b57
                              · exact Or.inl (cyc5 3 4 6 7 5 (by decide) r34 r46 w6.1 (G.rsymm _ _ r57) (G.rsymm _ _ r35))
                              · exact Or.inr (cyc8 0 1 4 5 7 6 2 3 (by decide) w0.2 b14 w4.2 b57 (G.bsymm _ _ w6.2) (G.bsymm _ _ b26) w2.2 (G.bsymm _ _ b03))
                          · exact Or.inr (cyc8 0 1 4 5 6 7 2 3 (by decide) w0.2 b14 w4.2 b56 w6.2 (G.bsymm _ _ b27) w2.2 (G.bsymm _ _ b03))
                        · exact Or.inr (cyc8 0 1 4 5 3 2 7 6 (by decide) w0.2 b14 w4.2 (G.bsymm _ _ b35) (G.bsymm _ _ w2.2) b27 (G.bsymm _ _ w6.2) (G.bsymm _ _ b06))
              · rcases G.cover 5 6 (by decide) (by decide) (by decide) with r56|b56
                · rcases G.cover 0 4 (by decide) (by decide) (by decide) with r04|b04
                  · exact Or.inl (cyc5 0 1 5 6 4 (by decide) w0.1 r15 r56 (G.rsymm _ _ r46) (G.rsymm _ _ r04))
                  · rcases G.cover 2 5 (by decide) (by decide) (by decide) with r25|b25
                    · rcases G.cover 3 6 (by decide) (by decide) (by decide) with r36|b36
                      · exact Or.inl (cyc5 2 3 6 4 5 (by decide) w2.1 r36 (G.rsymm _ _ r46) w4.1 (G.rsymm _ _ r25))
                      · rcases G.cover 2 7 (by decide) (by decide) (by decide) with r27|b27
                        · exact Or.inl (cyc5 2 5 4 6 7 (by decide) r25 (G.rsymm _ _ w4.1) r46 w6.1 (G.rsymm _ _ r27))
                        · rcases G.cover 3 7 (by decide) (by decide) (by decide) with r37|b37
                          · exact Or.inl (cyc5 2 3 7 6 5 (by decide) w2.1 r37 (G.rsymm _ _ w6.1) (G.rsymm _ _ r56) (G.rsymm _ _ r25))
                          · rcases G.cover 5 8 (by decide) (by decide) (by decide) with r58|b58
                            · rcases G.cover 7 8 (by decide) (by decide) (by decide) with r78|b78
                              · exact Or.inl (cyc5 4 5 8 7 6 (by decide) w4.1 r58 (G.rsymm _ _ r78) (G.rsymm _ _ w6.1) (G.rsymm _ _ r46))
                              · rcases G.cover 4 8 (by decide) (by decide) (by decide) with r48|b48
                                · rcases G.cover 1 8 (by decide) (by decide) (by decide) with r18|b18
                                  · exact Or.inl (cyc5 1 5 6 4 8 (by decide) r15 r56 (G.rsymm _ _ r46) r48 (G.rsymm _ _ r18))
                                  · rcases G.cover 1 4 (by decide) (by decide) (by decide) with r14|b14
                                    · rcases G.cover 6 8 (by decide) (by decide) (by decide) with r68|b68
                                      · exact Or.inl (cyc5 1 4 6 8 5 (by decide) r14 r46 r68 (G.rsymm _ _ r58) (G.rsymm _ _ r15))
                                      · exact Or.inr (cyc8 0 1 8 6 7 2 3 4 (by decide) w0.2 b18 (G.bsymm _ _ b68) w6.2 (G.bsymm _ _ b27) w2.2 b34 (G.bsymm _ _ b04))
                                    · exact Or.inr (cyc8 0 2 3 4 1 8 7 6 (by decide) b02 w2.2 b34 (G.bsymm _ _ b14) b18 (G.bsymm _ _ b78) (G.bsymm _ _ w6.2) (G.bsymm _ _ b06))
                                · rcases G.cover 1 8 (by decide) (by decide) (by decide) with r18|b18
                                  · rcases G.cover 1 6 (by decide) (by decide) (by decide) with r16|b16
                                    · exact Or.inl (cyc5 1 6 4 5 8 (by decide) r16 (G.rsymm _ _ r46) w4.1 r58 (G.rsymm _ _ r18))
                                    · exact Or.inr (cyc8 0 1 6 7 8 4 3 2 (by decide) w0.2 b16 w6.2 b78 (G.bsymm _ _ b48) (G.bsymm _ _ b34) (G.bsymm _ _ w2.2) (G.bsymm _ _ b02))
                                  · exact Or.inr (cyc8 0 1 8 4 3 2 7 6 (by decide) w0.2 b18 (G.bsymm _ _ b48) (G.bsymm _ _ b34) (G.bsymm _ _ w2.2) b27 (G.bsymm _ _ w6.2) (G.bsymm _ _ b06))
                            · rcases G.cover 1 8 (by decide) (by decide) (by decide) with r18|b18
                              · rcases G.cover 6 8 (by decide) (by decide) (by decide) with r68|b68
                                · exact Or.inl (cyc5 1 5 4 6 8 (by decide) r15 (G.rsymm _ _ w4.1) r46 r68 (G.rsymm _ _ r18))
                                · exact Or.inr (cyc8 0 2 3 4 5 8 6 7 (by decide) b02 w2.2 b34 w4.2 b58 (G.bsymm _ _ b68) w6.2 (G.bsymm _ _ b07))
                              · exact Or.inr (cyc8 0 1 8 5 4 3 2 7 (by decide) w0.2 b18 (G.bsymm _ _ b58) (G.bsymm _ _ w4.2) (G.bsymm _ _ b34) (G.bsymm _ _ w2.2) b27 (G.bsymm _ _ b07))
                    · rcases G.cover 3 6 (by decide) (by decide) (by decide) with r36|b36
                      · rcases G.cover 1 3 (by decide) (by decide) (by decide) with r13|b13
                        · exact Or.inl (cyc5 1 3 6 4 5 (by decide) r13 r36 (G.rsymm _ _ r46) w4.1 (G.rsymm _ _ r15))
                        · exact Or.inr (cyc8 0 4 5 2 3 1 7 6 (by decide) b04 w4.2 (G.bsymm _ _ b25) w2.2 (G.bsymm _ _ b13) b17 (G.bsymm _ _ w6.2) (G.bsymm _ _ b06))
                      · exact Or.inr (cyc8 0 1 7 6 3 2 5 4 (by decide) w0.2 b17 (G.bsymm _ _ w6.2) (G.bsymm _ _ b36) (G.bsymm _ _ w2.2) b25 (G.bsymm _ _ w4.2) (G.bsymm _ _ b04))
                · exact Or.inr (cyc8 0 1 7 6 5 4 3 2 (by decide) w0.2 b17 (G.bsymm _ _ w6.2) (G.bsymm _ _ b56) (G.bsymm _ _ w4.2) (G.bsymm _ _ b34) (G.bsymm _ _ w2.2) (G.bsymm _ _ b02))
      · rcases G.cover 3 7 (by decide) (by decide) (by decide) with r37|b37
        · rcases G.cover 2 4 (by decide) (by decide) (by decide) with r24|b24
          · exact Or.inl (cyc5 2 3 7 6 4 (by decide) w2.1 r37 (G.rsymm _ _ w6.1) (G.rsymm _ _ r46) (G.rsymm _ _ r24))
          · rcases G.cover 3 5 (by decide) (by decide) (by decide) with r35|b35
            · exact Or.inl (cyc5 3 5 4 6 7 (by decide) r35 (G.rsymm _ _ w4.1) r46 w6.1 (G.rsymm _ _ r37))
            · rcases G.cover 3 6 (by decide) (by decide) (by decide) with r36|b36
              · rcases G.cover 2 5 (by decide) (by decide) (by decide) with r25|b25
                · exact Or.inl (cyc5 2 3 6 4 5 (by decide) w2.1 r36 (G.rsymm _ _ r46) w4.1 (G.rsymm _ _ r25))
                · rcases G.cover 5 7 (by decide) (by decide) (by decide) with r57|b57
                  · exact Or.inl (cyc5 3 6 4 5 7 (by decide) r36 (G.rsymm _ _ r46) w4.1 r57 (G.rsymm _ _ r37))
                  · rcases G.cover 1 6 (by decide) (by decide) (by decide) with r16|b16
                    · rcases G.cover 0 3 (by decide) (by decide) (by decide) with r03|b03
                      · exact Or.inl (cyc5 0 1 6 7 3 (by decide) w0.1 r16 w6.1 (G.rsymm _ _ r37) (G.rsymm _ _ r03))
                      · rcases G.cover 0 7 (by decide) (by decide) (by decide) with r07|b07
                        · exact Or.inl (cyc5 0 1 6 3 7 (by decide) w0.1 r16 (G.rsymm _ _ r36) r37 (G.rsymm _ _ r07))
                        · rcases G.cover 1 2 (by decide) (by decide) (by decide) with r12|b12
                          · exact Or.inl (cyc5 1 2 3 7 6 (by decide) r12 w2.1 r37 (G.rsymm _ _ w6.1) (G.rsymm _ _ r16))
                          · rcases G.cover 6 8 (by decide) (by decide) (by decide) with r68|b68
                            · rcases G.cover 2 8 (by decide) (by decide) (by decide) with r28|b28
                              · exact Or.inl (cyc5 2 3 7 6 8 (by decide) w2.1 r37 (G.rsymm _ _ w6.1) r68 (G.rsymm _ _ r28))
                              · rcases G.cover 7 8 (by decide) (by decide) (by decide) with r78|b78
                                · rcases G.cover 4 8 (by decide) (by decide) (by decide) with r48|b48
                                  · exact Or.inl (cyc5 3 6 4 8 7 (by decide) r36 (G.rsymm _ _ r46) r48 (G.rsymm _ _ r78) (G.rsymm _ _ r37))
                                  · rcases G.cover 4 7 (by decide) (by decide) (by decide) with r47|b47
                                    · rcases G.cover 3 8 (by decide) (by decide) (by decide) with r38|b38
                                      · exact Or.inl (cyc5 3 6 4 7 8 (by decide) r36 (G.rsymm _ _ r46) r47 r78 (G.rsymm _ _ r38))
                                      · exact Or.inr (cyc8 0 1 2 3 8 4 5 7 (by decide) w0.2 b12 w2.2 b38 (G.bsymm _ _ b48) w4.2 b57 (G.bsymm _ _ b07))
                                    · exact Or.inr (cyc8 0 1 5 3 2 8 4 7 (by decide) w0.2 b15 (G.bsymm _ _ b35) (G.bsymm _ _ w2.2) b28 (G.bsymm _ _ b48) b47 (G.bsymm _ _ b07))
                                · rcases G.cover 4 8 (by decide) (by decide) (by decide) with r48|b48
                                  · rcases G.cover 3 4 (by decide) (by decide) (by decide) with r34|b34
                                    · exact Or.inl (cyc5 3 4 8 6 7 (by decide) r34 r48 (G.rsymm _ _ r68) w6.1 (G.rsymm _ _ r37))
                                    · exact Or.inr (cyc8 0 1 5 4 3 2 8 7 (by decide) w0.2 b15 (G.bsymm _ _ w4.2) (G.bsymm _ _ b34) (G.bsymm _ _ w2.2) b28 (G.bsymm _ _ b78) (G.bsymm _ _ b07))
                                  · exact Or.inr (cyc8 0 1 2 3 5 4 8 7 (by decide) w0.2 b12 w2.2 b35 (G.bsymm _ _ w4.2) b48 (G.bsymm _ _ b78) (G.bsymm _ _ b07))
                            · rcases G.cover 4 8 (by decide) (by decide) (by decide) with r48|b48
                              · rcases G.cover 3 8 (by decide) (by decide) (by decide) with r38|b38
                                · exact Or.inl (cyc5 3 7 6 4 8 (by decide) r37 (G.rsymm _ _ w6.1) (G.rsymm _ _ r46) r48 (G.rsymm _ _ r38))
                                · exact Or.inr (cyc8 0 1 5 2 3 8 6 7 (by decide) w0.2 b15 (G.bsymm _ _ b25) w2.2 b38 (G.bsymm _ _ b68) w6.2 (G.bsymm _ _ b07))
                              · exact Or.inr (cyc8 0 1 2 5 4 8 6 7 (by decide) w0.2 b12 b25 (G.bsymm _ _ w4.2) b48 (G.bsymm _ _ b68) w6.2 (G.bsymm _ _ b07))
                    · rcases G.cover 3 4 (by decide) (by decide) (by decide) with r34|b34
                      · rcases G.cover 0 3 (by decide) (by decide) (by decide) with r03|b03
                        · rcases G.cover 0 4 (by decide) (by decide) (by decide) with r04|b04
                          · exact Or.inl (cyc5 0 3 7 6 4 (by decide) r03 r37 (G.rsymm _ _ w6.1) (G.rsymm _ _ r46) (G.rsymm _ _ r04))
                          · exact Or.inr (cyc8 0 1 6 7 5 3 2 4 (by decide) w0.2 b16 w6.2 (G.bsymm _ _ b57) (G.bsymm _ _ b35) (G.bsymm _ _ w2.2) b24 (G.bsymm _ _ b04))
                        · exact Or.inr (cyc8 0 1 6 7 5 4 2 3 (by decide) w0.2 b16 w6.2 (G.bsymm _ _ b57) (G.bsymm _ _ w4.2) (G.bsymm _ _ b24) w2.2 (G.bsymm _ _ b03))
                      · exact Or.inr (cyc8 0 1 6 7 5 4 3 2 (by decide) w0.2 b16 w6.2 (G.bsymm _ _ b57) (G.bsymm _ _ w4.2) (G.bsymm _ _ b34) (G.bsymm _ _ w2.2) (G.bsymm _ _ b02))
              · rcases G.cover 4 7 (by decide) (by decide) (by decide) with r47|b47
                · rcases G.cover 0 7 (by decide) (by decide) (by decide) with r07|b07
                  · rcases G.cover 0 5 (by decide) (by decide) (by decide) with r05|b05
                    · exact Or.inl (cyc5 0 5 4 6 7 (by decide) r05 (G.rsymm _ _ w4.1) r46 w6.1 (G.rsymm _ _ r07))
                    · rcases G.cover 1 7 (by decide) (by decide) (by decide) with r17|b17
                      · rcases G.cover 1 4 (by decide) (by decide) (by decide) with r14|b14
                        · exact Or.inl (cyc5 0 1 4 6 7 (by decide) w0.1 r14 r46 w6.1 (G.rsymm _ _ r07))
                        · rcases G.cover 2 7 (by decide) (by decide) (by decide) with r27|b27
                          · rcases G.cover 5 7 (by decide) (by decide) (by decide) with r57|b57
                            · rcases G.cover 3 4 (by decide) (by decide) (by decide) with r34|b34
                              · exact Or.inl (cyc5 2 3 4 5 7 (by decide) w2.1 r34 w4.1 r57 (G.rsymm _ _ r27))
                              · rcases G.cover 2 6 (by decide) (by decide) (by decide) with r26|b26
                                · exact Or.inl (cyc5 2 3 7 4 6 (by decide) w2.1 r37 (G.rsymm _ _ r47) r46 (G.rsymm _ _ r26))
                                · rcases G.cover 0 4 (by decide) (by decide) (by decide) with r04|b04
                                  · exact Or.inl (cyc5 0 1 7 5 4 (by decide) w0.1 r17 (G.rsymm _ _ r57) (G.rsymm _ _ w4.1) (G.rsymm _ _ r04))
                                  · rcases G.cover 7 8 (by decide) (by decide) (by decide) with r78|b78
                                    · rcases G.cover 1 6 (by decide) (by decide) (by decide) with r16|b16
                                      · exact Or.inl (cyc5 0 1 6 4 7 (by decide) w0.1 r16 (G.rsymm _ _ r46) r47 (G.rsymm _ _ r07))
                                      · rcases G.cover 6 8 (by decide) (by decide) (by decide) with r68|b68
                                        · exact Or.inl (cyc5 4 5 7 8 6 (by decide) w4.1 r57 r78 (G.rsymm _ _ r68) (G.rsymm _ _ r46))
                                        · rcases G.cover 1 8 (by decide) (by decide) (by decide) with r18|b18
                                          · rcases G.cover 5 8 (by decide) (by decide) (by decide) with r58|b58
                                            · exact Or.inl (cyc5 4 5 8 7 6 (by decide) w4.1 r58 (G.rsymm _ _ r78) (G.rsymm _ _ w6.1) (G.rsymm _ _ r46))
                                            · exact Or.inr (cyc8 0 1 4 5 8 6 3 2 (by decide) w0.2 b14 w4.2 b58 (G.bsymm _ _ b68) (G.bsymm _ _ b36) (G.bsymm _ _ w2.2) (G.bsymm _ _ b02))
                                          · exact Or.inr (cyc8 0 1 8 6 2 3 4 5 (by decide) w0.2 b18 (G.bsymm _ _ b68) (G.bsymm _ _ b26) w2.2 b34 w4.2 (G.bsymm _ _ b05))
                                    · rcases G.cover 1 8 (by decide) (by decide) (by decide) with r18|b18
                                      · rcases G.cover 5 8 (by decide) (by decide) (by decide) with r58|b58
                                        · exact Or.inl (cyc5 0 1 8 5 7 (by decide) w0.1 r18 (G.rsymm _ _ r58) r57 (G.rsymm _ _ r07))
                                        · exact Or.inr (cyc8 0 1 4 5 8 7 6 2 (by decide) w0.2 b14 w4.2 b58 (G.bsymm _ _ b78) (G.bsymm _ _ w6.2) (G.bsymm _ _ b26) (G.bsymm _ _ b02))
                                      · exact Or.inr (cyc8 0 1 8 7 6 2 3 4 (by decide) w0.2 b18 (G.bsymm _ _ b78) (G.bsymm _ _ w6.2) (G.bsymm _ _ b26) w2.2 b34 (G.bsymm _ _ b04))
                            · exact Or.inr (cyc8 0 1 4 5 7 6 3 2 (by decide) w0.2 b14 w4.2 b57 (G.bsymm _ _ w6.2) (G.bsymm _ _ b36) (G.bsymm _ _ w2.2) (G.bsymm _ _ b02))
                          · exact Or.inr (cyc8 0 1 4 5 3 6 7 2 (by decide) w0.2 b14 w4.2 (G.bsymm _ _ b35) b36 w6.2 (G.bsymm _ _ b27) (G.bsymm _ _ b02))
                      · exact Or.inr (cyc8 0 1 7 6 3 2 4 5 (by decide) w0.2 b17 (G.bsymm _ _ w6.2) (G.bsymm _ _ b36) (G.bsymm _ _ w2.2) b24 w4.2 (G.bsymm _ _ b05))
                  · exact Or.inr (cyc8 0 1 5 4 2 3 6 7 (by decide) w0.2 b15 (G.bsymm _ _ w4.2) (G.bsymm _ _ b24) w2.2 b36 w6.2 (G.bsymm _ _ b07))
                · exact Or.inr (cyc8 0 1 5 4 7 6 3 2 (by decide) w0.2 b15 (G.bsymm _ _ w4.2) b47 (G.bsymm _ _ w6.2) (G.bsymm _ _ b36) (G.bsymm _ _ w2.2) (G.bsymm _ _ b02))
        · rcases G.cover 0 5 (by decide) (by decide) (by decide) with r05|b05
          · rcases G.cover 1 6 (by decide) (by decide) (by decide) with r16|b16
            · exact Or.inl (cyc5 0 1 6 4 5 (by decide) w0.1 r16 (G.rsymm _ _ r46) w4.1 (G.rsymm _ _ r05))
            · rcases G.cover 0 4 (by decide) (by decide) (by decide) with r04|b04
              · rcases G.cover 1 7 (by decide) (by decide) (by decide) with r17|b17
                · exact Or.inl (cyc5 0 1 7 6 4 (by decide) w0.1 r17 (G.rsymm _ _ w6.1) (G.rsymm _ _ r46) (G.rsymm _ _ r04))
                · rcases G.cover 0 7 (by decide) (by decide) (by decide) with r07|b07
                  · exact Or.inl (cyc5 0 5 4 6 7 (by decide) r05 (G.rsymm _ _ w4.1) r46 w6.1 (G.rsymm _ _ r07))
                  · rcases G.cover 3 4 (by decide) (by decide) (by decide) with r34|b34
                    · rcases G.cover 2 5 (by decide) (by decide) (by decide) with r25|b25
                      · exact Or.inl (cyc5 0 4 3 2 5 (by decide) r04 (G.rsymm _ _ r34) (G.rsymm _ _ w2.1) r25 (G.rsymm _ _ r05))
                      · rcases G.cover 1 3 (by decide) (by decide) (by decide) with r13|b13
                        · exact Or.inl (cyc5 0 1 3 4 5 (by decide) w0.1 r13 r34 w4.1 (G.rsymm _ _ r05))
                        · rcases G.cover 5 7 (by decide) (by decide) (by decide) with r57|b57
                          · exact Or.inl (cyc5 0 4 6 7 5 (by decide) r04 r46 w6.1 (G.rsymm _ _ r57) (G.rsymm _ _ r05))
                          · rcases G.cover 4 8 (by decide) (by decide) (by decide) with r48|b48
                            · rcases G.cover 1 8 (by decide) (by decide) (by decide) with r18|b18
                              · exact Or.inl (cyc5 0 1 8 4 5 (by decide) w0.1 r18 (G.rsymm _ _ r48) w4.1 (G.rsymm _ _ r05))
                              · rcases G.cover 6 8 (by decide) (by decide) (by decide) with r68|b68
                                · rcases G.cover 0 8 (by decide) (by decide) (by decide) with r08|b08
                                  · exact Or.inl (cyc5 0 5 4 6 8 (by decide) r05 (G.rsymm _ _ w4.1) r46 r68 (G.rsymm _ _ r08))
                                  · rcases G.cover 5 6 (by decide) (by decide) (by decide) with r56|b56
                                    · exact Or.inl (cyc5 0 4 8 6 5 (by decide) r04 r48 (G.rsymm _ _ r68) (G.rsymm _ _ r56) (G.rsymm _ _ r05))
                                    · exact Or.inr (cyc8 0 2 3 7 6 5 1 8 (by decide) b02 w2.2 b37 (G.bsymm _ _ w6.2) (G.bsymm _ _ b56) (G.bsymm _ _ b15) b18 (G.bsymm _ _ b08))
                                · rcases G.cover 0 8 (by decide) (by decide) (by decide) with r08|b08
                                  · rcases G.cover 3 8 (by decide) (by decide) (by decide) with r38|b38
                                    · exact Or.inl (cyc5 0 5 4 3 8 (by decide) r05 (G.rsymm _ _ w4.1) (G.rsymm _ _ r34) r38 (G.rsymm _ _ r08))
                                    · exact Or.inr (cyc8 0 1 5 2 3 8 6 7 (by decide) w0.2 b15 (G.bsymm _ _ b25) w2.2 b38 (G.bsymm _ _ b68) w6.2 (G.bsymm _ _ b07))
                                  · exact Or.inr (cyc8 0 1 3 2 5 7 6 8 (by decide) w0.2 b13 (G.bsymm _ _ w2.2) b25 b57 (G.bsymm _ _ w6.2) b68 (G.bsymm _ _ b08))
                            · rcases G.cover 2 8 (by decide) (by decide) (by decide) with r28|b28
                              · rcases G.cover 6 8 (by decide) (by decide) (by decide) with r68|b68
                                · exact Or.inl (cyc5 2 3 4 6 8 (by decide) w2.1 r34 r46 r68 (G.rsymm _ _ r28))
                                · exact Or.inr (cyc8 0 1 7 6 8 4 5 2 (by decide) w0.2 b17 (G.bsymm _ _ w6.2) b68 (G.bsymm _ _ b48) w4.2 (G.bsymm _ _ b25) (G.bsymm _ _ b02))
                              · exact Or.inr (cyc8 0 1 3 2 8 4 5 7 (by decide) w0.2 b13 (G.bsymm _ _ w2.2) b28 (G.bsymm _ _ b48) w4.2 b57 (G.bsymm _ _ b07))
                    · exact Or.inr (cyc8 0 2 3 4 5 1 6 7 (by decide) b02 w2.2 b34 w4.2 (G.bsymm _ _ b15) b16 w6.2 (G.bsymm _ _ b07))
              · exact Or.inr (cyc8 0 2 3 7 6 1 5 4 (by decide) b02 w2.2 b37 (G.bsymm _ _ w6.2) (G.bsymm _ _ b16) b15 (G.bsymm _ _ w4.2) (G.bsymm _ _ b04))
          · rcases G.cover 6 8 (by decide) (by decide) (by decide) with r68|b68
            · rcases G.cover 1 6 (by decide) (by decide) (by decide) with r16|b16
              · rcases G.cover 0 4 (by decide) (by decide) (by decide) with r04|b04
                · rcases G.cover 1 8 (by decide) (by decide) (by decide) with r18|b18
                  · exact Or.inl (cyc5 0 1 8 6 4 (by decide) w0.1 r18 (G.rsymm _ _ r68) (G.rsymm _ _ r46) (G.rsymm _ _ r04))
                  · rcases G.cover 4 7 (by decide) (by decide) (by decide) with r47|b47
                    · exact Or.inl (cyc5 0 1 6 7 4 (by decide) w0.1 r16 w6.1 (G.rsymm _ _ r47) (G.rsymm _ _ r04))
                    · rcases G.cover 4 8 (by decide) (by decide) (by decide) with r48|b48
                      · exact Or.inl (cyc5 0 1 6 8 4 (by decide) w0.1 r16 r68 (G.rsymm _ _ r48) (G.rsymm _ _ r04))
                      · exact Or.inr (cyc8 0 2 3 7 4 8 1 5 (by decide) b02 w2.2 b37 (G.bsymm _ _ b47) b48 (G.bsymm _ _ b18) b15 (G.bsymm _ _ b05))
                · rcases G.cover 1 4 (by decide) (by decide) (by decide) with r14|b14
                  · rcases G.cover 5 8 (by decide) (by decide) (by decide) with r58|b58
                    · exact Or.inl (cyc5 1 4 5 8 6 (by decide) r14 w4.1 r58 (G.rsymm _ _ r68) (G.rsymm _ _ r16))
                    · rcases G.cover 0 7 (by decide) (by decide) (by decide) with r07|b07
                      · exact Or.inl (cyc5 0 1 4 6 7 (by decide) w0.1 r14 r46 w6.1 (G.rsymm _ _ r07))
                      · rcases G.cover 0 8 (by decide) (by decide) (by decide) with r08|b08
                        · exact Or.inl (cyc5 0 1 4 6 8 (by decide) w0.1 r14 r46 r68 (G.rsymm _ _ r08))
                        · rcases G.cover 5 7 (by decide) (by decide) (by decide) with r57|b57
                          · exact Or.inl (cyc5 1 4 5 7 6 (by decide) r14 w4.1 r57 (G.rsymm _ _ w6.1) (G.rsymm _ _ r16))
                          · rcases G.cover 3 6 (by decide) (by decide) (by decide) with r36|b36
                            · rcases G.cover 1 2 (by decide) (by decide) (by decide) with r12|b12
                              · exact Or.inl (cyc5 1 2 3 6 4 (by decide) r12 w2.1 r36 (G.rsymm _ _ r46) (G.rsymm _ _ r14))
                              · rcases G.cover 4 8 (by decide) (by decide) (by decide) with r48|b48
                                · rcases G.cover 7 8 (by decide) (by decide) (by decide) with r78|b78
                                  · exact Or.inl (cyc5 1 4 8 7 6 (by decide) r14 r48 (G.rsymm _ _ r78) (G.rsymm _ _ w6.1) (G.rsymm _ _ r16))
                                  · exact Or.inr (cyc8 0 1 2 3 7 8 5 4 (by decide) w0.2 b12 w2.2 b37 b78 (G.bsymm _ _ b58) (G.bsymm _ _ w4.2) (G.bsymm _ _ b04))
                                · exact Or.inr (cyc8 0 1 2 3 7 5 4 8 (by decide) w0.2 b12 w2.2 b37 (G.bsymm _ _ b57) (G.bsymm _ _ w4.2) b48 (G.bsymm _ _ b08))
                            · rcases G.cover 1 2 (by decide) (by decide) (by decide) with r12|b12
                              · rcases G.cover 2 8 (by decide) (by decide) (by decide) with r28|b28
                                · exact Or.inl (cyc5 1 2 8 6 4 (by decide) r12 r28 (G.rsymm _ _ r68) (G.rsymm _ _ r46) (G.rsymm _ _ r14))
                                · exact Or.inr (cyc8 0 1 5 7 6 3 2 8 (by decide) w0.2 b15 b57 (G.bsymm _ _ w6.2) (G.bsymm _ _ b36) (G.bsymm _ _ w2.2) b28 (G.bsymm _ _ b08))
                              · exact Or.inr (cyc8 0 1 2 3 6 7 5 4 (by decide) w0.2 b12 w2.2 b36 w6.2 (G.bsymm _ _ b57) (G.bsymm _ _ w4.2) (G.bsymm _ _ b04))
                  · rcases G.cover 5 6 (by decide) (by decide) (by decide) with r56|b56
                    · rcases G.cover 7 8 (by decide) (by decide) (by decide) with r78|b78
                      · rcases G.cover 4 7 (by decide) (by decide) (by decide) with r47|b47
                        · exact Or.inl (cyc5 4 5 6 8 7 (by decide) w4.1 r56 r68 (G.rsymm _ _ r78) (G.rsymm _ _ r47))
                        · rcases G.cover 3 6 (by decide) (by decide) (by decide) with r36|b36
                          · rcases G.cover 2 8 (by decide) (by decide) (by decide) with r28|b28
                            · exact Or.inl (cyc5 2 3 6 7 8 (by decide) w2.1 r36 w6.1 r78 (G.rsymm _ _ r28))
                            · rcases G.cover 5 8 (by decide) (by decide) (by decide) with r58|b58
                              · exact Or.inl (cyc5 4 5 8 7 6 (by decide) w4.1 r58 (G.rsymm _ _ r78) (G.rsymm _ _ w6.1) (G.rsymm _ _ r46))
                              · exact Or.inr (cyc8 0 1 4 7 3 2 8 5 (by decide) w0.2 b14 b47 (G.bsymm _ _ b37) (G.bsymm _ _ w2.2) b28 (G.bsymm _ _ b58) (G.bsymm _ _ b05))
                          · exact Or.inr (cyc8 0 1 5 4 7 6 3 2 (by decide) w0.2 b15 (G.bsymm _ _ w4.2) b47 (G.bsymm _ _ w6.2) (G.bsymm _ _ b36) (G.bsymm _ _ w2.2) (G.bsymm _ _ b02))
                      · rcases G.cover 4 8 (by decide) (by decide) (by decide) with r48|b48
                        · rcases G.cover 1 8 (by decide) (by decide) (by decide) with r18|b18
                          · exact Or.inl (cyc5 1 6 5 4 8 (by decide) r16 (G.rsymm _ _ r56) (G.rsymm _ _ w4.1) r48 (G.rsymm _ _ r18))
                          · exact Or.inr (cyc8 0 2 3 7 8 1 4 5 (by decide) b02 w2.2 b37 b78 (G.bsymm _ _ b18) b14 w4.2 (G.bsymm _ _ b05))
                        · exact Or.inr (cyc8 0 1 5 4 8 7 3 2 (by decide) w0.2 b15 (G.bsymm _ _ w4.2) b48 (G.bsymm _ _ b78) (G.bsymm _ _ b37) (G.bsymm _ _ w2.2) (G.bsymm _ _ b02))
                    · exact Or.inr (cyc8 0 1 4 5 6 7 3 2 (by decide) w0.2 b14 w4.2 b56 w6.2 (G.bsymm _ _ b37) (G.bsymm _ _ w2.2) (G.bsymm _ _ b02))
              · rcases G.cover 2 4 (by decide) (by decide) (by decide) with r24|b24
                · rcases G.cover 3 8 (by decide) (by decide) (by decide) with r38|b38
                  · exact Or.inl (cyc5 2 3 8 6 4 (by decide) w2.1 r38 (G.rsymm _ _ r68) (G.rsymm _ _ r46) (G.rsymm _ _ r24))
                  · rcases G.cover 4 8 (by decide) (by decide) (by decide) with r48|b48
                    · rcases G.cover 2 8 (by decide) (by decide) (by decide) with r28|b28
                      · rcases G.cover 2 7 (by decide) (by decide) (by decide) with r27|b27
                        · exact Or.inl (cyc5 2 4 8 6 7 (by decide) r24 r48 (G.rsymm _ _ r68) w6.1 (G.rsymm _ _ r27))
                        · rcases G.cover 3 6 (by decide) (by decide) (by decide) with r36|b36
                          · exact Or.inl (cyc5 2 3 6 4 8 (by decide) w2.1 r36 (G.rsymm _ _ r46) r48 (G.rsymm _ _ r28))
                          · rcases G.cover 4 7 (by decide) (by decide) (by decide) with r47|b47
                            · exact Or.inl (cyc5 2 4 7 6 8 (by decide) r24 r47 (G.rsymm _ _ w6.1) r68 (G.rsymm _ _ r28))
                            · exact Or.inr (cyc8 0 1 5 4 7 6 3 2 (by decide) w0.2 b15 (G.bsymm _ _ w4.2) b47 (G.bsymm _ _ w6.2) (G.bsymm _ _ b36) (G.bsymm _ _ w2.2) (G.bsymm _ _ b02))
                      · exact Or.inr (cyc8 0 2 8 3 7 6 1 5 (by decide) b02 b28 (G.bsymm _ _ b38) b37 (G.bsymm _ _ w6.2) (G.bsymm _ _ b16) b15 (G.bsymm _ _ b05))
                    · exact Or.inr (cyc8 0 1 6 7 3 8 4 5 (by decide) w0.2 b16 w6.2 (G.bsymm _ _ b37) b38 (G.bsymm _ _ b48) w4.2 (G.bsymm _ _ b05))
                · exact Or.inr (cyc8 0 1 6 7 3 2 4 5 (by decide) w0.2 b16 w6.2 (G.bsymm _ _ b37) (G.bsymm _ _ w2.2) b24 w4.2 (G.bsymm _ _ b05))
            · rcases G.cover 4 8 (by decide) (by decide) (by decide) with r48|b48
              · rcases G.cover 1 8 (by decide) (by decide) (by decide) with r18|b18
                · rcases G.cover 5 8 (by decide) (by decide) (by decide) with r58|b58
                  · rcases G.cover 1 6 (by decide) (by decide) (by decide) with r16|b16
                    · exact Or.inl (cyc5 1 6 4 5 8 (by decide) r16 (G.rsymm _ _ r46) w4.1 r58 (G.rsymm _ _ r18))
                    · rcases G.cover 7 8 (by decide) (by decide) (by decide) with r78|b78
                      · exact Or.inl (cyc5 4 5 8 7 6 (by decide) w4.1 r58 (G.rsymm _ _ r78) (G.rsymm _ _ w6.1) (G.rsymm _ _ r46))
                      · exact Or.inr (cyc8 0 2 3 7 8 6 1 5 (by decide) b02 w2.2 b37 b78 (G.bsymm _ _ b68) (G.bsymm _ _ b16) b15 (G.bsymm _ _ b05))
                  · exact Or.inr (cyc8 0 1 5 8 6 7 3 2 (by decide) w0.2 b15 b58 (G.bsymm _ _ b68) w6.2 (G.bsymm _ _ b37) (G.bsymm _ _ w2.2) (G.bsymm _ _ b02))
                · exact Or.inr (cyc8 0 2 3 7 6 8 1 5 (by decide) b02 w2.2 b37 (G.bsymm _ _ w6.2) b68 (G.bsymm _ _ b18) b15 (G.bsymm _ _ b05))
              · exact Or.inr (cyc8 0 2 3 7 6 8 4 5 (by decide) b02 w2.2 b37 (G.bsymm _ _ w6.2) b68 (G.bsymm _ _ b48) w4.2 (G.bsymm _ _ b05))
    · rcases G.cover 1 5 (by decide) (by decide) (by decide) with r15|b15
      · rcases G.cover 0 3 (by decide) (by decide) (by decide) with r03|b03
        · rcases G.cover 2 5 (by decide) (by decide) (by decide) with r25|b25
          · exact Or.inl (cyc5 0 1 5 2 3 (by decide) w0.1 r15 (G.rsymm _ _ r25) w2.1 (G.rsymm _ _ r03))
          · rcases G.cover 3 4 (by decide) (by decide) (by decide) with r34|b34
            · exact Or.inl (cyc5 0 1 5 4 3 (by decide) w0.1 r15 (G.rsymm _ _ w4.1) (G.rsymm _ _ r34) (G.rsymm _ _ r03))
            · rcases G.cover 1 7 (by decide) (by decide) (by decide) with r17|b17
              · rcases G.cover 3 6 (by decide) (by decide) (by decide) with r36|b36
                · exact Or.inl (cyc5 0 1 7 6 3 (by decide) w0.1 r17 (G.rsymm _ _ w6.1) (G.rsymm _ _ r36) (G.rsymm _ _ r03))
                · rcases G.cover 2 7 (by decide) (by decide) (by decide) with r27|b27
                  · exact Or.inl (cyc5 0 1 7 2 3 (by decide) w0.1 r17 (G.rsymm _ _ r27) w2.1 (G.rsymm _ _ r03))
                  · rcases G.cover 1 3 (by decide) (by decide) (by decide) with r13|b13
                    · rcases G.cover 0 4 (by decide) (by decide) (by decide) with r04|b04
                      · exact Or.inl (cyc5 0 3 1 5 4 (by decide) r03 (G.rsymm _ _ r13) r15 (G.rsymm _ _ w4.1) (G.rsymm _ _ r04))
                      · rcases G.cover 0 6 (by decide) (by decide) (by decide) with r06|b06
                        · exact Or.inl (cyc5 0 3 1 7 6 (by decide) r03 (G.rsymm _ _ r13) r17 (G.rsymm _ _ w6.1) (G.rsymm _ _ r06))
                        · rcases G.cover 2 4 (by decide) (by decide) (by decide) with r24|b24
                          · exact Or.inl (cyc5 1 3 2 4 5 (by decide) r13 (G.rsymm _ _ w2.1) r24 w4.1 (G.rsymm _ _ r15))
                          · rcases G.cover 1 8 (by decide) (by decide) (by decide) with r18|b18
                            · rcases G.cover 2 8 (by decide) (by decide) (by decide) with r28|b28
                              · exact Or.inl (cyc5 0 1 8 2 3 (by decide) w0.1 r18 (G.rsymm _ _ r28) w2.1 (G.rsymm _ _ r03))
                              · rcases G.cover 5 8 (by decide) (by decide) (by decide) with r58|b58
                                · rcases G.cover 3 8 (by decide) (by decide) (by decide) with r38|b38
                                  · exact Or.inl (cyc5 0 1 5 8 3 (by decide) w0.1 r15 r58 (G.rsymm _ _ r38) (G.rsymm _ _ r03))
                                  · rcases G.cover 5 7 (by decide) (by decide) (by decide) with r57|b57
                                    · rcases G.cover 7 8 (by decide) (by decide) (by decide) with r78|b78
                                      · rcases G.cover 0 8 (by decide) (by decide) (by decide) with r08|b08
                                        · exact Or.inl (cyc5 0 1 5 7 8 (by decide) w0.1 r15 r57 r78 (G.rsymm _ _ r08))
                                        · exact Or.inr (cyc8 0 4 5 2 7 6 3 8 (by decide) b04 w4.2 (G.bsymm _ _ b25) b27 (G.bsymm _ _ w6.2) (G.bsymm _ _ b36) b38 (G.bsymm _ _ b08))
                                      · exact Or.inr (cyc8 0 4 5 2 3 8 7 6 (by decide) b04 w4.2 (G.bsymm _ _ b25) w2.2 b38 (G.bsymm _ _ b78) (G.bsymm _ _ w6.2) (G.bsymm _ _ b06))
                                    · exact Or.inr (cyc8 0 2 8 3 4 5 7 6 (by decide) b02 b28 (G.bsymm _ _ b38) b34 w4.2 b57 (G.bsymm _ _ w6.2) (G.bsymm _ _ b06))
                                · rcases G.cover 7 8 (by decide) (by decide) (by decide) with r78|b78
                                  · rcases G.cover 3 8 (by decide) (by decide) (by decide) with r38|b38
                                    · exact Or.inl (cyc5 0 1 7 8 3 (by decide) w0.1 r17 r78 (G.rsymm _ _ r38) (G.rsymm _ _ r03))
                                    · exact Or.inr (cyc8 0 4 5 8 3 2 7 6 (by decide) b04 w4.2 b58 (G.bsymm _ _ b38) (G.bsymm _ _ w2.2) b27 (G.bsymm _ _ w6.2) (G.bsymm _ _ b06))
                                  · exact Or.inr (cyc8 0 2 3 4 5 8 7 6 (by decide) b02 w2.2 b34 w4.2 b58 (G.bsymm _ _ b78) (G.bsymm _ _ w6.2) (G.bsymm _ _ b06))
                            · rcases G.cover 5 8 (by decide) (by decide) (by decide) with r58|b58
                              · rcases G.cover 7 8 (by decide) (by decide) (by decide) with r78|b78
                                · rcases G.cover 3 8 (by decide) (by decide) (by decide) with r38|b38
                                  · exact Or.inl (cyc5 0 1 5 8 3 (by decide) w0.1 r15 r58 (G.rsymm _ _ r38) (G.rsymm _ _ r03))
                                  · exact Or.inr (cyc8 0 1 8 3 2 5 4 6 (by decide) w0.2 b18 (G.bsymm _ _ b38) (G.bsymm _ _ w2.2) b25 (G.bsymm _ _ w4.2) b46 (G.bsymm _ _ b06))
                                · exact Or.inr (cyc8 0 1 8 7 6 3 2 4 (by decide) w0.2 b18 (G.bsymm _ _ b78) (G.bsymm _ _ w6.2) (G.bsymm _ _ b36) (G.bsymm _ _ w2.2) b24 (G.bsymm _ _ b04))
                              · exact Or.inr (cyc8 0 1 8 5 4 2 3 6 (by decide) w0.2 b18 (G.bsymm _ _ b58) (G.bsymm _ _ w4.2) (G.bsymm _ _ b24) w2.2 b36 (G.bsymm _ _ b06))
                    · rcases G.cover 5 7 (by decide) (by decide) (by decide) with r57|b57
                      · rcases G.cover 0 5 (by decide) (by decide) (by decide) with r05|b05
                        · rcases G.cover 3 7 (by decide) (by decide) (by decide) with r37|b37
                          · exact Or.inl (cyc5 0 1 5 7 3 (by decide) w0.1 r15 r57 (G.rsymm _ _ r37) (G.rsymm _ _ r03))
                          · exact Or.inr (cyc8 0 1 3 7 6 4 5 2 (by decide) w0.2 b13 b37 (G.bsymm _ _ w6.2) (G.bsymm _ _ b46) w4.2 (G.bsymm _ _ b25) (G.bsymm _ _ b02))
                        · exact Or.inr (cyc8 0 1 3 2 7 6 4 5 (by decide) w0.2 b13 (G.bsymm _ _ w2.2) b27 (G.bsymm _ _ w6.2) (G.bsymm _ _ b46) w4.2 (G.bsymm _ _ b05))
                      · exact Or.inr (cyc8 0 1 3 4 6 7 5 2 (by decide) w0.2 b13 b34 b46 w6.2 (G.bsymm _ _ b57) (G.bsymm _ _ b25) (G.bsymm _ _ b02))
              · rcases G.cover 3 5 (by decide) (by decide) (by decide) with r35|b35
                · rcases G.cover 5 6 (by decide) (by decide) (by decide) with r56|b56
                  · rcases G.cover 0 7 (by decide) (by decide) (by decide) with r07|b07
                    · exact Or.inl (cyc5 0 1 5 6 7 (by decide) w0.1 r15 r56 w6.1 (G.rsymm _ _ r07))
                    · rcases G.cover 3 6 (by decide) (by decide) (by decide) with r36|b36
                      · exact Or.inl (cyc5 0 1 5 6 3 (by decide) w0.1 r15 r56 (G.rsymm _ _ r36) (G.rsymm _ _ r03))
                      · exact Or.inr (cyc8 0 1 7 6 3 4 5 2 (by decide) w0.2 b17 (G.bsymm _ _ w6.2) (G.bsymm _ _ b36) b34 w4.2 (G.bsymm _ _ b25) (G.bsymm _ _ b02))
                  · exact Or.inr (cyc8 0 1 7 6 5 4 3 2 (by decide) w0.2 b17 (G.bsymm _ _ w6.2) (G.bsymm _ _ b56) (G.bsymm _ _ w4.2) (G.bsymm _ _ b34) (G.bsymm _ _ w2.2) (G.bsymm _ _ b02))
                · exact Or.inr (cyc8 0 1 7 6 4 5 3 2 (by decide) w0.2 b17 (G.bsymm _ _ w6.2) (G.bsymm _ _ b46) w4.2 (G.bsymm _ _ b35) (G.bsymm _ _ w2.2) (G.bsymm _ _ b02))
        · rcases G.cover 1 7 (by decide) (by decide) (by decide) with r17|b17
          · rcases G.cover 4 7 (by decide) (by decide) (by decide) with r47|b47
            · rcases G.cover 0 5 (by decide) (by decide) (by decide) with r05|b05
              · exact Or.inl (cyc5 0 1 7 4 5 (by decide) w0.1 r17 (G.rsymm _ _ r47) w4.1 (G.rsymm _ _ r05))
              · rcases G.cover 1 6 (by decide) (by decide) (by decide) with r16|b16
                · exact Or.inl (cyc5 1 5 4 7 6 (by decide) r15 (G.rsymm _ _ w4.1) r47 (G.rsymm _ _ w6.1) (G.rsymm _ _ r16))
                · rcases G.cover 0 7 (by decide) (by decide) (by decide) with r07|b07
                  · exact Or.inl (cyc5 0 1 5 4 7 (by decide) w0.1 r15 (G.rsymm _ _ w4.1) r47 (G.rsymm _ _ r07))
                  · rcases G.cover 2 7 (by decide) (by decide) (by decide) with r27|b27
                    · rcases G.cover 3 5 (by decide) (by decide) (by decide) with r35|b35
                      · exact Or.inl (cyc5 2 3 5 4 7 (by decide) w2.1 r35 (G.rsymm _ _ w4.1) r47 (G.rsymm _ _ r27))
                      · rcases G.cover 1 2 (by decide) (by decide) (by decide) with r12|b12
                        · exact Or.inl (cyc5 1 2 7 4 5 (by decide) r12 r27 (G.rsymm _ _ r47) w4.1 (G.rsymm _ _ r15))
                        · exact Or.inr (cyc8 0 1 2 3 5 4 6 7 (by decide) w0.2 b12 w2.2 b35 (G.bsymm _ _ w4.2) b46 w6.2 (G.bsymm _ _ b07))
                    · rcases G.cover 1 3 (by decide) (by decide) (by decide) with r13|b13
                      · rcases G.cover 2 4 (by decide) (by decide) (by decide) with r24|b24
                        · exact Or.inl (cyc5 1 3 2 4 5 (by decide) r13 (G.rsymm _ _ w2.1) r24 w4.1 (G.rsymm _ _ r15))
                        · rcases G.cover 3 5 (by decide) (by decide) (by decide) with r35|b35
                          · exact Or.inl (cyc5 1 3 5 4 7 (by decide) r13 r35 (G.rsymm _ _ w4.1) r47 (G.rsymm _ _ r17))
                          · exact Or.inr (cyc8 0 1 6 4 5 3 2 7 (by decide) w0.2 b16 (G.bsymm _ _ b46) w4.2 (G.bsymm _ _ b35) (G.bsymm _ _ w2.2) b27 (G.bsymm _ _ b07))
                      · exact Or.inr (cyc8 0 1 3 2 7 6 4 5 (by decide) w0.2 b13 (G.bsymm _ _ w2.2) b27 (G.bsymm _ _ w6.2) (G.bsymm _ _ b46) w4.2 (G.bsymm _ _ b05))
            · rcases G.cover 5 6 (by decide) (by decide) (by decide) with r56|b56
              · rcases G.cover 0 7 (by decide) (by decide) (by decide) with r07|b07
                · exact Or.inl (cyc5 0 1 5 6 7 (by decide) w0.1 r15 r56 w6.1 (G.rsymm _ _ r07))
                · rcases G.cover 1 4 (by decide) (by decide) (by decide) with r14|b14
                  · exact Or.inl (cyc5 1 4 5 6 7 (by decide) r14 w4.1 r56 w6.1 (G.rsymm _ _ r17))
                  · rcases G.cover 0 5 (by decide) (by decide) (by decide) with r05|b05
                    · exact Or.inl (cyc5 0 1 7 6 5 (by decide) w0.1 r17 (G.rsymm _ _ w6.1) (G.rsymm _ _ r56) (G.rsymm _ _ r05))
                    · rcases G.cover 2 5 (by decide) (by decide) (by decide) with r25|b25
                      · rcases G.cover 3 7 (by decide) (by decide) (by decide) with r37|b37
                        · exact Or.inl (cyc5 2 3 7 6 5 (by decide) w2.1 r37 (G.rsymm _ _ w6.1) (G.rsymm _ _ r56) (G.rsymm _ _ r25))
                        · rcases G.cover 1 2 (by decide) (by decide) (by decide) with r12|b12
                          · exact Or.inl (cyc5 1 2 5 6 7 (by decide) r12 r25 r56 w6.1 (G.rsymm _ _ r17))
                          · exact Or.inr (cyc8 0 1 2 3 7 6 4 5 (by decide) w0.2 b12 w2.2 b37 (G.bsymm _ _ w6.2) (G.bsymm _ _ b46) w4.2 (G.bsymm _ _ b05))
                      · rcases G.cover 1 3 (by decide) (by decide) (by decide) with r13|b13
                        · rcases G.cover 1 6 (by decide) (by decide) (by decide) with r16|b16
                          · rcases G.cover 3 6 (by decide) (by decide) (by decide) with r36|b36
                            · rcases G.cover 3 7 (by decide) (by decide) (by decide) with r37|b37
                              · exact Or.inl (cyc5 1 3 7 6 5 (by decide) r13 r37 (G.rsymm _ _ w6.1) (G.rsymm _ _ r56) (G.rsymm _ _ r15))
                              · exact Or.inr (cyc8 0 1 4 6 7 3 2 5 (by decide) w0.2 b14 b46 w6.2 (G.bsymm _ _ b37) (G.bsymm _ _ w2.2) b25 (G.bsymm _ _ b05))
                            · exact Or.inr (cyc8 0 1 4 5 2 3 6 7 (by decide) w0.2 b14 w4.2 (G.bsymm _ _ b25) w2.2 b36 w6.2 (G.bsymm _ _ b07))
                          · exact Or.inr (cyc8 0 1 6 7 4 5 2 3 (by decide) w0.2 b16 w6.2 (G.bsymm _ _ b47) w4.2 (G.bsymm _ _ b25) w2.2 (G.bsymm _ _ b03))
                        · exact Or.inr (cyc8 0 1 3 2 5 4 6 7 (by decide) w0.2 b13 (G.bsymm _ _ w2.2) b25 (G.bsymm _ _ w4.2) b46 w6.2 (G.bsymm _ _ b07))
              · rcases G.cover 1 4 (by decide) (by decide) (by decide) with r14|b14
                · rcases G.cover 2 5 (by decide) (by decide) (by decide) with r25|b25
                  · rcases G.cover 2 7 (by decide) (by decide) (by decide) with r27|b27
                    · exact Or.inl (cyc5 1 4 5 2 7 (by decide) r14 w4.1 (G.rsymm _ _ r25) r27 (G.rsymm _ _ r17))
                    · rcases G.cover 1 3 (by decide) (by decide) (by decide) with r13|b13
                      · exact Or.inl (cyc5 1 3 2 5 4 (by decide) r13 (G.rsymm _ _ w2.1) r25 (G.rsymm _ _ w4.1) (G.rsymm _ _ r14))
                      · rcases G.cover 1 6 (by decide) (by decide) (by decide) with r16|b16
                        · rcases G.cover 2 6 (by decide) (by decide) (by decide) with r26|b26
                          · exact Or.inl (cyc5 1 4 5 2 6 (by decide) r14 w4.1 (G.rsymm _ _ r25) r26 (G.rsymm _ _ r16))
                          · rcases G.cover 0 5 (by decide) (by decide) (by decide) with r05|b05
                            · rcases G.cover 3 5 (by decide) (by decide) (by decide) with r35|b35
                              · rcases G.cover 3 6 (by decide) (by decide) (by decide) with r36|b36
                                · exact Or.inl (cyc5 0 1 6 3 5 (by decide) w0.1 r16 (G.rsymm _ _ r36) r35 (G.rsymm _ _ r05))
                                · exact Or.inr (cyc8 0 1 3 6 5 4 7 2 (by decide) w0.2 b13 b36 (G.bsymm _ _ b56) (G.bsymm _ _ w4.2) b47 (G.bsymm _ _ b27) (G.bsymm _ _ b02))
                              · exact Or.inr (cyc8 0 1 3 5 4 6 7 2 (by decide) w0.2 b13 b35 (G.bsymm _ _ w4.2) b46 w6.2 (G.bsymm _ _ b27) (G.bsymm _ _ b02))
                            · exact Or.inr (cyc8 0 1 3 2 6 7 4 5 (by decide) w0.2 b13 (G.bsymm _ _ w2.2) b26 w6.2 (G.bsymm _ _ b47) w4.2 (G.bsymm _ _ b05))
                        · exact Or.inr (cyc8 0 1 6 5 4 7 2 3 (by decide) w0.2 b16 (G.bsymm _ _ b56) (G.bsymm _ _ w4.2) b47 (G.bsymm _ _ b27) w2.2 (G.bsymm _ _ b03))
                  · rcases G.cover 1 6 (by decide) (by decide) (by decide) with r16|b16
                    · rcases G.cover 5 7 (by decide) (by decide) (by decide) with r57|b57
                      · exact Or.inl (cyc5 1 4 5 7 6 (by decide) r14 w4.1 r57 (G.rsymm _ _ w6.1) (G.rsymm _ _ r16))
                      · rcases G.cover 1 8 (by decide) (by decide) (by decide) with r18|b18
                        · rcases G.cover 1 3 (by decide) (by decide) (by decide) with r13|b13
                          · rcases G.cover 2 4 (by decide) (by decide) (by decide) with r24|b24
                            · exact Or.inl (cyc5 1 3 2 4 5 (by decide) r13 (G.rsymm _ _ w2.1) r24 w4.1 (G.rsymm _ _ r15))
                            · rcases G.cover 2 6 (by decide) (by decide) (by decide) with r26|b26
                              · exact Or.inl (cyc5 1 3 2 6 7 (by decide) r13 (G.rsymm _ _ w2.1) r26 w6.1 (G.rsymm _ _ r17))
                              · rcases G.cover 2 7 (by decide) (by decide) (by decide) with r27|b27
                                · exact Or.inl (cyc5 1 3 2 7 6 (by decide) r13 (G.rsymm _ _ w2.1) r27 (G.rsymm _ _ w6.1) (G.rsymm _ _ r16))
                                · rcases G.cover 0 8 (by decide) (by decide) (by decide) with r08|b08
                                  · rcases G.cover 4 8 (by decide) (by decide) (by decide) with r48|b48
                                    · exact Or.inl (cyc5 0 1 5 4 8 (by decide) w0.1 r15 (G.rsymm _ _ w4.1) r48 (G.rsymm _ _ r08))
                                    · rcases G.cover 3 8 (by decide) (by decide) (by decide) with r38|b38
                                      · rcases G.cover 5 8 (by decide) (by decide) (by decide) with r58|b58
                                        · exact Or.inl (cyc5 0 1 4 5 8 (by decide) w0.1 r14 w4.1 r58 (G.rsymm _ _ r08))
                                        · rcases G.cover 3 6 (by decide) (by decide) (by decide) with r36|b36
                                          · exact Or.inl (cyc5 0 1 6 3 8 (by decide) w0.1 r16 (G.rsymm _ _ r36) r38 (G.rsymm _ _ r08))
                                          · exact Or.inr (cyc8 0 2 4 8 5 7 6 3 (by decide) b02 b24 b48 (G.bsymm _ _ b58) b57 (G.bsymm _ _ w6.2) (G.bsymm _ _ b36) (G.bsymm _ _ b03))
                                      · exact Or.inr (cyc8 0 2 6 7 5 4 8 3 (by decide) b02 b26 w6.2 (G.bsymm _ _ b57) (G.bsymm _ _ w4.2) b48 (G.bsymm _ _ b38) (G.bsymm _ _ b03))
                                  · rcases G.cover 4 8 (by decide) (by decide) (by decide) with r48|b48
                                    · rcases G.cover 6 8 (by decide) (by decide) (by decide) with r68|b68
                                      · exact Or.inl (cyc5 1 4 8 6 7 (by decide) r14 r48 (G.rsymm _ _ r68) w6.1 (G.rsymm _ _ r17))
                                      · exact Or.inr (cyc8 0 3 2 4 5 7 6 8 (by decide) b03 (G.bsymm _ _ w2.2) b24 w4.2 b57 (G.bsymm _ _ w6.2) b68 (G.bsymm _ _ b08))
                                    · exact Or.inr (cyc8 0 3 2 6 7 5 4 8 (by decide) b03 (G.bsymm _ _ w2.2) b26 w6.2 (G.bsymm _ _ b57) (G.bsymm _ _ w4.2) b48 (G.bsymm _ _ b08))
                          · rcases G.cover 3 6 (by decide) (by decide) (by decide) with r36|b36
                            · rcases G.cover 3 4 (by decide) (by decide) (by decide) with r34|b34
                              · exact Or.inl (cyc5 1 4 3 6 7 (by decide) r14 (G.rsymm _ _ r34) r36 w6.1 (G.rsymm _ _ r17))
                              · exact Or.inr (cyc8 0 1 3 4 6 7 5 2 (by decide) w0.2 b13 b34 b46 w6.2 (G.bsymm _ _ b57) (G.bsymm _ _ b25) (G.bsymm _ _ b02))
                            · exact Or.inr (cyc8 0 1 3 6 7 4 5 2 (by decide) w0.2 b13 b36 w6.2 (G.bsymm _ _ b47) w4.2 (G.bsymm _ _ b25) (G.bsymm _ _ b02))
                        · rcases G.cover 6 8 (by decide) (by decide) (by decide) with r68|b68
                          · rcases G.cover 4 8 (by decide) (by decide) (by decide) with r48|b48
                            · exact Or.inl (cyc5 1 4 8 6 7 (by decide) r14 r48 (G.rsymm _ _ r68) w6.1 (G.rsymm _ _ r17))
                            · exact Or.inr (cyc8 0 1 8 4 6 5 2 3 (by decide) w0.2 b18 (G.bsymm _ _ b48) b46 (G.bsymm _ _ b56) (G.bsymm _ _ b25) w2.2 (G.bsymm _ _ b03))
                          · exact Or.inr (cyc8 0 1 8 6 4 5 2 3 (by decide) w0.2 b18 (G.bsymm _ _ b68) (G.bsymm _ _ b46) w4.2 (G.bsymm _ _ b25) w2.2 (G.bsymm _ _ b03))
                    · exact Or.inr (cyc8 0 1 6 7 4 5 2 3 (by decide) w0.2 b16 w6.2 (G.bsymm _ _ b47) w4.2 (G.bsymm _ _ b25) w2.2 (G.bsymm _ _ b03))
                · rcases G.cover 2 7 (by decide) (by decide) (by decide) with r27|b27
                  · rcases G.cover 3 5 (by decide) (by decide) (by decide) with r35|b35
                    · exact Or.inl (cyc5 1 5 3 2 7 (by decide) r15 (G.rsymm _ _ r35) (G.rsymm _ _ w2.1) r27 (G.rsymm _ _ r17))
                    · exact Or.inr (cyc8 0 1 4 7 6 5 3 2 (by decide) w0.2 b14 b47 (G.bsymm _ _ w6.2) (G.bsymm _ _ b56) (G.bsymm _ _ b35) (G.bsymm _ _ w2.2) (G.bsymm _ _ b02))
                  · exact Or.inr (cyc8 0 1 4 5 6 7 2 3 (by decide) w0.2 b14 w4.2 b56 w6.2 (G.bsymm _ _ b27) w2.2 (G.bsymm _ _ b03))
          · rcases G.cover 2 5 (by decide) (by decide) (by decide) with r25|b25
            · rcases G.cover 3 5 (by decide) (by decide) (by decide) with r35|b35
              · rcases G.cover 4 7 (by decide) (by decide) (by decide) with r47|b47
                · rcases G.cover 2 7 (by decide) (by decide) (by decide) with r27|b27
                  · exact Or.inl (cyc5 2 3 5 4 7 (by decide) w2.1 r35 (G.rsymm _ _ w4.1) r47 (G.rsymm _ _ r27))
                  · rcases G.cover 3 7 (by decide) (by decide) (by decide) with r37|b37
                    · exact Or.inl (cyc5 2 3 7 4 5 (by decide) w2.1 r37 (G.rsymm _ _ r47) w4.1 (G.rsymm _ _ r25))
                    · rcases G.cover 1 6 (by decide) (by decide) (by decide) with r16|b16
                      · exact Or.inl (cyc5 1 5 4 7 6 (by decide) r15 (G.rsymm _ _ w4.1) r47 (G.rsymm _ _ w6.1) (G.rsymm _ _ r16))
                      · rcases G.cover 0 5 (by decide) (by decide) (by decide) with r05|b05
                        · rcases G.cover 5 7 (by decide) (by decide) (by decide) with r57|b57
                          · rcases G.cover 2 6 (by decide) (by decide) (by decide) with r26|b26
                            · exact Or.inl (cyc5 2 3 5 7 6 (by decide) w2.1 r35 r57 (G.rsymm _ _ w6.1) (G.rsymm _ _ r26))
                            · rcases G.cover 3 6 (by decide) (by decide) (by decide) with r36|b36
                              · exact Or.inl (cyc5 2 3 6 7 5 (by decide) w2.1 r36 w6.1 (G.rsymm _ _ r57) (G.rsymm _ _ r25))
                              · rcases G.cover 0 6 (by decide) (by decide) (by decide) with r06|b06
                                · exact Or.inl (cyc5 0 1 5 7 6 (by decide) w0.1 r15 r57 (G.rsymm _ _ w6.1) (G.rsymm _ _ r06))
                                · rcases G.cover 1 4 (by decide) (by decide) (by decide) with r14|b14
                                  · exact Or.inl (cyc5 0 1 4 7 5 (by decide) w0.1 r14 r47 (G.rsymm _ _ r57) (G.rsymm _ _ r05))
                                  · rcases G.cover 5 6 (by decide) (by decide) (by decide) with r56|b56
                                    · rcases G.cover 5 8 (by decide) (by decide) (by decide) with r58|b58
                                      · rcases G.cover 4 8 (by decide) (by decide) (by decide) with r48|b48
                                        · exact Or.inl (cyc5 4 7 6 5 8 (by decide) r47 (G.rsymm _ _ w6.1) (G.rsymm _ _ r56) r58 (G.rsymm _ _ r48))
                                        · rcases G.cover 2 8 (by decide) (by decide) (by decide) with r28|b28
                                          · rcases G.cover 3 8 (by decide) (by decide) (by decide) with r38|b38
                                            · rcases G.cover 7 8 (by decide) (by decide) (by decide) with r78|b78
                                              · exact Or.inl (cyc5 2 3 5 7 8 (by decide) w2.1 r35 r57 r78 (G.rsymm _ _ r28))
                                              · exact Or.inr (cyc8 0 1 4 8 7 6 2 3 (by decide) w0.2 b14 b48 (G.bsymm _ _ b78) (G.bsymm _ _ w6.2) (G.bsymm _ _ b26) w2.2 (G.bsymm _ _ b03))
                                            · exact Or.inr (cyc8 0 1 4 8 3 2 7 6 (by decide) w0.2 b14 b48 (G.bsymm _ _ b38) (G.bsymm _ _ w2.2) b27 (G.bsymm _ _ w6.2) (G.bsymm _ _ b06))
                                          · exact Or.inr (cyc8 0 1 4 8 2 3 7 6 (by decide) w0.2 b14 b48 (G.bsymm _ _ b28) w2.2 b37 (G.bsymm _ _ w6.2) (G.bsymm _ _ b06))
                                      · rcases G.cover 7 8 (by decide) (by decide) (by decide) with r78|b78
                                        · rcases G.cover 2 8 (by decide) (by decide) (by decide) with r28|b28
                                          · exact Or.inl (cyc5 2 3 5 7 8 (by decide) w2.1 r35 r57 r78 (G.rsymm _ _ r28))
                                          · exact Or.inr (cyc8 0 1 4 5 8 2 3 6 (by decide) w0.2 b14 w4.2 b58 (G.bsymm _ _ b28) w2.2 b36 (G.bsymm _ _ b06))
                                        · exact Or.inr (cyc8 0 1 4 5 8 7 2 3 (by decide) w0.2 b14 w4.2 b58 (G.bsymm _ _ b78) (G.bsymm _ _ b27) w2.2 (G.bsymm _ _ b03))
                                    · exact Or.inr (cyc8 0 1 4 5 6 7 2 3 (by decide) w0.2 b14 w4.2 b56 w6.2 (G.bsymm _ _ b27) w2.2 (G.bsymm _ _ b03))
                          · exact Or.inr (cyc8 0 1 6 4 5 7 2 3 (by decide) w0.2 b16 (G.bsymm _ _ b46) w4.2 b57 (G.bsymm _ _ b27) w2.2 (G.bsymm _ _ b03))
                        · exact Or.inr (cyc8 0 2 3 7 1 6 4 5 (by decide) b02 w2.2 b37 (G.bsymm _ _ b17) b16 (G.bsymm _ _ b46) w4.2 (G.bsymm _ _ b05))
                · rcases G.cover 2 8 (by decide) (by decide) (by decide) with r28|b28
                  · rcases G.cover 4 8 (by decide) (by decide) (by decide) with r48|b48
                    · exact Or.inl (cyc5 2 3 5 4 8 (by decide) w2.1 r35 (G.rsymm _ _ w4.1) r48 (G.rsymm _ _ r28))
                    · rcases G.cover 3 8 (by decide) (by decide) (by decide) with r38|b38
                      · rcases G.cover 1 8 (by decide) (by decide) (by decide) with r18|b18
                        · exact Or.inl (cyc5 1 5 2 3 8 (by decide) r15 (G.rsymm _ _ r25) w2.1 r38 (G.rsymm _ _ r18))
                        · rcases G.cover 0 8 (by decide) (by decide) (by decide) with r08|b08
                          · exact Or.inl (cyc5 0 1 5 2 8 (by decide) w0.1 r15 (G.rsymm _ _ r25) r28 (G.rsymm _ _ r08))
                          · rcases G.cover 2 6 (by decide) (by decide) (by decide) with r26|b26
                            · rcases G.cover 3 6 (by decide) (by decide) (by decide) with r36|b36
                              · rcases G.cover 1 2 (by decide) (by decide) (by decide) with r12|b12
                                · exact Or.inl (cyc5 1 2 6 3 5 (by decide) r12 r26 (G.rsymm _ _ r36) r35 (G.rsymm _ _ r15))
                                · exact Or.inr (cyc8 0 3 2 1 7 6 4 8 (by decide) b03 (G.bsymm _ _ w2.2) (G.bsymm _ _ b12) b17 (G.bsymm _ _ w6.2) (G.bsymm _ _ b46) b48 (G.bsymm _ _ b08))
                              · exact Or.inr (cyc8 0 1 8 4 7 6 3 2 (by decide) w0.2 b18 (G.bsymm _ _ b48) b47 (G.bsymm _ _ w6.2) (G.bsymm _ _ b36) (G.bsymm _ _ w2.2) (G.bsymm _ _ b02))
                            · exact Or.inr (cyc8 0 1 8 4 7 6 2 3 (by decide) w0.2 b18 (G.bsymm _ _ b48) b47 (G.bsymm _ _ w6.2) (G.bsymm _ _ b26) w2.2 (G.bsymm _ _ b03))
                      · exact Or.inr (cyc8 0 1 7 6 4 8 3 2 (by decide) w0.2 b17 (G.bsymm _ _ w6.2) (G.bsymm _ _ b46) b48 (G.bsymm _ _ b38) (G.bsymm _ _ w2.2) (G.bsymm _ _ b02))
                  · rcases G.cover 5 8 (by decide) (by decide) (by decide) with r58|b58
                    · rcases G.cover 6 8 (by decide) (by decide) (by decide) with r68|b68
                      · rcases G.cover 3 6 (by decide) (by decide) (by decide) with r36|b36
                        · exact Or.inl (cyc5 2 3 6 8 5 (by decide) w2.1 r36 r68 (G.rsymm _ _ r58) (G.rsymm _ _ r25))
                        · rcases G.cover 4 8 (by decide) (by decide) (by decide) with r48|b48
                          · rcases G.cover 2 6 (by decide) (by decide) (by decide) with r26|b26
                            · exact Or.inl (cyc5 2 3 5 8 6 (by decide) w2.1 r35 r58 (G.rsymm _ _ r68) (G.rsymm _ _ r26))
                            · rcases G.cover 3 8 (by decide) (by decide) (by decide) with r38|b38
                              · exact Or.inl (cyc5 2 3 8 4 5 (by decide) w2.1 r38 (G.rsymm _ _ r48) w4.1 (G.rsymm _ _ r25))
                              · exact Or.inr (cyc8 0 1 7 4 6 2 8 3 (by decide) w0.2 b17 (G.bsymm _ _ b47) b46 (G.bsymm _ _ b26) b28 (G.bsymm _ _ b38) (G.bsymm _ _ b03))
                          · exact Or.inr (cyc8 0 1 7 6 4 8 2 3 (by decide) w0.2 b17 (G.bsymm _ _ w6.2) (G.bsymm _ _ b46) b48 (G.bsymm _ _ b28) w2.2 (G.bsymm _ _ b03))
                      · exact Or.inr (cyc8 0 1 7 4 6 8 2 3 (by decide) w0.2 b17 (G.bsymm _ _ b47) b46 b68 (G.bsymm _ _ b28) w2.2 (G.bsymm _ _ b03))
                    · exact Or.inr (cyc8 0 1 7 4 5 8 2 3 (by decide) w0.2 b17 (G.bsymm _ _ b47) w4.2 b58 (G.bsymm _ _ b28) w2.2 (G.bsymm _ _ b03))
              · exact Or.inr (cyc8 0 1 7 6 4 5 3 2 (by decide) w0.2 b17 (G.bsymm _ _ w6.2) (G.bsymm _ _ b46) w4.2 (G.bsymm _ _ b35) (G.bsymm _ _ w2.2) (G.bsymm _ _ b02))
            · exact Or.inr (cyc8 0 1 7 6 4 5 2 3 (by decide) w0.2 b17 (G.bsymm _ _ w6.2) (G.bsymm _ _ b46) w4.2 (G.bsymm _ _ b25) w2.2 (G.bsymm _ _ b03))
      · rcases G.cover 3 7 (by decide) (by decide) (by decide) with r37|b37
        · rcases G.cover 1 2 (by decide) (by decide) (by decide) with r12|b12
          · rcases G.cover 0 7 (by decide) (by decide) (by decide) with r07|b07
            · exact Or.inl (cyc5 0 1 2 3 7 (by decide) w0.1 r12 w2.1 r37 (G.rsymm _ _ r07))
            · rcases G.cover 1 3 (by decide) (by decide) (by decide) with r13|b13
              · rcases G.cover 0 6 (by decide) (by decide) (by decide) with r06|b06
                · exact Or.inl (cyc5 0 1 3 7 6 (by decide) w0.1 r13 r37 (G.rsymm _ _ w6.1) (G.rsymm _ _ r06))
                · rcases G.cover 1 6 (by decide) (by decide) (by decide) with r16|b16
                  · exact Or.inl (cyc5 1 2 3 7 6 (by decide) r12 w2.1 r37 (G.rsymm _ _ w6.1) (G.rsymm _ _ r16))
                  · rcases G.cover 3 4 (by decide) (by decide) (by decide) with r34|b34
                    · rcases G.cover 2 5 (by decide) (by decide) (by decide) with r25|b25
                      · exact Or.inl (cyc5 1 2 5 4 3 (by decide) r12 r25 (G.rsymm _ _ w4.1) (G.rsymm _ _ r34) (G.rsymm _ _ r13))
                      · rcases G.cover 0 4 (by decide) (by decide) (by decide) with r04|b04
                        · exact Or.inl (cyc5 0 1 2 3 4 (by decide) w0.1 r12 w2.1 r34 (G.rsymm _ _ r04))
                        · rcases G.cover 2 6 (by decide) (by decide) (by decide) with r26|b26
                          · exact Or.inl (cyc5 1 2 6 7 3 (by decide) r12 r26 w6.1 (G.rsymm _ _ r37) (G.rsymm _ _ r13))
                          · rcases G.cover 3 8 (by decide) (by decide) (by decide) with r38|b38
                            · rcases G.cover 0 8 (by decide) (by decide) (by decide) with r08|b08
                              · exact Or.inl (cyc5 0 1 2 3 8 (by decide) w0.1 r12 w2.1 r38 (G.rsymm _ _ r08))
                              · rcases G.cover 7 8 (by decide) (by decide) (by decide) with r78|b78
                                · rcases G.cover 1 8 (by decide) (by decide) (by decide) with r18|b18
                                  · exact Or.inl (cyc5 1 2 3 7 8 (by decide) r12 w2.1 r37 r78 (G.rsymm _ _ r18))
                                  · rcases G.cover 2 7 (by decide) (by decide) (by decide) with r27|b27
                                    · exact Or.inl (cyc5 1 2 7 8 3 (by decide) r12 r27 r78 (G.rsymm _ _ r38) (G.rsymm _ _ r13))
                                    · exact Or.inr (cyc8 0 2 7 6 4 5 1 8 (by decide) b02 b27 (G.bsymm _ _ w6.2) (G.bsymm _ _ b46) w4.2 (G.bsymm _ _ b15) b18 (G.bsymm _ _ b08))
                                · rcases G.cover 1 8 (by decide) (by decide) (by decide) with r18|b18
                                  · rcases G.cover 4 8 (by decide) (by decide) (by decide) with r48|b48
                                    · exact Or.inl (cyc5 1 2 3 4 8 (by decide) r12 w2.1 r34 r48 (G.rsymm _ _ r18))
                                    · exact Or.inr (cyc8 0 1 5 4 8 7 6 2 (by decide) w0.2 b15 (G.bsymm _ _ w4.2) b48 (G.bsymm _ _ b78) (G.bsymm _ _ w6.2) (G.bsymm _ _ b26) (G.bsymm _ _ b02))
                                  · exact Or.inr (cyc8 0 1 8 7 6 2 5 4 (by decide) w0.2 b18 (G.bsymm _ _ b78) (G.bsymm _ _ w6.2) (G.bsymm _ _ b26) b25 (G.bsymm _ _ w4.2) (G.bsymm _ _ b04))
                            · rcases G.cover 5 8 (by decide) (by decide) (by decide) with r58|b58
                              · rcases G.cover 7 8 (by decide) (by decide) (by decide) with r78|b78
                                · exact Or.inl (cyc5 3 4 5 8 7 (by decide) r34 w4.1 r58 (G.rsymm _ _ r78) (G.rsymm _ _ r37))
                                · exact Or.inr (cyc8 0 1 5 2 3 8 7 6 (by decide) w0.2 b15 (G.bsymm _ _ b25) w2.2 b38 (G.bsymm _ _ b78) (G.bsymm _ _ w6.2) (G.bsymm _ _ b06))
                              · exact Or.inr (cyc8 0 1 5 8 3 2 6 7 (by decide) w0.2 b15 b58 (G.bsymm _ _ b38) (G.bsymm _ _ w2.2) b26 w6.2 (G.bsymm _ _ b07))
                    · exact Or.inr (cyc8 0 2 3 4 5 1 6 7 (by decide) b02 w2.2 b34 w4.2 (G.bsymm _ _ b15) b16 w6.2 (G.bsymm _ _ b07))
              · exact Or.inr (cyc8 0 2 3 1 5 4 6 7 (by decide) b02 w2.2 (G.bsymm _ _ b13) b15 (G.bsymm _ _ w4.2) b46 w6.2 (G.bsymm _ _ b07))
          · rcases G.cover 7 8 (by decide) (by decide) (by decide) with r78|b78
            · rcases G.cover 0 7 (by decide) (by decide) (by decide) with r07|b07
              · rcases G.cover 1 3 (by decide) (by decide) (by decide) with r13|b13
                · rcases G.cover 0 8 (by decide) (by decide) (by decide) with r08|b08
                  · exact Or.inl (cyc5 0 1 3 7 8 (by decide) w0.1 r13 r37 r78 (G.rsymm _ _ r08))
                  · rcases G.cover 3 6 (by decide) (by decide) (by decide) with r36|b36
                    · exact Or.inl (cyc5 0 1 3 6 7 (by decide) w0.1 r13 r36 w6.1 (G.rsymm _ _ r07))
                    · rcases G.cover 3 8 (by decide) (by decide) (by decide) with r38|b38
                      · exact Or.inl (cyc5 0 1 3 8 7 (by decide) w0.1 r13 r38 (G.rsymm _ _ r78) (G.rsymm _ _ r07))
                      · exact Or.inr (cyc8 0 2 1 5 4 6 3 8 (by decide) b02 (G.bsymm _ _ b12) b15 (G.bsymm _ _ w4.2) b46 (G.bsymm _ _ b36) b38 (G.bsymm _ _ b08))
                · rcases G.cover 0 3 (by decide) (by decide) (by decide) with r03|b03
                  · rcases G.cover 2 8 (by decide) (by decide) (by decide) with r28|b28
                    · exact Or.inl (cyc5 0 3 2 8 7 (by decide) r03 (G.rsymm _ _ w2.1) r28 (G.rsymm _ _ r78) (G.rsymm _ _ r07))
                    · rcases G.cover 1 6 (by decide) (by decide) (by decide) with r16|b16
                      · exact Or.inl (cyc5 0 1 6 7 3 (by decide) w0.1 r16 w6.1 (G.rsymm _ _ r37) (G.rsymm _ _ r03))
                      · rcases G.cover 1 8 (by decide) (by decide) (by decide) with r18|b18
                        · exact Or.inl (cyc5 0 1 8 7 3 (by decide) w0.1 r18 (G.rsymm _ _ r78) (G.rsymm _ _ r37) (G.rsymm _ _ r03))
                        · rcases G.cover 2 6 (by decide) (by decide) (by decide) with r26|b26
                          · exact Or.inl (cyc5 0 3 2 6 7 (by decide) r03 (G.rsymm _ _ w2.1) r26 w6.1 (G.rsymm _ _ r07))
                          · rcases G.cover 4 7 (by decide) (by decide) (by decide) with r47|b47
                            · rcases G.cover 0 5 (by decide) (by decide) (by decide) with r05|b05
                              · exact Or.inl (cyc5 0 3 7 4 5 (by decide) r03 r37 (G.rsymm _ _ r47) w4.1 (G.rsymm _ _ r05))
                              · rcases G.cover 3 8 (by decide) (by decide) (by decide) with r38|b38
                                · rcases G.cover 6 8 (by decide) (by decide) (by decide) with r68|b68
                                  · exact Or.inl (cyc5 0 3 8 6 7 (by decide) r03 r38 (G.rsymm _ _ r68) w6.1 (G.rsymm _ _ r07))
                                  · exact Or.inr (cyc8 0 1 3 2 8 6 4 5 (by decide) w0.2 b13 (G.bsymm _ _ w2.2) b28 (G.bsymm _ _ b68) (G.bsymm _ _ b46) w4.2 (G.bsymm _ _ b05))
                                · exact Or.inr (cyc8 0 1 8 3 2 6 4 5 (by decide) w0.2 b18 (G.bsymm _ _ b38) (G.bsymm _ _ w2.2) b26 (G.bsymm _ _ b46) w4.2 (G.bsymm _ _ b05))
                            · rcases G.cover 0 5 (by decide) (by decide) (by decide) with r05|b05
                              · rcases G.cover 5 8 (by decide) (by decide) (by decide) with r58|b58
                                · exact Or.inl (cyc5 0 3 7 8 5 (by decide) r03 r37 r78 (G.rsymm _ _ r58) (G.rsymm _ _ r05))
                                · exact Or.inr (cyc8 0 1 6 7 4 5 8 2 (by decide) w0.2 b16 w6.2 (G.bsymm _ _ b47) w4.2 b58 (G.bsymm _ _ b28) (G.bsymm _ _ b02))
                              · exact Or.inr (cyc8 0 1 3 2 6 7 4 5 (by decide) w0.2 b13 (G.bsymm _ _ w2.2) b26 w6.2 (G.bsymm _ _ b47) w4.2 (G.bsymm _ _ b05))
                  · rcases G.cover 2 7 (by decide) (by decide) (by decide) with r27|b27
                    · rcases G.cover 6 8 (by decide) (by decide) (by decide) with r68|b68
                      · rcases G.cover 2 6 (by decide) (by decide) (by decide) with r26|b26
                        · exact Or.inl (cyc5 2 3 7 8 6 (by decide) w2.1 r37 r78 (G.rsymm _ _ r68) (G.rsymm _ _ r26))
                        · rcases G.cover 4 7 (by decide) (by decide) (by decide) with r47|b47
                          · rcases G.cover 5 8 (by decide) (by decide) (by decide) with r58|b58
                            · exact Or.inl (cyc5 4 5 8 6 7 (by decide) w4.1 r58 (G.rsymm _ _ r68) w6.1 (G.rsymm _ _ r47))
                            · rcases G.cover 3 8 (by decide) (by decide) (by decide) with r38|b38
                              · exact Or.inl (cyc5 2 3 8 6 7 (by decide) w2.1 r38 (G.rsymm _ _ r68) w6.1 (G.rsymm _ _ r27))
                              · exact Or.inr (cyc8 0 1 2 6 4 5 8 3 (by decide) w0.2 b12 b26 (G.bsymm _ _ b46) w4.2 b58 (G.bsymm _ _ b38) (G.bsymm _ _ b03))
                          · exact Or.inr (cyc8 0 1 5 4 7 6 2 3 (by decide) w0.2 b15 (G.bsymm _ _ w4.2) b47 (G.bsymm _ _ w6.2) (G.bsymm _ _ b26) w2.2 (G.bsymm _ _ b03))
                      · rcases G.cover 2 8 (by decide) (by decide) (by decide) with r28|b28
                        · rcases G.cover 0 8 (by decide) (by decide) (by decide) with r08|b08
                          · exact Or.inl (cyc5 0 7 3 2 8 (by decide) r07 (G.rsymm _ _ r37) (G.rsymm _ _ w2.1) r28 (G.rsymm _ _ r08))
                          · exact Or.inr (cyc8 0 2 3 1 5 4 6 8 (by decide) b02 w2.2 (G.bsymm _ _ b13) b15 (G.bsymm _ _ w4.2) b46 b68 (G.bsymm _ _ b08))
                        · exact Or.inr (cyc8 0 1 5 4 6 8 2 3 (by decide) w0.2 b15 (G.bsymm _ _ w4.2) b46 b68 (G.bsymm _ _ b28) w2.2 (G.bsymm _ _ b03))
                    · exact Or.inr (cyc8 0 1 5 4 6 7 2 3 (by decide) w0.2 b15 (G.bsymm _ _ w4.2) b46 w6.2 (G.bsymm _ _ b27) w2.2 (G.bsymm _ _ b03))
              · rcases G.cover 3 5 (by decide) (by decide) (by decide) with r35|b35
                · rcases G.cover 4 8 (by decide) (by decide) (by decide) with r48|b48
                  · exact Or.inl (cyc5 3 5 4 8 7 (by decide) r35 (G.rsymm _ _ w4.1) r48 (G.rsymm _ _ r78) (G.rsymm _ _ r37))
                  · rcases G.cover 3 8 (by decide) (by decide) (by decide) with r38|b38
                    · rcases G.cover 5 8 (by decide) (by decide) (by decide) with r58|b58
                      · rcases G.cover 5 6 (by decide) (by decide) (by decide) with r56|b56
                        · exact Or.inl (cyc5 3 5 6 7 8 (by decide) r35 r56 w6.1 r78 (G.rsymm _ _ r38))
                        · rcases G.cover 4 7 (by decide) (by decide) (by decide) with r47|b47
                          · exact Or.inl (cyc5 3 5 4 7 8 (by decide) r35 (G.rsymm _ _ w4.1) r47 r78 (G.rsymm _ _ r38))
                          · rcases G.cover 3 6 (by decide) (by decide) (by decide) with r36|b36
                            · exact Or.inl (cyc5 3 5 8 7 6 (by decide) r35 r58 (G.rsymm _ _ r78) (G.rsymm _ _ w6.1) (G.rsymm _ _ r36))
                            · exact Or.inr (cyc8 0 1 5 4 7 6 3 2 (by decide) w0.2 b15 (G.bsymm _ _ w4.2) b47 (G.bsymm _ _ w6.2) (G.bsymm _ _ b36) (G.bsymm _ _ w2.2) (G.bsymm _ _ b02))
                      · exact Or.inr (cyc8 0 2 1 5 8 4 6 7 (by decide) b02 (G.bsymm _ _ b12) b15 b58 (G.bsymm _ _ b48) b46 w6.2 (G.bsymm _ _ b07))
                    · exact Or.inr (cyc8 0 1 2 3 8 4 6 7 (by decide) w0.2 b12 w2.2 b38 (G.bsymm _ _ b48) b46 w6.2 (G.bsymm _ _ b07))
                · exact Or.inr (cyc8 0 1 2 3 5 4 6 7 (by decide) w0.2 b12 w2.2 b35 (G.bsymm _ _ w4.2) b46 w6.2 (G.bsymm _ _ b07))
            · rcases G.cover 3 8 (by decide) (by decide) (by decide) with r38|b38
              · rcases G.cover 0 8 (by decide) (by decide) (by decide) with r08|b08
                · rcases G.cover 2 8 (by decide) (by decide) (by decide) with r28|b28
                  · rcases G.cover 0 7 (by decide) (by decide) (by decide) with r07|b07
                    · exact Or.inl (cyc5 0 7 3 2 8 (by decide) r07 (G.rsymm _ _ r37) (G.rsymm _ _ w2.1) r28 (G.rsymm _ _ r08))
                    · rcases G.cover 6 8 (by decide) (by decide) (by decide) with r68|b68
                      · exact Or.inl (cyc5 2 3 7 6 8 (by decide) w2.1 r37 (G.rsymm _ _ w6.1) r68 (G.rsymm _ _ r28))
                      · exact Or.inr (cyc8 0 2 1 5 4 6 8 7 (by decide) b02 (G.bsymm _ _ b12) b15 (G.bsymm _ _ w4.2) b46 b68 (G.bsymm _ _ b78) (G.bsymm _ _ b07))
                  · exact Or.inr (cyc8 0 1 5 4 6 7 8 2 (by decide) w0.2 b15 (G.bsymm _ _ w4.2) b46 w6.2 b78 (G.bsymm _ _ b28) (G.bsymm _ _ b02))
                · exact Or.inr (cyc8 0 2 1 5 4 6 7 8 (by decide) b02 (G.bsymm _ _ b12) b15 (G.bsymm _ _ w4.2) b46 w6.2 b78 (G.bsymm _ _ b08))
              · exact Or.inr (cyc8 1 2 3 8 7 6 4 5 (by decide) b12 w2.2 b38 (G.bsymm _ _ b78) (G.bsymm _ _ w6.2) (G.bsymm _ _ b46) w4.2 (G.bsymm _ _ b15))
        · exact Or.inr (cyc8 0 1 5 4 6 7 3 2 (by decide) w0.2 b15 (G.bsymm _ _ w4.2) b46 w6.2 (G.bsymm _ _ b37) (G.bsymm _ _ w2.2) (G.bsymm _ _ b02))

/-- Finite base for the five-cycle row. This proof has 400 leaves. -/
theorem seed59 (G : Game 10) : Has 10 5 G.red ∨ Has 10 9 G.blue := by
  have w0 := G.pair (a := 0) (b := 1) (by decide) (by decide) ⟨rfl,by decide⟩
  have w2 := G.pair (a := 2) (b := 3) (by decide) (by decide) ⟨rfl,by decide⟩
  have w4 := G.pair (a := 4) (b := 5) (by decide) (by decide) ⟨rfl,by decide⟩
  have w6 := G.pair (a := 6) (b := 7) (by decide) (by decide) ⟨rfl,by decide⟩
  have w8 := G.pair (a := 8) (b := 9) (by decide) (by decide) ⟨rfl,by decide⟩
  rcases G.cover 0 2 (by decide) (by decide) (by decide) with r02|b02
  · rcases G.cover 1 4 (by decide) (by decide) (by decide) with r14|b14
    · rcases G.cover 2 5 (by decide) (by decide) (by decide) with r25|b25
      · exact Or.inl (cyc5 0 1 4 5 2 (by decide) w0.1 r14 w4.1 (G.rsymm _ _ r25) (G.rsymm _ _ r02))
      · rcases G.cover 3 4 (by decide) (by decide) (by decide) with r34|b34
        · exact Or.inl (cyc5 0 1 4 3 2 (by decide) w0.1 r14 (G.rsymm _ _ r34) (G.rsymm _ _ w2.1) (G.rsymm _ _ r02))
        · rcases G.cover 0 6 (by decide) (by decide) (by decide) with r06|b06
          · rcases G.cover 4 7 (by decide) (by decide) (by decide) with r47|b47
            · exact Or.inl (cyc5 0 1 4 7 6 (by decide) w0.1 r14 r47 (G.rsymm _ _ w6.1) (G.rsymm _ _ r06))
            · rcases G.cover 5 6 (by decide) (by decide) (by decide) with r56|b56
              · exact Or.inl (cyc5 0 1 4 5 6 (by decide) w0.1 r14 w4.1 r56 (G.rsymm _ _ r06))
              · rcases G.cover 3 7 (by decide) (by decide) (by decide) with r37|b37
                · exact Or.inl (cyc5 0 2 3 7 6 (by decide) r02 w2.1 r37 (G.rsymm _ _ w6.1) (G.rsymm _ _ r06))
                · rcases G.cover 0 8 (by decide) (by decide) (by decide) with r08|b08
                  · rcases G.cover 4 9 (by decide) (by decide) (by decide) with r49|b49
                    · exact Or.inl (cyc5 0 1 4 9 8 (by decide) w0.1 r14 r49 (G.rsymm _ _ w8.1) (G.rsymm _ _ r08))
                    · rcases G.cover 1 8 (by decide) (by decide) (by decide) with r18|b18
                      · rcases G.cover 1 3 (by decide) (by decide) (by decide) with r13|b13
                        · exact Or.inl (cyc5 0 2 3 1 8 (by decide) r02 w2.1 (G.rsymm _ _ r13) r18 (G.rsymm _ _ r08))
                        · rcases G.cover 0 9 (by decide) (by decide) (by decide) with r09|b09
                          · rcases G.cover 7 8 (by decide) (by decide) (by decide) with r78|b78
                            · exact Or.inl (cyc5 0 1 8 7 6 (by decide) w0.1 r18 (G.rsymm _ _ r78) (G.rsymm _ _ w6.1) (G.rsymm _ _ r06))
                            · rcases G.cover 1 6 (by decide) (by decide) (by decide) with r16|b16
                              · exact Or.inl (cyc5 0 6 1 8 9 (by decide) r06 (G.rsymm _ _ r16) r18 w8.1 (G.rsymm _ _ r09))
                              · exact Or.inr (cyc9 1 3 2 5 4 9 8 7 6 (by decide) b13 (G.bsymm _ _ w2.2) b25 (G.bsymm _ _ w4.2) b49 (G.bsymm _ _ w8.2) (G.bsymm _ _ b78) (G.bsymm _ _ w6.2) (G.bsymm _ _ b16))
                          · exact Or.inr (cyc9 0 1 3 2 5 6 7 4 9 (by decide) w0.2 b13 (G.bsymm _ _ w2.2) b25 b56 w6.2 (G.bsymm _ _ b47) b49 (G.bsymm _ _ b09))
                      · rcases G.cover 0 5 (by decide) (by decide) (by decide) with r05|b05
                        · rcases G.cover 1 2 (by decide) (by decide) (by decide) with r12|b12
                          · exact Or.inl (cyc5 0 2 1 4 5 (by decide) r02 (G.rsymm _ _ r12) r14 w4.1 (G.rsymm _ _ r05))
                          · exact Or.inr (cyc9 1 2 3 7 6 5 4 9 8 (by decide) b12 w2.2 b37 (G.bsymm _ _ w6.2) (G.bsymm _ _ b56) (G.bsymm _ _ w4.2) b49 (G.bsymm _ _ w8.2) (G.bsymm _ _ b18))
                        · exact Or.inr (cyc9 0 1 8 9 4 3 7 6 5 (by decide) w0.2 b18 w8.2 (G.bsymm _ _ b49) (G.bsymm _ _ b34) b37 (G.bsymm _ _ w6.2) (G.bsymm _ _ b56) (G.bsymm _ _ b05))
                  · rcases G.cover 1 2 (by decide) (by decide) (by decide) with r12|b12
                    · rcases G.cover 1 6 (by decide) (by decide) (by decide) with r16|b16
                      · rcases G.cover 2 7 (by decide) (by decide) (by decide) with r27|b27
                        · exact Or.inl (cyc5 0 1 2 7 6 (by decide) w0.1 r12 r27 (G.rsymm _ _ w6.1) (G.rsymm _ _ r06))
                        · rcases G.cover 1 3 (by decide) (by decide) (by decide) with r13|b13
                          · exact Or.inl (cyc5 0 2 3 1 6 (by decide) r02 w2.1 (G.rsymm _ _ r13) r16 (G.rsymm _ _ r06))
                          · rcases G.cover 6 9 (by decide) (by decide) (by decide) with r69|b69
                            · rcases G.cover 6 8 (by decide) (by decide) (by decide) with r68|b68
                              · rcases G.cover 2 9 (by decide) (by decide) (by decide) with r29|b29
                                · exact Or.inl (cyc5 0 1 2 9 6 (by decide) w0.1 r12 r29 (G.rsymm _ _ r69) (G.rsymm _ _ r06))
                                · exact Or.inr (cyc9 0 1 3 7 4 5 2 9 8 (by decide) w0.2 b13 b37 (G.bsymm _ _ b47) w4.2 (G.bsymm _ _ b25) b29 (G.bsymm _ _ w8.2) (G.bsymm _ _ b08))
                              · exact Or.inr (cyc9 0 1 3 2 5 4 7 6 8 (by decide) w0.2 b13 (G.bsymm _ _ w2.2) b25 (G.bsymm _ _ w4.2) b47 (G.bsymm _ _ w6.2) b68 (G.bsymm _ _ b08))
                            · exact Or.inr (cyc9 0 1 3 7 4 5 6 9 8 (by decide) w0.2 b13 b37 (G.bsymm _ _ b47) w4.2 b56 b69 (G.bsymm _ _ w8.2) (G.bsymm _ _ b08))
                      · rcases G.cover 2 9 (by decide) (by decide) (by decide) with r29|b29
                        · rcases G.cover 2 8 (by decide) (by decide) (by decide) with r28|b28
                          · rcases G.cover 4 9 (by decide) (by decide) (by decide) with r49|b49
                            · exact Or.inl (cyc5 0 1 4 9 2 (by decide) w0.1 r14 r49 (G.rsymm _ _ r29) (G.rsymm _ _ r02))
                            · exact Or.inr (cyc9 0 1 6 5 2 3 4 9 8 (by decide) w0.2 b16 (G.bsymm _ _ b56) (G.bsymm _ _ b25) w2.2 b34 b49 (G.bsymm _ _ w8.2) (G.bsymm _ _ b08))
                          · exact Or.inr (cyc9 0 1 6 5 4 7 3 2 8 (by decide) w0.2 b16 (G.bsymm _ _ b56) (G.bsymm _ _ w4.2) b47 (G.bsymm _ _ b37) (G.bsymm _ _ w2.2) b28 (G.bsymm _ _ b08))
                        · exact Or.inr (cyc9 0 1 6 5 4 3 2 9 8 (by decide) w0.2 b16 (G.bsymm _ _ b56) (G.bsymm _ _ w4.2) (G.bsymm _ _ b34) (G.bsymm _ _ w2.2) b29 (G.bsymm _ _ w8.2) (G.bsymm _ _ b08))
                    · rcases G.cover 6 9 (by decide) (by decide) (by decide) with r69|b69
                      · rcases G.cover 6 8 (by decide) (by decide) (by decide) with r68|b68
                        · rcases G.cover 3 9 (by decide) (by decide) (by decide) with r39|b39
                          · exact Or.inl (cyc5 0 2 3 9 6 (by decide) r02 w2.1 r39 (G.rsymm _ _ r69) (G.rsymm _ _ r06))
                          · exact Or.inr (cyc9 0 1 2 5 4 7 3 9 8 (by decide) w0.2 b12 b25 (G.bsymm _ _ w4.2) b47 (G.bsymm _ _ b37) b39 (G.bsymm _ _ w8.2) (G.bsymm _ _ b08))
                        · exact Or.inr (cyc9 0 1 2 3 7 4 5 6 8 (by decide) w0.2 b12 w2.2 b37 (G.bsymm _ _ b47) w4.2 b56 b68 (G.bsymm _ _ b08))
                      · exact Or.inr (cyc9 0 1 2 3 4 5 6 9 8 (by decide) w0.2 b12 w2.2 b34 w4.2 b56 b69 (G.bsymm _ _ w8.2) (G.bsymm _ _ b08))
          · rcases G.cover 1 8 (by decide) (by decide) (by decide) with r18|b18
            · rcases G.cover 2 9 (by decide) (by decide) (by decide) with r29|b29
              · exact Or.inl (cyc5 0 1 8 9 2 (by decide) w0.1 r18 w8.1 (G.rsymm _ _ r29) (G.rsymm _ _ r02))
              · rcases G.cover 3 8 (by decide) (by decide) (by decide) with r38|b38
                · exact Or.inl (cyc5 0 1 8 3 2 (by decide) w0.1 r18 (G.rsymm _ _ r38) (G.rsymm _ _ w2.1) (G.rsymm _ _ r02))
                · rcases G.cover 1 5 (by decide) (by decide) (by decide) with r15|b15
                  · rcases G.cover 2 4 (by decide) (by decide) (by decide) with r24|b24
                    · exact Or.inl (cyc5 0 1 5 4 2 (by decide) w0.1 r15 (G.rsymm _ _ w4.1) (G.rsymm _ _ r24) (G.rsymm _ _ r02))
                    · rcases G.cover 1 9 (by decide) (by decide) (by decide) with r19|b19
                      · rcases G.cover 5 8 (by decide) (by decide) (by decide) with r58|b58
                        · exact Or.inl (cyc5 1 4 5 8 9 (by decide) r14 w4.1 r58 w8.1 (G.rsymm _ _ r19))
                        · rcases G.cover 1 3 (by decide) (by decide) (by decide) with r13|b13
                          · rcases G.cover 0 9 (by decide) (by decide) (by decide) with r09|b09
                            · exact Or.inl (cyc5 0 2 3 1 9 (by decide) r02 w2.1 (G.rsymm _ _ r13) r19 (G.rsymm _ _ r09))
                            · rcases G.cover 4 7 (by decide) (by decide) (by decide) with r47|b47
                              · rcases G.cover 3 7 (by decide) (by decide) (by decide) with r37|b37
                                · exact Or.inl (cyc5 1 3 7 4 5 (by decide) r13 r37 (G.rsymm _ _ r47) w4.1 (G.rsymm _ _ r15))
                                · exact Or.inr (cyc9 0 6 7 3 2 4 5 8 9 (by decide) b06 w6.2 (G.bsymm _ _ b37) (G.bsymm _ _ w2.2) b24 w4.2 b58 w8.2 (G.bsymm _ _ b09))
                              · exact Or.inr (cyc9 0 6 7 4 5 2 3 8 9 (by decide) b06 w6.2 (G.bsymm _ _ b47) w4.2 (G.bsymm _ _ b25) w2.2 b38 w8.2 (G.bsymm _ _ b09))
                          · rcases G.cover 7 9 (by decide) (by decide) (by decide) with r79|b79
                            · rcases G.cover 4 7 (by decide) (by decide) (by decide) with r47|b47
                              · exact Or.inl (cyc5 1 4 7 9 8 (by decide) r14 r47 r79 (G.rsymm _ _ w8.1) (G.rsymm _ _ r18))
                              · exact Or.inr (cyc9 0 1 3 8 9 2 4 7 6 (by decide) w0.2 b13 b38 w8.2 (G.bsymm _ _ b29) b24 b47 (G.bsymm _ _ w6.2) (G.bsymm _ _ b06))
                            · exact Or.inr (cyc9 0 1 3 2 5 8 9 7 6 (by decide) w0.2 b13 (G.bsymm _ _ w2.2) b25 b58 w8.2 (G.bsymm _ _ b79) (G.bsymm _ _ w6.2) (G.bsymm _ _ b06))
                      · rcases G.cover 5 7 (by decide) (by decide) (by decide) with r57|b57
                        · rcases G.cover 5 6 (by decide) (by decide) (by decide) with r56|b56
                          · rcases G.cover 7 8 (by decide) (by decide) (by decide) with r78|b78
                            · exact Or.inl (cyc5 1 4 5 7 8 (by decide) r14 w4.1 r57 r78 (G.rsymm _ _ r18))
                            · exact Or.inr (cyc9 0 1 9 2 4 3 8 7 6 (by decide) w0.2 b19 (G.bsymm _ _ b29) b24 (G.bsymm _ _ b34) b38 (G.bsymm _ _ b78) (G.bsymm _ _ w6.2) (G.bsymm _ _ b06))
                          · exact Or.inr (cyc9 0 1 9 8 3 2 4 5 6 (by decide) w0.2 b19 (G.bsymm _ _ w8.2) (G.bsymm _ _ b38) (G.bsymm _ _ w2.2) b24 w4.2 b56 (G.bsymm _ _ b06))
                        · exact Or.inr (cyc9 0 1 9 2 3 4 5 7 6 (by decide) w0.2 b19 (G.bsymm _ _ b29) w2.2 b34 w4.2 b57 (G.bsymm _ _ w6.2) (G.bsymm _ _ b06))
                  · rcases G.cover 7 9 (by decide) (by decide) (by decide) with r79|b79
                    · rcases G.cover 4 7 (by decide) (by decide) (by decide) with r47|b47
                      · exact Or.inl (cyc5 1 4 7 9 8 (by decide) r14 r47 r79 (G.rsymm _ _ w8.1) (G.rsymm _ _ r18))
                      · rcases G.cover 0 9 (by decide) (by decide) (by decide) with r09|b09
                        · rcases G.cover 5 9 (by decide) (by decide) (by decide) with r59|b59
                          · exact Or.inl (cyc5 0 1 4 5 9 (by decide) w0.1 r14 w4.1 r59 (G.rsymm _ _ r09))
                          · exact Or.inr (cyc9 0 1 5 9 2 3 4 7 6 (by decide) w0.2 b15 b59 (G.bsymm _ _ b29) w2.2 b34 b47 (G.bsymm _ _ w6.2) (G.bsymm _ _ b06))
                        · exact Or.inr (cyc9 0 6 7 4 5 2 3 8 9 (by decide) b06 w6.2 (G.bsymm _ _ b47) w4.2 (G.bsymm _ _ b25) w2.2 b38 w8.2 (G.bsymm _ _ b09))
                    · exact Or.inr (cyc9 0 1 5 2 3 8 9 7 6 (by decide) w0.2 b15 (G.bsymm _ _ b25) w2.2 b38 w8.2 (G.bsymm _ _ b79) (G.bsymm _ _ w6.2) (G.bsymm _ _ b06))
            · rcases G.cover 2 7 (by decide) (by decide) (by decide) with r27|b27
              · rcases G.cover 4 7 (by decide) (by decide) (by decide) with r47|b47
                · exact Or.inl (cyc5 0 1 4 7 2 (by decide) w0.1 r14 r47 (G.rsymm _ _ r27) (G.rsymm _ _ r02))
                · rcases G.cover 2 9 (by decide) (by decide) (by decide) with r29|b29
                  · rcases G.cover 4 9 (by decide) (by decide) (by decide) with r49|b49
                    · exact Or.inl (cyc5 0 1 4 9 2 (by decide) w0.1 r14 r49 (G.rsymm _ _ r29) (G.rsymm _ _ r02))
                    · rcases G.cover 5 8 (by decide) (by decide) (by decide) with r58|b58
                      · rcases G.cover 5 7 (by decide) (by decide) (by decide) with r57|b57
                        · exact Or.inl (cyc5 2 7 5 8 9 (by decide) r27 (G.rsymm _ _ r57) r58 w8.1 (G.rsymm _ _ r29))
                        · rcases G.cover 3 9 (by decide) (by decide) (by decide) with r39|b39
                          · rcases G.cover 1 9 (by decide) (by decide) (by decide) with r19|b19
                            · exact Or.inl (cyc5 0 1 9 3 2 (by decide) w0.1 r19 (G.rsymm _ _ r39) (G.rsymm _ _ w2.1) (G.rsymm _ _ r02))
                            · exact Or.inr (cyc9 0 1 9 4 3 2 5 7 6 (by decide) w0.2 b19 (G.bsymm _ _ b49) (G.bsymm _ _ b34) (G.bsymm _ _ w2.2) b25 b57 (G.bsymm _ _ w6.2) (G.bsymm _ _ b06))
                          · exact Or.inr (cyc9 0 1 8 9 3 2 5 7 6 (by decide) w0.2 b18 w8.2 (G.bsymm _ _ b39) (G.bsymm _ _ w2.2) b25 b57 (G.bsymm _ _ w6.2) (G.bsymm _ _ b06))
                      · exact Or.inr (cyc9 0 1 8 5 2 3 4 7 6 (by decide) w0.2 b18 (G.bsymm _ _ b58) (G.bsymm _ _ b25) w2.2 b34 b47 (G.bsymm _ _ w6.2) (G.bsymm _ _ b06))
                  · exact Or.inr (cyc9 0 1 8 9 2 3 4 7 6 (by decide) w0.2 b18 w8.2 (G.bsymm _ _ b29) w2.2 b34 b47 (G.bsymm _ _ w6.2) (G.bsymm _ _ b06))
              · rcases G.cover 4 9 (by decide) (by decide) (by decide) with r49|b49
                · rcases G.cover 2 9 (by decide) (by decide) (by decide) with r29|b29
                  · exact Or.inl (cyc5 0 1 4 9 2 (by decide) w0.1 r14 r49 (G.rsymm _ _ r29) (G.rsymm _ _ r02))
                  · rcases G.cover 4 7 (by decide) (by decide) (by decide) with r47|b47
                    · rcases G.cover 3 6 (by decide) (by decide) (by decide) with r36|b36
                      · rcases G.cover 3 9 (by decide) (by decide) (by decide) with r39|b39
                        · exact Or.inl (cyc5 3 6 7 4 9 (by decide) r36 w6.1 (G.rsymm _ _ r47) r49 (G.rsymm _ _ r39))
                        · rcases G.cover 5 7 (by decide) (by decide) (by decide) with r57|b57
                          · rcases G.cover 0 7 (by decide) (by decide) (by decide) with r07|b07
                            · exact Or.inl (cyc5 0 1 4 5 7 (by decide) w0.1 r14 w4.1 r57 (G.rsymm _ _ r07))
                            · exact Or.inr (cyc9 0 1 8 9 3 4 5 2 7 (by decide) w0.2 b18 w8.2 (G.bsymm _ _ b39) b34 w4.2 (G.bsymm _ _ b25) b27 (G.bsymm _ _ b07))
                          · exact Or.inr (cyc9 0 1 8 9 3 2 5 7 6 (by decide) w0.2 b18 w8.2 (G.bsymm _ _ b39) (G.bsymm _ _ w2.2) b25 b57 (G.bsymm _ _ w6.2) (G.bsymm _ _ b06))
                      · exact Or.inr (cyc9 0 1 8 9 2 5 4 3 6 (by decide) w0.2 b18 w8.2 (G.bsymm _ _ b29) b25 (G.bsymm _ _ w4.2) (G.bsymm _ _ b34) b36 (G.bsymm _ _ b06))
                    · exact Or.inr (cyc9 0 1 8 9 2 3 4 7 6 (by decide) w0.2 b18 w8.2 (G.bsymm _ _ b29) w2.2 b34 b47 (G.bsymm _ _ w6.2) (G.bsymm _ _ b06))
                · exact Or.inr (cyc9 0 1 8 9 4 3 2 7 6 (by decide) w0.2 b18 w8.2 (G.bsymm _ _ b49) (G.bsymm _ _ b34) (G.bsymm _ _ w2.2) b27 (G.bsymm _ _ w6.2) (G.bsymm _ _ b06))
    · rcases G.cover 3 6 (by decide) (by decide) (by decide) with r36|b36
      · rcases G.cover 0 7 (by decide) (by decide) (by decide) with r07|b07
        · exact Or.inl (cyc5 0 2 3 6 7 (by decide) r02 w2.1 r36 w6.1 (G.rsymm _ _ r07))
        · rcases G.cover 1 6 (by decide) (by decide) (by decide) with r16|b16
          · exact Or.inl (cyc5 0 1 6 3 2 (by decide) w0.1 r16 (G.rsymm _ _ r36) (G.rsymm _ _ w2.1) (G.rsymm _ _ r02))
          · rcases G.cover 3 8 (by decide) (by decide) (by decide) with r38|b38
            · rcases G.cover 0 9 (by decide) (by decide) (by decide) with r09|b09
              · exact Or.inl (cyc5 0 2 3 8 9 (by decide) r02 w2.1 r38 w8.1 (G.rsymm _ _ r09))
              · rcases G.cover 1 8 (by decide) (by decide) (by decide) with r18|b18
                · exact Or.inl (cyc5 0 1 8 3 2 (by decide) w0.1 r18 (G.rsymm _ _ r38) (G.rsymm _ _ w2.1) (G.rsymm _ _ r02))
                · rcases G.cover 7 9 (by decide) (by decide) (by decide) with r79|b79
                  · exact Or.inl (cyc5 3 6 7 9 8 (by decide) r36 w6.1 r79 (G.rsymm _ _ w8.1) (G.rsymm _ _ r38))
                  · rcases G.cover 3 5 (by decide) (by decide) (by decide) with r35|b35
                    · rcases G.cover 2 5 (by decide) (by decide) (by decide) with r25|b25
                      · rcases G.cover 0 6 (by decide) (by decide) (by decide) with r06|b06
                        · exact Or.inl (cyc5 0 2 5 3 6 (by decide) r02 r25 (G.rsymm _ _ r35) r36 (G.rsymm _ _ r06))
                        · rcases G.cover 3 4 (by decide) (by decide) (by decide) with r34|b34
                          · rcases G.cover 5 9 (by decide) (by decide) (by decide) with r59|b59
                            · exact Or.inl (cyc5 2 3 8 9 5 (by decide) w2.1 r38 w8.1 (G.rsymm _ _ r59) (G.rsymm _ _ r25))
                            · rcases G.cover 2 8 (by decide) (by decide) (by decide) with r28|b28
                              · exact Or.inl (cyc5 2 5 4 3 8 (by decide) r25 (G.rsymm _ _ w4.1) (G.rsymm _ _ r34) r38 (G.rsymm _ _ r28))
                              · rcases G.cover 3 7 (by decide) (by decide) (by decide) with r37|b37
                                · rcases G.cover 2 4 (by decide) (by decide) (by decide) with r24|b24
                                  · rcases G.cover 2 6 (by decide) (by decide) (by decide) with r26|b26
                                    · exact Or.inl (cyc5 2 4 3 7 6 (by decide) r24 (G.rsymm _ _ r34) r37 (G.rsymm _ _ w6.1) (G.rsymm _ _ r26))
                                    · exact Or.inr (cyc9 0 1 4 5 9 8 2 6 7 (by decide) w0.2 b14 w4.2 b59 (G.bsymm _ _ w8.2) (G.bsymm _ _ b28) b26 w6.2 (G.bsymm _ _ b07))
                                  · exact Or.inr (cyc9 0 1 8 2 4 5 9 7 6 (by decide) w0.2 b18 (G.bsymm _ _ b28) b24 w4.2 b59 (G.bsymm _ _ b79) (G.bsymm _ _ w6.2) (G.bsymm _ _ b06))
                                · exact Or.inr (cyc9 0 1 4 5 9 8 2 3 7 (by decide) w0.2 b14 w4.2 b59 (G.bsymm _ _ w8.2) (G.bsymm _ _ b28) w2.2 b37 (G.bsymm _ _ b07))
                          · rcases G.cover 2 8 (by decide) (by decide) (by decide) with r28|b28
                            · rcases G.cover 2 6 (by decide) (by decide) (by decide) with r26|b26
                              · rcases G.cover 2 7 (by decide) (by decide) (by decide) with r27|b27
                                · exact Or.inl (cyc5 2 5 3 6 7 (by decide) r25 (G.rsymm _ _ r35) r36 w6.1 (G.rsymm _ _ r27))
                                · exact Or.inr (cyc9 0 6 7 2 3 4 1 8 9 (by decide) b06 w6.2 (G.bsymm _ _ b27) w2.2 b34 (G.bsymm _ _ b14) b18 w8.2 (G.bsymm _ _ b09))
                              · exact Or.inr (cyc9 0 7 6 2 3 4 1 8 9 (by decide) b07 (G.bsymm _ _ w6.2) (G.bsymm _ _ b26) w2.2 b34 (G.bsymm _ _ b14) b18 w8.2 (G.bsymm _ _ b09))
                            · exact Or.inr (cyc9 0 1 4 3 2 8 9 7 6 (by decide) w0.2 b14 (G.bsymm _ _ b34) (G.bsymm _ _ w2.2) b28 w8.2 (G.bsymm _ _ b79) (G.bsymm _ _ w6.2) (G.bsymm _ _ b06))
                      · rcases G.cover 0 3 (by decide) (by decide) (by decide) with r03|b03
                        · rcases G.cover 3 7 (by decide) (by decide) (by decide) with r37|b37
                          · rcases G.cover 2 6 (by decide) (by decide) (by decide) with r26|b26
                            · exact Or.inl (cyc5 0 2 6 7 3 (by decide) r02 r26 w6.1 (G.rsymm _ _ r37) (G.rsymm _ _ r03))
                            · exact Or.inr (cyc9 0 7 6 2 5 4 1 8 9 (by decide) b07 (G.bsymm _ _ w6.2) (G.bsymm _ _ b26) b25 (G.bsymm _ _ w4.2) (G.bsymm _ _ b14) b18 w8.2 (G.bsymm _ _ b09))
                          · exact Or.inr (cyc9 0 7 3 2 5 4 1 8 9 (by decide) b07 (G.bsymm _ _ b37) (G.bsymm _ _ w2.2) b25 (G.bsymm _ _ w4.2) (G.bsymm _ _ b14) b18 w8.2 (G.bsymm _ _ b09))
                        · exact Or.inr (cyc9 0 3 2 5 4 1 6 7 9 (by decide) b03 (G.bsymm _ _ w2.2) b25 (G.bsymm _ _ w4.2) (G.bsymm _ _ b14) b16 w6.2 b79 (G.bsymm _ _ b09))
                    · rcases G.cover 2 6 (by decide) (by decide) (by decide) with r26|b26
                      · rcases G.cover 2 8 (by decide) (by decide) (by decide) with r28|b28
                        · rcases G.cover 2 7 (by decide) (by decide) (by decide) with r27|b27
                          · exact Or.inl (cyc5 2 7 6 3 8 (by decide) r27 (G.rsymm _ _ w6.1) (G.rsymm _ _ r36) r38 (G.rsymm _ _ r28))
                          · exact Or.inr (cyc9 0 7 2 3 5 4 1 8 9 (by decide) b07 (G.bsymm _ _ b27) w2.2 b35 (G.bsymm _ _ w4.2) (G.bsymm _ _ b14) b18 w8.2 (G.bsymm _ _ b09))
                        · exact Or.inr (cyc9 0 1 4 5 3 2 8 9 7 (by decide) w0.2 b14 w4.2 (G.bsymm _ _ b35) (G.bsymm _ _ w2.2) b28 w8.2 (G.bsymm _ _ b79) (G.bsymm _ _ b07))
                      · exact Or.inr (cyc9 0 1 4 5 3 2 6 7 9 (by decide) w0.2 b14 w4.2 (G.bsymm _ _ b35) (G.bsymm _ _ w2.2) b26 w6.2 b79 (G.bsymm _ _ b09))
            · rcases G.cover 2 5 (by decide) (by decide) (by decide) with r25|b25
              · rcases G.cover 5 7 (by decide) (by decide) (by decide) with r57|b57
                · exact Or.inl (cyc5 2 3 6 7 5 (by decide) w2.1 r36 w6.1 (G.rsymm _ _ r57) (G.rsymm _ _ r25))
                · rcases G.cover 2 6 (by decide) (by decide) (by decide) with r26|b26
                  · rcases G.cover 3 4 (by decide) (by decide) (by decide) with r34|b34
                    · exact Or.inl (cyc5 2 5 4 3 6 (by decide) r25 (G.rsymm _ _ w4.1) (G.rsymm _ _ r34) r36 (G.rsymm _ _ r26))
                    · rcases G.cover 6 9 (by decide) (by decide) (by decide) with r69|b69
                      · rcases G.cover 0 9 (by decide) (by decide) (by decide) with r09|b09
                        · exact Or.inl (cyc5 0 2 3 6 9 (by decide) r02 w2.1 r36 r69 (G.rsymm _ _ r09))
                        · exact Or.inr (cyc9 0 1 6 7 5 4 3 8 9 (by decide) w0.2 b16 w6.2 (G.bsymm _ _ b57) (G.bsymm _ _ w4.2) (G.bsymm _ _ b34) b38 w8.2 (G.bsymm _ _ b09))
                      · exact Or.inr (cyc9 0 1 6 9 8 3 4 5 7 (by decide) w0.2 b16 b69 (G.bsymm _ _ w8.2) (G.bsymm _ _ b38) b34 w4.2 b57 (G.bsymm _ _ b07))
                  · rcases G.cover 0 8 (by decide) (by decide) (by decide) with r08|b08
                    · rcases G.cover 5 9 (by decide) (by decide) (by decide) with r59|b59
                      · exact Or.inl (cyc5 0 2 5 9 8 (by decide) r02 r25 r59 (G.rsymm _ _ w8.1) (G.rsymm _ _ r08))
                      · exact Or.inr (cyc9 0 1 6 2 3 8 9 5 7 (by decide) w0.2 b16 (G.bsymm _ _ b26) w2.2 b38 w8.2 (G.bsymm _ _ b59) b57 (G.bsymm _ _ b07))
                    · exact Or.inr (cyc9 0 1 4 5 7 6 2 3 8 (by decide) w0.2 b14 w4.2 b57 (G.bsymm _ _ w6.2) (G.bsymm _ _ b26) w2.2 b38 (G.bsymm _ _ b08))
              · rcases G.cover 7 9 (by decide) (by decide) (by decide) with r79|b79
                · rcases G.cover 2 9 (by decide) (by decide) (by decide) with r29|b29
                  · exact Or.inl (cyc5 2 3 6 7 9 (by decide) w2.1 r36 w6.1 r79 (G.rsymm _ _ r29))
                  · rcases G.cover 3 7 (by decide) (by decide) (by decide) with r37|b37
                    · rcases G.cover 6 8 (by decide) (by decide) (by decide) with r68|b68
                      · exact Or.inl (cyc5 3 6 8 9 7 (by decide) r36 r68 w8.1 (G.rsymm _ _ r79) (G.rsymm _ _ r37))
                      · exact Or.inr (cyc9 0 1 4 5 2 3 8 6 7 (by decide) w0.2 b14 w4.2 (G.bsymm _ _ b25) w2.2 b38 (G.bsymm _ _ b68) w6.2 (G.bsymm _ _ b07))
                    · exact Or.inr (cyc9 0 1 4 5 2 9 8 3 7 (by decide) w0.2 b14 w4.2 (G.bsymm _ _ b25) b29 (G.bsymm _ _ w8.2) (G.bsymm _ _ b38) b37 (G.bsymm _ _ b07))
                · exact Or.inr (cyc9 0 1 4 5 2 3 8 9 7 (by decide) w0.2 b14 w4.2 (G.bsymm _ _ b25) w2.2 b38 w8.2 (G.bsymm _ _ b79) (G.bsymm _ _ b07))
      · rcases G.cover 0 8 (by decide) (by decide) (by decide) with r08|b08
        · rcases G.cover 3 9 (by decide) (by decide) (by decide) with r39|b39
          · exact Or.inl (cyc5 0 2 3 9 8 (by decide) r02 w2.1 r39 (G.rsymm _ _ w8.1) (G.rsymm _ _ r08))
          · rcases G.cover 7 8 (by decide) (by decide) (by decide) with r78|b78
            · rcases G.cover 2 6 (by decide) (by decide) (by decide) with r26|b26
              · exact Or.inl (cyc5 0 2 6 7 8 (by decide) r02 r26 w6.1 r78 (G.rsymm _ _ r08))
              · rcases G.cover 3 7 (by decide) (by decide) (by decide) with r37|b37
                · exact Or.inl (cyc5 0 2 3 7 8 (by decide) r02 w2.1 r37 r78 (G.rsymm _ _ r08))
                · rcases G.cover 1 6 (by decide) (by decide) (by decide) with r16|b16
                  · exact Or.inl (cyc5 0 1 6 7 8 (by decide) w0.1 r16 w6.1 r78 (G.rsymm _ _ r08))
                  · rcases G.cover 5 8 (by decide) (by decide) (by decide) with r58|b58
                    · rcases G.cover 2 4 (by decide) (by decide) (by decide) with r24|b24
                      · exact Or.inl (cyc5 0 2 4 5 8 (by decide) r02 r24 w4.1 r58 (G.rsymm _ _ r08))
                      · rcases G.cover 0 5 (by decide) (by decide) (by decide) with r05|b05
                        · rcases G.cover 0 9 (by decide) (by decide) (by decide) with r09|b09
                          · rcases G.cover 2 7 (by decide) (by decide) (by decide) with r27|b27
                            · exact Or.inl (cyc5 0 2 7 8 9 (by decide) r02 r27 r78 w8.1 (G.rsymm _ _ r09))
                            · rcases G.cover 0 6 (by decide) (by decide) (by decide) with r06|b06
                              · exact Or.inl (cyc5 0 6 7 8 9 (by decide) r06 w6.1 r78 w8.1 (G.rsymm _ _ r09))
                              · rcases G.cover 5 9 (by decide) (by decide) (by decide) with r59|b59
                                · rcases G.cover 4 8 (by decide) (by decide) (by decide) with r48|b48
                                  · exact Or.inl (cyc5 0 5 4 8 9 (by decide) r05 (G.rsymm _ _ w4.1) r48 w8.1 (G.rsymm _ _ r09))
                                  · exact Or.inr (cyc9 0 1 4 8 9 3 2 7 6 (by decide) w0.2 b14 b48 w8.2 (G.bsymm _ _ b39) (G.bsymm _ _ w2.2) b27 (G.bsymm _ _ w6.2) (G.bsymm _ _ b06))
                                · exact Or.inr (cyc9 0 1 4 5 9 3 2 7 6 (by decide) w0.2 b14 w4.2 b59 (G.bsymm _ _ b39) (G.bsymm _ _ w2.2) b27 (G.bsymm _ _ w6.2) (G.bsymm _ _ b06))
                          · rcases G.cover 5 7 (by decide) (by decide) (by decide) with r57|b57
                            · rcases G.cover 2 5 (by decide) (by decide) (by decide) with r25|b25
                              · exact Or.inl (cyc5 0 2 5 7 8 (by decide) r02 r25 r57 r78 (G.rsymm _ _ r08))
                              · exact Or.inr (cyc9 0 1 4 5 2 6 7 3 9 (by decide) w0.2 b14 w4.2 (G.bsymm _ _ b25) b26 w6.2 (G.bsymm _ _ b37) b39 (G.bsymm _ _ b09))
                            · exact Or.inr (cyc9 0 1 4 5 7 6 2 3 9 (by decide) w0.2 b14 w4.2 b57 (G.bsymm _ _ w6.2) (G.bsymm _ _ b26) w2.2 b39 (G.bsymm _ _ b09))
                        · rcases G.cover 4 8 (by decide) (by decide) (by decide) with r48|b48
                          · rcases G.cover 1 8 (by decide) (by decide) (by decide) with r18|b18
                            · rcases G.cover 2 8 (by decide) (by decide) (by decide) with r28|b28
                              · rcases G.cover 0 4 (by decide) (by decide) (by decide) with r04|b04
                                · exact Or.inl (cyc5 0 1 8 5 4 (by decide) w0.1 r18 (G.rsymm _ _ r58) (G.rsymm _ _ w4.1) (G.rsymm _ _ r04))
                                · rcases G.cover 5 9 (by decide) (by decide) (by decide) with r59|b59
                                  · rcases G.cover 2 9 (by decide) (by decide) (by decide) with r29|b29
                                    · exact Or.inl (cyc5 0 1 8 9 2 (by decide) w0.1 r18 w8.1 (G.rsymm _ _ r29) (G.rsymm _ _ r02))
                                    · exact Or.inr (cyc9 0 1 6 7 3 9 2 4 5 (by decide) w0.2 b16 w6.2 (G.bsymm _ _ b37) b39 (G.bsymm _ _ b29) b24 w4.2 (G.bsymm _ _ b05))
                                  · exact Or.inr (cyc9 0 1 4 2 6 7 3 9 5 (by decide) w0.2 b14 (G.bsymm _ _ b24) b26 w6.2 (G.bsymm _ _ b37) b39 (G.bsymm _ _ b59) (G.bsymm _ _ b05))
                              · exact Or.inr (cyc9 0 1 6 3 9 8 2 4 5 (by decide) w0.2 b16 (G.bsymm _ _ b36) b39 (G.bsymm _ _ w8.2) (G.bsymm _ _ b28) b24 w4.2 (G.bsymm _ _ b05))
                            · exact Or.inr (cyc9 0 1 8 9 3 6 2 4 5 (by decide) w0.2 b18 w8.2 (G.bsymm _ _ b39) b36 (G.bsymm _ _ b26) b24 w4.2 (G.bsymm _ _ b05))
                          · exact Or.inr (cyc9 0 1 6 2 3 9 8 4 5 (by decide) w0.2 b16 (G.bsymm _ _ b26) w2.2 b39 (G.bsymm _ _ w8.2) (G.bsymm _ _ b48) w4.2 (G.bsymm _ _ b05))
                    · rcases G.cover 0 7 (by decide) (by decide) (by decide) with r07|b07
                      · rcases G.cover 0 4 (by decide) (by decide) (by decide) with r04|b04
                        · rcases G.cover 2 7 (by decide) (by decide) (by decide) with r27|b27
                          · rcases G.cover 2 9 (by decide) (by decide) (by decide) with r29|b29
                            · exact Or.inl (cyc5 0 2 9 8 7 (by decide) r02 r29 (G.rsymm _ _ w8.1) (G.rsymm _ _ r78) (G.rsymm _ _ r07))
                            · exact Or.inr (cyc9 1 4 5 8 9 2 3 7 6 (by decide) b14 w4.2 b58 w8.2 (G.bsymm _ _ b29) w2.2 b37 (G.bsymm _ _ w6.2) (G.bsymm _ _ b16))
                          · exact Or.inr (cyc9 1 4 5 8 9 3 2 7 6 (by decide) b14 w4.2 b58 w8.2 (G.bsymm _ _ b39) (G.bsymm _ _ w2.2) b27 (G.bsymm _ _ w6.2) (G.bsymm _ _ b16))
                        · exact Or.inr (cyc9 0 1 6 2 3 9 8 5 4 (by decide) w0.2 b16 (G.bsymm _ _ b26) w2.2 b39 (G.bsymm _ _ w8.2) (G.bsymm _ _ b58) (G.bsymm _ _ w4.2) (G.bsymm _ _ b04))
                      · exact Or.inr (cyc9 0 1 4 5 8 9 3 6 7 (by decide) w0.2 b14 w4.2 b58 w8.2 (G.bsymm _ _ b39) b36 w6.2 (G.bsymm _ _ b07))
            · rcases G.cover 2 5 (by decide) (by decide) (by decide) with r25|b25
              · rcases G.cover 5 9 (by decide) (by decide) (by decide) with r59|b59
                · exact Or.inl (cyc5 0 2 5 9 8 (by decide) r02 r25 r59 (G.rsymm _ _ w8.1) (G.rsymm _ _ r08))
                · rcases G.cover 1 2 (by decide) (by decide) (by decide) with r12|b12
                  · rcases G.cover 5 8 (by decide) (by decide) (by decide) with r58|b58
                    · exact Or.inl (cyc5 0 1 2 5 8 (by decide) w0.1 r12 r25 r58 (G.rsymm _ _ r08))
                    · rcases G.cover 0 7 (by decide) (by decide) (by decide) with r07|b07
                      · rcases G.cover 0 3 (by decide) (by decide) (by decide) with r03|b03
                        · rcases G.cover 2 6 (by decide) (by decide) (by decide) with r26|b26
                          · exact Or.inl (cyc5 0 1 2 6 7 (by decide) w0.1 r12 r26 w6.1 (G.rsymm _ _ r07))
                          · rcases G.cover 1 7 (by decide) (by decide) (by decide) with r17|b17
                            · exact Or.inl (cyc5 0 3 2 1 7 (by decide) r03 (G.rsymm _ _ w2.1) (G.rsymm _ _ r12) r17 (G.rsymm _ _ r07))
                            · exact Or.inr (cyc9 1 4 5 8 9 3 2 6 7 (by decide) b14 w4.2 b58 w8.2 (G.bsymm _ _ b39) (G.bsymm _ _ w2.2) b26 w6.2 (G.bsymm _ _ b17))
                        · exact Or.inr (cyc9 0 1 4 5 9 8 7 6 3 (by decide) w0.2 b14 w4.2 b59 (G.bsymm _ _ w8.2) (G.bsymm _ _ b78) (G.bsymm _ _ w6.2) (G.bsymm _ _ b36) (G.bsymm _ _ b03))
                      · exact Or.inr (cyc9 0 1 4 5 8 9 3 6 7 (by decide) w0.2 b14 w4.2 b58 w8.2 (G.bsymm _ _ b39) b36 w6.2 (G.bsymm _ _ b07))
                  · exact Or.inr (cyc9 1 2 3 6 7 8 9 5 4 (by decide) b12 w2.2 b36 w6.2 b78 w8.2 (G.bsymm _ _ b59) (G.bsymm _ _ w4.2) (G.bsymm _ _ b14))
              · rcases G.cover 0 7 (by decide) (by decide) (by decide) with r07|b07
                · rcases G.cover 1 6 (by decide) (by decide) (by decide) with r16|b16
                  · rcases G.cover 6 9 (by decide) (by decide) (by decide) with r69|b69
                    · exact Or.inl (cyc5 0 1 6 9 8 (by decide) w0.1 r16 r69 (G.rsymm _ _ w8.1) (G.rsymm _ _ r08))
                    · rcases G.cover 1 8 (by decide) (by decide) (by decide) with r18|b18
                      · exact Or.inl (cyc5 0 7 6 1 8 (by decide) r07 (G.rsymm _ _ w6.1) (G.rsymm _ _ r16) r18 (G.rsymm _ _ r08))
                      · exact Or.inr (cyc9 1 4 5 2 3 9 6 7 8 (by decide) b14 w4.2 (G.bsymm _ _ b25) w2.2 b39 (G.bsymm _ _ b69) w6.2 b78 (G.bsymm _ _ b18))
                  · exact Or.inr (cyc9 1 4 5 2 3 9 8 7 6 (by decide) b14 w4.2 (G.bsymm _ _ b25) w2.2 b39 (G.bsymm _ _ w8.2) (G.bsymm _ _ b78) (G.bsymm _ _ w6.2) (G.bsymm _ _ b16))
                · exact Or.inr (cyc9 0 1 4 5 2 3 9 8 7 (by decide) w0.2 b14 w4.2 (G.bsymm _ _ b25) w2.2 b39 (G.bsymm _ _ w8.2) (G.bsymm _ _ b78) (G.bsymm _ _ b07))
        · rcases G.cover 2 9 (by decide) (by decide) (by decide) with r29|b29
          · rcases G.cover 1 8 (by decide) (by decide) (by decide) with r18|b18
            · exact Or.inl (cyc5 0 1 8 9 2 (by decide) w0.1 r18 w8.1 (G.rsymm _ _ r29) (G.rsymm _ _ r02))
            · rcases G.cover 2 5 (by decide) (by decide) (by decide) with r25|b25
              · rcases G.cover 4 8 (by decide) (by decide) (by decide) with r48|b48
                · exact Or.inl (cyc5 2 5 4 8 9 (by decide) r25 (G.rsymm _ _ w4.1) r48 w8.1 (G.rsymm _ _ r29))
                · rcases G.cover 5 7 (by decide) (by decide) (by decide) with r57|b57
                  · rcases G.cover 6 9 (by decide) (by decide) (by decide) with r69|b69
                    · exact Or.inl (cyc5 2 5 7 6 9 (by decide) r25 r57 (G.rsymm _ _ w6.1) r69 (G.rsymm _ _ r29))
                    · rcases G.cover 1 7 (by decide) (by decide) (by decide) with r17|b17
                      · exact Or.inl (cyc5 0 1 7 5 2 (by decide) w0.1 r17 (G.rsymm _ _ r57) (G.rsymm _ _ r25) (G.rsymm _ _ r02))
                      · rcases G.cover 3 5 (by decide) (by decide) (by decide) with r35|b35
                        · rcases G.cover 2 4 (by decide) (by decide) (by decide) with r24|b24
                          · rcases G.cover 0 7 (by decide) (by decide) (by decide) with r07|b07
                            · exact Or.inl (cyc5 0 2 3 5 7 (by decide) r02 w2.1 r35 r57 (G.rsymm _ _ r07))
                            · rcases G.cover 2 7 (by decide) (by decide) (by decide) with r27|b27
                              · rcases G.cover 1 5 (by decide) (by decide) (by decide) with r15|b15
                                · exact Or.inl (cyc5 0 1 5 3 2 (by decide) w0.1 r15 (G.rsymm _ _ r35) (G.rsymm _ _ w2.1) (G.rsymm _ _ r02))
                                · rcases G.cover 3 9 (by decide) (by decide) (by decide) with r39|b39
                                  · exact Or.inl (cyc5 2 4 5 3 9 (by decide) r24 w4.1 (G.rsymm _ _ r35) r39 (G.rsymm _ _ r29))
                                  · exact Or.inr (cyc9 0 1 5 4 8 9 3 6 7 (by decide) w0.2 b15 (G.bsymm _ _ w4.2) b48 w8.2 (G.bsymm _ _ b39) b36 w6.2 (G.bsymm _ _ b07))
                              · exact Or.inr (cyc9 0 1 4 8 9 6 3 2 7 (by decide) w0.2 b14 b48 w8.2 (G.bsymm _ _ b69) (G.bsymm _ _ b36) (G.bsymm _ _ w2.2) b27 (G.bsymm _ _ b07))
                          · rcases G.cover 0 5 (by decide) (by decide) (by decide) with r05|b05
                            · rcases G.cover 7 9 (by decide) (by decide) (by decide) with r79|b79
                              · exact Or.inl (cyc5 2 3 5 7 9 (by decide) w2.1 r35 r57 r79 (G.rsymm _ _ r29))
                              · exact Or.inr (cyc9 0 1 4 2 3 6 7 9 8 (by decide) w0.2 b14 (G.bsymm _ _ b24) w2.2 b36 w6.2 b79 (G.bsymm _ _ w8.2) (G.bsymm _ _ b08))
                            · exact Or.inr (cyc9 0 1 8 9 6 3 2 4 5 (by decide) w0.2 b18 w8.2 (G.bsymm _ _ b69) (G.bsymm _ _ b36) (G.bsymm _ _ w2.2) b24 w4.2 (G.bsymm _ _ b05))
                        · rcases G.cover 2 7 (by decide) (by decide) (by decide) with r27|b27
                          · rcases G.cover 7 9 (by decide) (by decide) (by decide) with r79|b79
                            · rcases G.cover 0 9 (by decide) (by decide) (by decide) with r09|b09
                              · exact Or.inl (cyc5 0 2 5 7 9 (by decide) r02 r25 r57 r79 (G.rsymm _ _ r09))
                              · exact Or.inr (cyc9 0 1 7 6 3 5 4 8 9 (by decide) w0.2 b17 (G.bsymm _ _ w6.2) (G.bsymm _ _ b36) b35 (G.bsymm _ _ w4.2) b48 w8.2 (G.bsymm _ _ b09))
                            · exact Or.inr (cyc9 0 1 4 5 3 6 7 9 8 (by decide) w0.2 b14 w4.2 (G.bsymm _ _ b35) b36 w6.2 b79 (G.bsymm _ _ w8.2) (G.bsymm _ _ b08))
                          · exact Or.inr (cyc9 1 4 5 3 2 7 6 9 8 (by decide) b14 w4.2 (G.bsymm _ _ b35) (G.bsymm _ _ w2.2) b27 (G.bsymm _ _ w6.2) b69 (G.bsymm _ _ w8.2) (G.bsymm _ _ b18))
                  · rcases G.cover 3 9 (by decide) (by decide) (by decide) with r39|b39
                    · rcases G.cover 1 2 (by decide) (by decide) (by decide) with r12|b12
                      · rcases G.cover 0 3 (by decide) (by decide) (by decide) with r03|b03
                        · exact Or.inl (cyc5 0 1 2 9 3 (by decide) w0.1 r12 r29 (G.rsymm _ _ r39) (G.rsymm _ _ r03))
                        · rcases G.cover 1 9 (by decide) (by decide) (by decide) with r19|b19
                          · exact Or.inl (cyc5 0 1 9 3 2 (by decide) w0.1 r19 (G.rsymm _ _ r39) (G.rsymm _ _ w2.1) (G.rsymm _ _ r02))
                          · exact Or.inr (cyc9 0 1 9 8 4 5 7 6 3 (by decide) w0.2 b19 (G.bsymm _ _ w8.2) (G.bsymm _ _ b48) w4.2 b57 (G.bsymm _ _ w6.2) (G.bsymm _ _ b36) (G.bsymm _ _ b03))
                      · exact Or.inr (cyc9 0 1 2 3 6 7 5 4 8 (by decide) w0.2 b12 w2.2 b36 w6.2 (G.bsymm _ _ b57) (G.bsymm _ _ w4.2) b48 (G.bsymm _ _ b08))
                    · exact Or.inr (cyc9 0 1 4 5 7 6 3 9 8 (by decide) w0.2 b14 w4.2 b57 (G.bsymm _ _ w6.2) (G.bsymm _ _ b36) b39 (G.bsymm _ _ w8.2) (G.bsymm _ _ b08))
              · rcases G.cover 7 9 (by decide) (by decide) (by decide) with r79|b79
                · rcases G.cover 0 7 (by decide) (by decide) (by decide) with r07|b07
                  · rcases G.cover 6 9 (by decide) (by decide) (by decide) with r69|b69
                    · exact Or.inl (cyc5 0 2 9 6 7 (by decide) r02 r29 (G.rsymm _ _ r69) w6.1 (G.rsymm _ _ r07))
                    · exact Or.inr (cyc9 0 1 4 5 2 3 6 9 8 (by decide) w0.2 b14 w4.2 (G.bsymm _ _ b25) w2.2 b36 b69 (G.bsymm _ _ w8.2) (G.bsymm _ _ b08))
                  · exact Or.inr (cyc9 0 7 6 3 2 5 4 1 8 (by decide) b07 (G.bsymm _ _ w6.2) (G.bsymm _ _ b36) (G.bsymm _ _ w2.2) b25 (G.bsymm _ _ w4.2) (G.bsymm _ _ b14) b18 (G.bsymm _ _ b08))
                · exact Or.inr (cyc9 1 4 5 2 3 6 7 9 8 (by decide) b14 w4.2 (G.bsymm _ _ b25) w2.2 b36 w6.2 b79 (G.bsymm _ _ w8.2) (G.bsymm _ _ b18))
          · rcases G.cover 4 7 (by decide) (by decide) (by decide) with r47|b47
            · rcases G.cover 5 6 (by decide) (by decide) (by decide) with r56|b56
              · rcases G.cover 5 7 (by decide) (by decide) (by decide) with r57|b57
                · rcases G.cover 0 4 (by decide) (by decide) (by decide) with r04|b04
                  · rcases G.cover 2 6 (by decide) (by decide) (by decide) with r26|b26
                    · exact Or.inl (cyc5 0 2 6 5 4 (by decide) r02 r26 (G.rsymm _ _ r56) (G.rsymm _ _ w4.1) (G.rsymm _ _ r04))
                    · rcases G.cover 0 6 (by decide) (by decide) (by decide) with r06|b06
                      · exact Or.inl (cyc5 0 4 5 7 6 (by decide) r04 w4.1 r57 (G.rsymm _ _ w6.1) (G.rsymm _ _ r06))
                      · rcases G.cover 3 5 (by decide) (by decide) (by decide) with r35|b35
                        · exact Or.inl (cyc5 0 2 3 5 4 (by decide) r02 w2.1 r35 (G.rsymm _ _ w4.1) (G.rsymm _ _ r04))
                        · exact Or.inr (cyc9 0 1 4 5 3 6 2 9 8 (by decide) w0.2 b14 w4.2 (G.bsymm _ _ b35) b36 (G.bsymm _ _ b26) b29 (G.bsymm _ _ w8.2) (G.bsymm _ _ b08))
                  · rcases G.cover 1 7 (by decide) (by decide) (by decide) with r17|b17
                    · rcases G.cover 0 5 (by decide) (by decide) (by decide) with r05|b05
                      · exact Or.inl (cyc5 0 1 7 4 5 (by decide) w0.1 r17 (G.rsymm _ _ r47) w4.1 (G.rsymm _ _ r05))
                      · rcases G.cover 1 6 (by decide) (by decide) (by decide) with r16|b16
                        · exact Or.inl (cyc5 1 6 5 4 7 (by decide) r16 (G.rsymm _ _ r56) (G.rsymm _ _ w4.1) r47 (G.rsymm _ _ r17))
                        · exact Or.inr (cyc9 0 5 4 1 6 3 2 9 8 (by decide) b05 (G.bsymm _ _ w4.2) (G.bsymm _ _ b14) b16 (G.bsymm _ _ b36) (G.bsymm _ _ w2.2) b29 (G.bsymm _ _ w8.2) (G.bsymm _ _ b08))
                    · exact Or.inr (cyc9 0 4 1 7 6 3 2 9 8 (by decide) b04 (G.bsymm _ _ b14) b17 (G.bsymm _ _ w6.2) (G.bsymm _ _ b36) (G.bsymm _ _ w2.2) b29 (G.bsymm _ _ w8.2) (G.bsymm _ _ b08))
                · rcases G.cover 0 4 (by decide) (by decide) (by decide) with r04|b04
                  · rcases G.cover 2 6 (by decide) (by decide) (by decide) with r26|b26
                    · exact Or.inl (cyc5 0 2 6 5 4 (by decide) r02 r26 (G.rsymm _ _ r56) (G.rsymm _ _ w4.1) (G.rsymm _ _ r04))
                    · exact Or.inr (cyc9 0 1 4 5 7 6 2 9 8 (by decide) w0.2 b14 w4.2 b57 (G.bsymm _ _ w6.2) (G.bsymm _ _ b26) b29 (G.bsymm _ _ w8.2) (G.bsymm _ _ b08))
                  · exact Or.inr (cyc9 0 4 5 7 6 3 2 9 8 (by decide) b04 w4.2 b57 (G.bsymm _ _ w6.2) (G.bsymm _ _ b36) (G.bsymm _ _ w2.2) b29 (G.bsymm _ _ w8.2) (G.bsymm _ _ b08))
              · exact Or.inr (cyc9 0 1 4 5 6 3 2 9 8 (by decide) w0.2 b14 w4.2 b56 (G.bsymm _ _ b36) (G.bsymm _ _ w2.2) b29 (G.bsymm _ _ w8.2) (G.bsymm _ _ b08))
            · exact Or.inr (cyc9 0 1 4 7 6 3 2 9 8 (by decide) w0.2 b14 b47 (G.bsymm _ _ w6.2) (G.bsymm _ _ b36) (G.bsymm _ _ w2.2) b29 (G.bsymm _ _ w8.2) (G.bsymm _ _ b08))
  · rcases G.cover 4 6 (by decide) (by decide) (by decide) with r46|b46
    · rcases G.cover 5 8 (by decide) (by decide) (by decide) with r58|b58
      · rcases G.cover 6 9 (by decide) (by decide) (by decide) with r69|b69
        · exact Or.inl (cyc5 4 5 8 9 6 (by decide) w4.1 r58 w8.1 (G.rsymm _ _ r69) (G.rsymm _ _ r46))
        · rcases G.cover 7 8 (by decide) (by decide) (by decide) with r78|b78
          · exact Or.inl (cyc5 4 5 8 7 6 (by decide) w4.1 r58 (G.rsymm _ _ r78) (G.rsymm _ _ w6.1) (G.rsymm _ _ r46))
          · rcases G.cover 1 4 (by decide) (by decide) (by decide) with r14|b14
            · rcases G.cover 1 9 (by decide) (by decide) (by decide) with r19|b19
              · exact Or.inl (cyc5 1 4 5 8 9 (by decide) r14 w4.1 r58 w8.1 (G.rsymm _ _ r19))
              · rcases G.cover 0 8 (by decide) (by decide) (by decide) with r08|b08
                · exact Or.inl (cyc5 0 1 4 5 8 (by decide) w0.1 r14 w4.1 r58 (G.rsymm _ _ r08))
                · rcases G.cover 3 5 (by decide) (by decide) (by decide) with r35|b35
                  · rcases G.cover 3 7 (by decide) (by decide) (by decide) with r37|b37
                    · exact Or.inl (cyc5 3 5 4 6 7 (by decide) r35 (G.rsymm _ _ w4.1) r46 w6.1 (G.rsymm _ _ r37))
                    · rcases G.cover 5 6 (by decide) (by decide) (by decide) with r56|b56
                      · rcases G.cover 2 4 (by decide) (by decide) (by decide) with r24|b24
                        · exact Or.inl (cyc5 2 3 5 6 4 (by decide) w2.1 r35 r56 (G.rsymm _ _ r46) (G.rsymm _ _ r24))
                        · rcases G.cover 0 5 (by decide) (by decide) (by decide) with r05|b05
                          · exact Or.inl (cyc5 0 1 4 6 5 (by decide) w0.1 r14 r46 (G.rsymm _ _ r56) (G.rsymm _ _ r05))
                          · exact Or.inr (cyc9 0 1 9 6 7 3 2 4 5 (by decide) w0.2 b19 (G.bsymm _ _ b69) w6.2 (G.bsymm _ _ b37) (G.bsymm _ _ w2.2) b24 w4.2 (G.bsymm _ _ b05))
                      · rcases G.cover 3 4 (by decide) (by decide) (by decide) with r34|b34
                        · rcases G.cover 1 5 (by decide) (by decide) (by decide) with r15|b15
                          · rcases G.cover 2 4 (by decide) (by decide) (by decide) with r24|b24
                            · exact Or.inl (cyc5 1 4 2 3 5 (by decide) r14 (G.rsymm _ _ r24) w2.1 r35 (G.rsymm _ _ r15))
                            · exact Or.inr (cyc9 0 1 9 8 7 6 5 4 2 (by decide) w0.2 b19 (G.bsymm _ _ w8.2) (G.bsymm _ _ b78) (G.bsymm _ _ w6.2) (G.bsymm _ _ b56) (G.bsymm _ _ w4.2) (G.bsymm _ _ b24) (G.bsymm _ _ b02))
                          · exact Or.inr (cyc9 0 1 5 6 9 8 7 3 2 (by decide) w0.2 b15 b56 b69 (G.bsymm _ _ w8.2) (G.bsymm _ _ b78) (G.bsymm _ _ b37) (G.bsymm _ _ w2.2) (G.bsymm _ _ b02))
                        · exact Or.inr (cyc9 0 1 9 6 5 4 3 7 8 (by decide) w0.2 b19 (G.bsymm _ _ b69) (G.bsymm _ _ b56) (G.bsymm _ _ w4.2) (G.bsymm _ _ b34) b37 b78 (G.bsymm _ _ b08))
                  · rcases G.cover 4 7 (by decide) (by decide) (by decide) with r47|b47
                    · rcases G.cover 5 6 (by decide) (by decide) (by decide) with r56|b56
                      · rcases G.cover 1 5 (by decide) (by decide) (by decide) with r15|b15
                        · exact Or.inl (cyc5 1 4 7 6 5 (by decide) r14 r47 (G.rsymm _ _ w6.1) (G.rsymm _ _ r56) (G.rsymm _ _ r15))
                        · exact Or.inr (cyc9 0 2 3 5 1 9 6 7 8 (by decide) b02 w2.2 b35 (G.bsymm _ _ b15) b19 (G.bsymm _ _ b69) w6.2 b78 (G.bsymm _ _ b08))
                      · exact Or.inr (cyc9 0 1 9 8 7 6 5 3 2 (by decide) w0.2 b19 (G.bsymm _ _ w8.2) (G.bsymm _ _ b78) (G.bsymm _ _ w6.2) (G.bsymm _ _ b56) (G.bsymm _ _ b35) (G.bsymm _ _ w2.2) (G.bsymm _ _ b02))
                    · exact Or.inr (cyc9 0 1 9 6 7 4 5 3 2 (by decide) w0.2 b19 (G.bsymm _ _ b69) w6.2 (G.bsymm _ _ b47) w4.2 (G.bsymm _ _ b35) (G.bsymm _ _ w2.2) (G.bsymm _ _ b02))
            · rcases G.cover 5 6 (by decide) (by decide) (by decide) with r56|b56
              · rcases G.cover 4 9 (by decide) (by decide) (by decide) with r49|b49
                · exact Or.inl (cyc5 4 6 5 8 9 (by decide) r46 (G.rsymm _ _ r56) r58 w8.1 (G.rsymm _ _ r49))
                · rcases G.cover 3 6 (by decide) (by decide) (by decide) with r36|b36
                  · rcases G.cover 3 8 (by decide) (by decide) (by decide) with r38|b38
                    · exact Or.inl (cyc5 3 6 4 5 8 (by decide) r36 (G.rsymm _ _ r46) w4.1 r58 (G.rsymm _ _ r38))
                    · exact Or.inr (cyc9 0 1 4 9 6 7 8 3 2 (by decide) w0.2 b14 b49 (G.bsymm _ _ b69) w6.2 b78 (G.bsymm _ _ b38) (G.bsymm _ _ w2.2) (G.bsymm _ _ b02))
                  · exact Or.inr (cyc9 0 1 4 9 8 7 6 3 2 (by decide) w0.2 b14 b49 (G.bsymm _ _ w8.2) (G.bsymm _ _ b78) (G.bsymm _ _ w6.2) (G.bsymm _ _ b36) (G.bsymm _ _ w2.2) (G.bsymm _ _ b02))
              · rcases G.cover 3 8 (by decide) (by decide) (by decide) with r38|b38
                · rcases G.cover 3 6 (by decide) (by decide) (by decide) with r36|b36
                  · exact Or.inl (cyc5 3 6 4 5 8 (by decide) r36 (G.rsymm _ _ r46) w4.1 r58 (G.rsymm _ _ r38))
                  · rcases G.cover 4 9 (by decide) (by decide) (by decide) with r49|b49
                    · rcases G.cover 2 4 (by decide) (by decide) (by decide) with r24|b24
                      · exact Or.inl (cyc5 2 3 8 5 4 (by decide) w2.1 r38 (G.rsymm _ _ r58) (G.rsymm _ _ w4.1) (G.rsymm _ _ r24))
                      · rcases G.cover 0 9 (by decide) (by decide) (by decide) with r09|b09
                        · rcases G.cover 0 8 (by decide) (by decide) (by decide) with r08|b08
                          · exact Or.inl (cyc5 0 8 5 4 9 (by decide) r08 (G.rsymm _ _ r58) (G.rsymm _ _ w4.1) r49 (G.rsymm _ _ r09))
                          · rcases G.cover 1 3 (by decide) (by decide) (by decide) with r13|b13
                            · exact Or.inl (cyc5 0 1 3 8 9 (by decide) w0.1 r13 r38 w8.1 (G.rsymm _ _ r09))
                            · exact Or.inr (cyc9 0 1 3 2 4 5 6 7 8 (by decide) w0.2 b13 (G.bsymm _ _ w2.2) b24 w4.2 b56 w6.2 b78 (G.bsymm _ _ b08))
                        · exact Or.inr (cyc9 0 1 4 2 3 6 7 8 9 (by decide) w0.2 b14 (G.bsymm _ _ b24) w2.2 b36 w6.2 b78 w8.2 (G.bsymm _ _ b09))
                    · exact Or.inr (cyc9 0 1 4 9 8 7 6 3 2 (by decide) w0.2 b14 b49 (G.bsymm _ _ w8.2) (G.bsymm _ _ b78) (G.bsymm _ _ w6.2) (G.bsymm _ _ b36) (G.bsymm _ _ w2.2) (G.bsymm _ _ b02))
                · exact Or.inr (cyc9 0 1 4 5 6 7 8 3 2 (by decide) w0.2 b14 w4.2 b56 w6.2 b78 (G.bsymm _ _ b38) (G.bsymm _ _ w2.2) (G.bsymm _ _ b02))
      · rcases G.cover 7 9 (by decide) (by decide) (by decide) with r79|b79
        · rcases G.cover 4 8 (by decide) (by decide) (by decide) with r48|b48
          · exact Or.inl (cyc5 4 6 7 9 8 (by decide) r46 w6.1 r79 (G.rsymm _ _ w8.1) (G.rsymm _ _ r48))
          · rcases G.cover 5 9 (by decide) (by decide) (by decide) with r59|b59
            · exact Or.inl (cyc5 4 5 9 7 6 (by decide) w4.1 r59 (G.rsymm _ _ r79) (G.rsymm _ _ w6.1) (G.rsymm _ _ r46))
            · rcases G.cover 1 6 (by decide) (by decide) (by decide) with r16|b16
              · rcases G.cover 0 9 (by decide) (by decide) (by decide) with r09|b09
                · exact Or.inl (cyc5 0 1 6 7 9 (by decide) w0.1 r16 w6.1 r79 (G.rsymm _ _ r09))
                · rcases G.cover 1 8 (by decide) (by decide) (by decide) with r18|b18
                  · exact Or.inl (cyc5 1 6 7 9 8 (by decide) r16 w6.1 r79 (G.rsymm _ _ w8.1) (G.rsymm _ _ r18))
                  · rcases G.cover 3 6 (by decide) (by decide) (by decide) with r36|b36
                    · rcases G.cover 3 7 (by decide) (by decide) (by decide) with r37|b37
                      · rcases G.cover 4 9 (by decide) (by decide) (by decide) with r49|b49
                        · exact Or.inl (cyc5 3 6 4 9 7 (by decide) r36 (G.rsymm _ _ r46) r49 (G.rsymm _ _ r79) (G.rsymm _ _ r37))
                        · rcases G.cover 5 7 (by decide) (by decide) (by decide) with r57|b57
                          · exact Or.inl (cyc5 3 6 4 5 7 (by decide) r36 (G.rsymm _ _ r46) w4.1 r57 (G.rsymm _ _ r37))
                          · rcases G.cover 2 6 (by decide) (by decide) (by decide) with r26|b26
                            · rcases G.cover 1 7 (by decide) (by decide) (by decide) with r17|b17
                              · exact Or.inl (cyc5 1 6 2 3 7 (by decide) r16 (G.rsymm _ _ r26) w2.1 r37 (G.rsymm _ _ r17))
                              · rcases G.cover 3 4 (by decide) (by decide) (by decide) with r34|b34
                                · rcases G.cover 3 8 (by decide) (by decide) (by decide) with r38|b38
                                  · exact Or.inl (cyc5 3 6 7 9 8 (by decide) r36 w6.1 r79 (G.rsymm _ _ w8.1) (G.rsymm _ _ r38))
                                  · exact Or.inr (cyc9 0 1 7 5 4 9 8 3 2 (by decide) w0.2 b17 (G.bsymm _ _ b57) (G.bsymm _ _ w4.2) b49 (G.bsymm _ _ w8.2) (G.bsymm _ _ b38) (G.bsymm _ _ w2.2) (G.bsymm _ _ b02))
                                · exact Or.inr (cyc9 0 1 7 5 8 9 4 3 2 (by decide) w0.2 b17 (G.bsymm _ _ b57) b58 w8.2 (G.bsymm _ _ b49) (G.bsymm _ _ b34) (G.bsymm _ _ w2.2) (G.bsymm _ _ b02))
                            · exact Or.inr (cyc9 0 1 8 9 4 5 7 6 2 (by decide) w0.2 b18 w8.2 (G.bsymm _ _ b49) w4.2 b57 (G.bsymm _ _ w6.2) (G.bsymm _ _ b26) (G.bsymm _ _ b02))
                      · rcases G.cover 5 6 (by decide) (by decide) (by decide) with r56|b56
                        · rcases G.cover 6 9 (by decide) (by decide) (by decide) with r69|b69
                          · rcases G.cover 4 7 (by decide) (by decide) (by decide) with r47|b47
                            · exact Or.inl (cyc5 4 5 6 9 7 (by decide) w4.1 r56 r69 (G.rsymm _ _ r79) (G.rsymm _ _ r47))
                            · exact Or.inr (cyc9 0 1 8 9 5 4 7 3 2 (by decide) w0.2 b18 w8.2 (G.bsymm _ _ b59) (G.bsymm _ _ w4.2) b47 (G.bsymm _ _ b37) (G.bsymm _ _ w2.2) (G.bsymm _ _ b02))
                          · exact Or.inr (cyc9 0 1 8 5 9 6 7 3 2 (by decide) w0.2 b18 (G.bsymm _ _ b58) b59 (G.bsymm _ _ b69) w6.2 (G.bsymm _ _ b37) (G.bsymm _ _ w2.2) (G.bsymm _ _ b02))
                        · exact Or.inr (cyc9 0 1 8 4 5 6 7 3 2 (by decide) w0.2 b18 (G.bsymm _ _ b48) w4.2 b56 w6.2 (G.bsymm _ _ b37) (G.bsymm _ _ w2.2) (G.bsymm _ _ b02))
                    · rcases G.cover 4 7 (by decide) (by decide) (by decide) with r47|b47
                      · rcases G.cover 5 7 (by decide) (by decide) (by decide) with r57|b57
                        · rcases G.cover 1 7 (by decide) (by decide) (by decide) with r17|b17
                          · exact Or.inl (cyc5 1 6 4 5 7 (by decide) r16 (G.rsymm _ _ r46) w4.1 r57 (G.rsymm _ _ r17))
                          · exact Or.inr (cyc9 0 2 3 6 7 1 8 5 9 (by decide) b02 w2.2 b36 w6.2 (G.bsymm _ _ b17) b18 (G.bsymm _ _ b58) b59 (G.bsymm _ _ b09))
                        · exact Or.inr (cyc9 0 1 8 4 5 7 6 3 2 (by decide) w0.2 b18 (G.bsymm _ _ b48) w4.2 b57 (G.bsymm _ _ w6.2) (G.bsymm _ _ b36) (G.bsymm _ _ w2.2) (G.bsymm _ _ b02))
                      · exact Or.inr (cyc9 0 1 8 5 4 7 6 3 2 (by decide) w0.2 b18 (G.bsymm _ _ b58) (G.bsymm _ _ w4.2) b47 (G.bsymm _ _ w6.2) (G.bsymm _ _ b36) (G.bsymm _ _ w2.2) (G.bsymm _ _ b02))
              · rcases G.cover 4 7 (by decide) (by decide) (by decide) with r47|b47
                · rcases G.cover 6 8 (by decide) (by decide) (by decide) with r68|b68
                  · exact Or.inl (cyc5 4 6 8 9 7 (by decide) r46 r68 w8.1 (G.rsymm _ _ r79) (G.rsymm _ _ r47))
                  · rcases G.cover 3 4 (by decide) (by decide) (by decide) with r34|b34
                    · rcases G.cover 3 9 (by decide) (by decide) (by decide) with r39|b39
                      · exact Or.inl (cyc5 3 4 6 7 9 (by decide) r34 r46 w6.1 r79 (G.rsymm _ _ r39))
                      · exact Or.inr (cyc9 0 1 6 8 4 5 9 3 2 (by decide) w0.2 b16 b68 (G.bsymm _ _ b48) w4.2 b59 (G.bsymm _ _ b39) (G.bsymm _ _ w2.2) (G.bsymm _ _ b02))
                    · exact Or.inr (cyc9 0 1 6 8 9 5 4 3 2 (by decide) w0.2 b16 b68 w8.2 (G.bsymm _ _ b59) (G.bsymm _ _ w4.2) (G.bsymm _ _ b34) (G.bsymm _ _ w2.2) (G.bsymm _ _ b02))
                · rcases G.cover 3 9 (by decide) (by decide) (by decide) with r39|b39
                  · rcases G.cover 2 9 (by decide) (by decide) (by decide) with r29|b29
                    · rcases G.cover 3 5 (by decide) (by decide) (by decide) with r35|b35
                      · rcases G.cover 2 6 (by decide) (by decide) (by decide) with r26|b26
                        · exact Or.inl (cyc5 2 3 5 4 6 (by decide) w2.1 r35 (G.rsymm _ _ w4.1) r46 (G.rsymm _ _ r26))
                        · rcases G.cover 1 9 (by decide) (by decide) (by decide) with r19|b19
                          · rcases G.cover 3 8 (by decide) (by decide) (by decide) with r38|b38
                            · rcases G.cover 1 5 (by decide) (by decide) (by decide) with r15|b15
                              · exact Or.inl (cyc5 1 5 3 2 9 (by decide) r15 (G.rsymm _ _ r35) (G.rsymm _ _ w2.1) r29 (G.rsymm _ _ r19))
                              · exact Or.inr (cyc9 0 1 5 9 8 4 7 6 2 (by decide) w0.2 b15 b59 (G.bsymm _ _ w8.2) (G.bsymm _ _ b48) b47 (G.bsymm _ _ w6.2) (G.bsymm _ _ b26) (G.bsymm _ _ b02))
                            · exact Or.inr (cyc9 0 1 6 7 4 5 8 3 2 (by decide) w0.2 b16 w6.2 (G.bsymm _ _ b47) w4.2 b58 (G.bsymm _ _ b38) (G.bsymm _ _ w2.2) (G.bsymm _ _ b02))
                          · exact Or.inr (cyc9 0 1 9 8 5 4 7 6 2 (by decide) w0.2 b19 (G.bsymm _ _ w8.2) (G.bsymm _ _ b58) (G.bsymm _ _ w4.2) b47 (G.bsymm _ _ w6.2) (G.bsymm _ _ b26) (G.bsymm _ _ b02))
                      · exact Or.inr (cyc9 0 1 6 7 4 8 5 3 2 (by decide) w0.2 b16 w6.2 (G.bsymm _ _ b47) b48 (G.bsymm _ _ b58) (G.bsymm _ _ b35) (G.bsymm _ _ w2.2) (G.bsymm _ _ b02))
                    · exact Or.inr (cyc9 0 1 6 7 4 5 8 9 2 (by decide) w0.2 b16 w6.2 (G.bsymm _ _ b47) w4.2 b58 w8.2 (G.bsymm _ _ b29) (G.bsymm _ _ b02))
                  · exact Or.inr (cyc9 0 1 6 7 4 5 9 3 2 (by decide) w0.2 b16 w6.2 (G.bsymm _ _ b47) w4.2 b59 (G.bsymm _ _ b39) (G.bsymm _ _ w2.2) (G.bsymm _ _ b02))
        · rcases G.cover 1 4 (by decide) (by decide) (by decide) with r14|b14
          · rcases G.cover 0 7 (by decide) (by decide) (by decide) with r07|b07
            · exact Or.inl (cyc5 0 1 4 6 7 (by decide) w0.1 r14 r46 w6.1 (G.rsymm _ _ r07))
            · rcases G.cover 3 4 (by decide) (by decide) (by decide) with r34|b34
              · rcases G.cover 2 7 (by decide) (by decide) (by decide) with r27|b27
                · exact Or.inl (cyc5 2 3 4 6 7 (by decide) w2.1 r34 r46 w6.1 (G.rsymm _ _ r27))
                · rcases G.cover 1 3 (by decide) (by decide) (by decide) with r13|b13
                  · rcases G.cover 0 6 (by decide) (by decide) (by decide) with r06|b06
                    · exact Or.inl (cyc5 0 1 3 4 6 (by decide) w0.1 r13 r34 r46 (G.rsymm _ _ r06))
                    · rcases G.cover 1 7 (by decide) (by decide) (by decide) with r17|b17
                      · exact Or.inl (cyc5 1 3 4 6 7 (by decide) r13 r34 r46 w6.1 (G.rsymm _ _ r17))
                      · rcases G.cover 3 5 (by decide) (by decide) (by decide) with r35|b35
                        · rcases G.cover 2 6 (by decide) (by decide) (by decide) with r26|b26
                          · exact Or.inl (cyc5 2 3 5 4 6 (by decide) w2.1 r35 (G.rsymm _ _ w4.1) r46 (G.rsymm _ _ r26))
                          · rcases G.cover 2 4 (by decide) (by decide) (by decide) with r24|b24
                            · rcases G.cover 1 5 (by decide) (by decide) (by decide) with r15|b15
                              · exact Or.inl (cyc5 1 3 2 4 5 (by decide) r13 (G.rsymm _ _ w2.1) r24 w4.1 (G.rsymm _ _ r15))
                              · rcases G.cover 3 9 (by decide) (by decide) (by decide) with r39|b39
                                · rcases G.cover 4 8 (by decide) (by decide) (by decide) with r48|b48
                                  · exact Or.inl (cyc5 2 3 9 8 4 (by decide) w2.1 r39 (G.rsymm _ _ w8.1) (G.rsymm _ _ r48) (G.rsymm _ _ r24))
                                  · exact Or.inr (cyc9 0 1 5 4 8 9 7 6 2 (by decide) w0.2 b15 (G.bsymm _ _ w4.2) b48 w8.2 (G.bsymm _ _ b79) (G.bsymm _ _ w6.2) (G.bsymm _ _ b26) (G.bsymm _ _ b02))
                                · exact Or.inr (cyc9 0 1 5 8 9 3 2 6 7 (by decide) w0.2 b15 b58 w8.2 (G.bsymm _ _ b39) (G.bsymm _ _ w2.2) b26 w6.2 (G.bsymm _ _ b07))
                            · exact Or.inr (cyc9 0 1 7 9 8 5 4 2 6 (by decide) w0.2 b17 b79 (G.bsymm _ _ w8.2) (G.bsymm _ _ b58) (G.bsymm _ _ w4.2) (G.bsymm _ _ b24) b26 (G.bsymm _ _ b06))
                        · rcases G.cover 4 8 (by decide) (by decide) (by decide) with r48|b48
                          · rcases G.cover 1 9 (by decide) (by decide) (by decide) with r19|b19
                            · exact Or.inl (cyc5 1 3 4 8 9 (by decide) r13 r34 r48 w8.1 (G.rsymm _ _ r19))
                            · exact Or.inr (cyc9 0 1 9 8 5 3 2 7 6 (by decide) w0.2 b19 (G.bsymm _ _ w8.2) (G.bsymm _ _ b58) (G.bsymm _ _ b35) (G.bsymm _ _ w2.2) b27 (G.bsymm _ _ w6.2) (G.bsymm _ _ b06))
                          · exact Or.inr (cyc9 0 1 7 9 8 4 5 3 2 (by decide) w0.2 b17 b79 (G.bsymm _ _ w8.2) (G.bsymm _ _ b48) w4.2 (G.bsymm _ _ b35) (G.bsymm _ _ w2.2) (G.bsymm _ _ b02))
                  · rcases G.cover 0 4 (by decide) (by decide) (by decide) with r04|b04
                    · rcases G.cover 2 4 (by decide) (by decide) (by decide) with r24|b24
                      · rcases G.cover 0 3 (by decide) (by decide) (by decide) with r03|b03
                        · exact Or.inl (cyc5 0 1 4 2 3 (by decide) w0.1 r14 (G.rsymm _ _ r24) w2.1 (G.rsymm _ _ r03))
                        · rcases G.cover 5 6 (by decide) (by decide) (by decide) with r56|b56
                          · rcases G.cover 1 5 (by decide) (by decide) (by decide) with r15|b15
                            · exact Or.inl (cyc5 0 1 5 6 4 (by decide) w0.1 r15 r56 (G.rsymm _ _ r46) (G.rsymm _ _ r04))
                            · rcases G.cover 4 8 (by decide) (by decide) (by decide) with r48|b48
                              · rcases G.cover 6 9 (by decide) (by decide) (by decide) with r69|b69
                                · exact Or.inl (cyc5 4 5 6 9 8 (by decide) w4.1 r56 r69 (G.rsymm _ _ w8.1) (G.rsymm _ _ r48))
                                · exact Or.inr (cyc9 0 1 5 8 9 6 7 2 3 (by decide) w0.2 b15 b58 w8.2 (G.bsymm _ _ b69) w6.2 (G.bsymm _ _ b27) w2.2 (G.bsymm _ _ b03))
                              · exact Or.inr (cyc9 0 1 5 4 8 9 7 2 3 (by decide) w0.2 b15 (G.bsymm _ _ w4.2) b48 w8.2 (G.bsymm _ _ b79) (G.bsymm _ _ b27) w2.2 (G.bsymm _ _ b03))
                          · rcases G.cover 1 9 (by decide) (by decide) (by decide) with r19|b19
                            · rcases G.cover 1 6 (by decide) (by decide) (by decide) with r16|b16
                              · rcases G.cover 3 9 (by decide) (by decide) (by decide) with r39|b39
                                · exact Or.inl (cyc5 0 1 9 3 4 (by decide) w0.1 r19 (G.rsymm _ _ r39) r34 (G.rsymm _ _ r04))
                                · exact Or.inr (cyc9 0 1 3 9 8 5 6 7 2 (by decide) w0.2 b13 b39 (G.bsymm _ _ w8.2) (G.bsymm _ _ b58) b56 w6.2 (G.bsymm _ _ b27) (G.bsymm _ _ b02))
                              · exact Or.inr (cyc9 0 1 6 5 8 9 7 2 3 (by decide) w0.2 b16 (G.bsymm _ _ b56) b58 w8.2 (G.bsymm _ _ b79) (G.bsymm _ _ b27) w2.2 (G.bsymm _ _ b03))
                            · exact Or.inr (cyc9 0 1 9 8 5 6 7 2 3 (by decide) w0.2 b19 (G.bsymm _ _ w8.2) (G.bsymm _ _ b58) b56 w6.2 (G.bsymm _ _ b27) w2.2 (G.bsymm _ _ b03))
                      · exact Or.inr (cyc9 0 1 3 2 4 5 8 9 7 (by decide) w0.2 b13 (G.bsymm _ _ w2.2) b24 w4.2 b58 w8.2 (G.bsymm _ _ b79) (G.bsymm _ _ b07))
                    · exact Or.inr (cyc9 0 1 3 2 7 9 8 5 4 (by decide) w0.2 b13 (G.bsymm _ _ w2.2) b27 b79 (G.bsymm _ _ w8.2) (G.bsymm _ _ b58) (G.bsymm _ _ w4.2) (G.bsymm _ _ b04))
              · rcases G.cover 1 2 (by decide) (by decide) (by decide) with r12|b12
                · rcases G.cover 3 6 (by decide) (by decide) (by decide) with r36|b36
                  · exact Or.inl (cyc5 1 2 3 6 4 (by decide) r12 w2.1 r36 (G.rsymm _ _ r46) (G.rsymm _ _ r14))
                  · rcases G.cover 1 6 (by decide) (by decide) (by decide) with r16|b16
                    · rcases G.cover 1 5 (by decide) (by decide) (by decide) with r15|b15
                      · rcases G.cover 2 6 (by decide) (by decide) (by decide) with r26|b26
                        · exact Or.inl (cyc5 1 2 6 4 5 (by decide) r12 r26 (G.rsymm _ _ r46) w4.1 (G.rsymm _ _ r15))
                        · exact Or.inr (cyc9 0 2 6 3 4 5 8 9 7 (by decide) b02 b26 (G.bsymm _ _ b36) b34 w4.2 b58 w8.2 (G.bsymm _ _ b79) (G.bsymm _ _ b07))
                      · exact Or.inr (cyc9 0 1 5 8 9 7 6 3 2 (by decide) w0.2 b15 b58 w8.2 (G.bsymm _ _ b79) (G.bsymm _ _ w6.2) (G.bsymm _ _ b36) (G.bsymm _ _ w2.2) (G.bsymm _ _ b02))
                    · exact Or.inr (cyc9 0 1 6 3 4 5 8 9 7 (by decide) w0.2 b16 (G.bsymm _ _ b36) b34 w4.2 b58 w8.2 (G.bsymm _ _ b79) (G.bsymm _ _ b07))
                · exact Or.inr (cyc9 0 1 2 3 4 5 8 9 7 (by decide) w0.2 b12 w2.2 b34 w4.2 b58 w8.2 (G.bsymm _ _ b79) (G.bsymm _ _ b07))
          · rcases G.cover 2 6 (by decide) (by decide) (by decide) with r26|b26
            · rcases G.cover 3 7 (by decide) (by decide) (by decide) with r37|b37
              · rcases G.cover 3 5 (by decide) (by decide) (by decide) with r35|b35
                · exact Or.inl (cyc5 2 3 5 4 6 (by decide) w2.1 r35 (G.rsymm _ _ w4.1) r46 (G.rsymm _ _ r26))
                · rcases G.cover 1 6 (by decide) (by decide) (by decide) with r16|b16
                  · rcases G.cover 0 3 (by decide) (by decide) (by decide) with r03|b03
                    · exact Or.inl (cyc5 0 1 6 2 3 (by decide) w0.1 r16 (G.rsymm _ _ r26) w2.1 (G.rsymm _ _ r03))
                    · rcases G.cover 4 7 (by decide) (by decide) (by decide) with r47|b47
                      · exact Or.inl (cyc5 2 3 7 4 6 (by decide) w2.1 r37 (G.rsymm _ _ r47) r46 (G.rsymm _ _ r26))
                      · exact Or.inr (cyc9 0 1 4 7 9 8 5 3 2 (by decide) w0.2 b14 b47 b79 (G.bsymm _ _ w8.2) (G.bsymm _ _ b58) (G.bsymm _ _ b35) (G.bsymm _ _ w2.2) (G.bsymm _ _ b02))
                  · exact Or.inr (cyc9 0 1 6 7 9 8 5 3 2 (by decide) w0.2 b16 w6.2 b79 (G.bsymm _ _ w8.2) (G.bsymm _ _ b58) (G.bsymm _ _ b35) (G.bsymm _ _ w2.2) (G.bsymm _ _ b02))
              · exact Or.inr (cyc9 0 1 4 5 8 9 7 3 2 (by decide) w0.2 b14 w4.2 b58 w8.2 (G.bsymm _ _ b79) (G.bsymm _ _ b37) (G.bsymm _ _ w2.2) (G.bsymm _ _ b02))
            · exact Or.inr (cyc9 0 1 4 5 8 9 7 6 2 (by decide) w0.2 b14 w4.2 b58 w8.2 (G.bsymm _ _ b79) (G.bsymm _ _ w6.2) (G.bsymm _ _ b26) (G.bsymm _ _ b02))
    · rcases G.cover 1 8 (by decide) (by decide) (by decide) with r18|b18
      · rcases G.cover 3 9 (by decide) (by decide) (by decide) with r39|b39
        · rcases G.cover 0 3 (by decide) (by decide) (by decide) with r03|b03
          · exact Or.inl (cyc5 0 1 8 9 3 (by decide) w0.1 r18 w8.1 (G.rsymm _ _ r39) (G.rsymm _ _ r03))
          · rcases G.cover 1 2 (by decide) (by decide) (by decide) with r12|b12
            · exact Or.inl (cyc5 1 2 3 9 8 (by decide) r12 w2.1 r39 (G.rsymm _ _ w8.1) (G.rsymm _ _ r18))
            · rcases G.cover 5 8 (by decide) (by decide) (by decide) with r58|b58
              · rcases G.cover 3 4 (by decide) (by decide) (by decide) with r34|b34
                · exact Or.inl (cyc5 3 4 5 8 9 (by decide) r34 w4.1 r58 w8.1 (G.rsymm _ _ r39))
                · rcases G.cover 2 5 (by decide) (by decide) (by decide) with r25|b25
                  · exact Or.inl (cyc5 2 3 9 8 5 (by decide) w2.1 r39 (G.rsymm _ _ w8.1) (G.rsymm _ _ r58) (G.rsymm _ _ r25))
                  · rcases G.cover 7 8 (by decide) (by decide) (by decide) with r78|b78
                    · rcases G.cover 7 9 (by decide) (by decide) (by decide) with r79|b79
                      · rcases G.cover 1 3 (by decide) (by decide) (by decide) with r13|b13
                        · exact Or.inl (cyc5 1 3 9 7 8 (by decide) r13 r39 (G.rsymm _ _ r79) r78 (G.rsymm _ _ r18))
                        · rcases G.cover 0 9 (by decide) (by decide) (by decide) with r09|b09
                          · exact Or.inl (cyc5 0 1 8 7 9 (by decide) w0.1 r18 (G.rsymm _ _ r78) r79 (G.rsymm _ _ r09))
                          · rcases G.cover 6 8 (by decide) (by decide) (by decide) with r68|b68
                            · rcases G.cover 5 9 (by decide) (by decide) (by decide) with r59|b59
                              · exact Or.inl (cyc5 5 8 6 7 9 (by decide) r58 (G.rsymm _ _ r68) w6.1 r79 (G.rsymm _ _ r59))
                              · rcases G.cover 1 7 (by decide) (by decide) (by decide) with r17|b17
                                · rcases G.cover 2 7 (by decide) (by decide) (by decide) with r27|b27
                                  · exact Or.inl (cyc5 2 3 9 8 7 (by decide) w2.1 r39 (G.rsymm _ _ w8.1) (G.rsymm _ _ r78) (G.rsymm _ _ r27))
                                  · exact Or.inr (cyc9 0 1 3 2 7 6 4 5 9 (by decide) w0.2 b13 (G.bsymm _ _ w2.2) b27 (G.bsymm _ _ w6.2) (G.bsymm _ _ b46) w4.2 b59 (G.bsymm _ _ b09))
                                · exact Or.inr (cyc9 0 1 7 6 4 3 2 5 9 (by decide) w0.2 b17 (G.bsymm _ _ w6.2) (G.bsymm _ _ b46) (G.bsymm _ _ b34) (G.bsymm _ _ w2.2) b25 b59 (G.bsymm _ _ b09))
                            · exact Or.inr (cyc9 0 1 3 2 5 4 6 8 9 (by decide) w0.2 b13 (G.bsymm _ _ w2.2) b25 (G.bsymm _ _ w4.2) b46 b68 w8.2 (G.bsymm _ _ b09))
                      · rcases G.cover 0 8 (by decide) (by decide) (by decide) with r08|b08
                        · rcases G.cover 3 8 (by decide) (by decide) (by decide) with r38|b38
                          · rcases G.cover 1 9 (by decide) (by decide) (by decide) with r19|b19
                            · exact Or.inl (cyc5 0 1 9 3 8 (by decide) w0.1 r19 (G.rsymm _ _ r39) r38 (G.rsymm _ _ r08))
                            · exact Or.inr (cyc9 0 1 9 7 6 4 5 2 3 (by decide) w0.2 b19 (G.bsymm _ _ b79) (G.bsymm _ _ w6.2) (G.bsymm _ _ b46) w4.2 (G.bsymm _ _ b25) w2.2 (G.bsymm _ _ b03))
                          · exact Or.inr (cyc9 0 2 5 4 6 7 9 8 3 (by decide) b02 b25 (G.bsymm _ _ w4.2) b46 w6.2 b79 (G.bsymm _ _ w8.2) (G.bsymm _ _ b38) (G.bsymm _ _ b03))
                        · exact Or.inr (cyc9 0 1 2 3 4 6 7 9 8 (by decide) w0.2 b12 w2.2 b34 b46 w6.2 b79 (G.bsymm _ _ w8.2) (G.bsymm _ _ b08))
                    · rcases G.cover 1 9 (by decide) (by decide) (by decide) with r19|b19
                      · rcases G.cover 0 9 (by decide) (by decide) (by decide) with r09|b09
                        · rcases G.cover 5 9 (by decide) (by decide) (by decide) with r59|b59
                          · exact Or.inl (cyc5 0 1 8 5 9 (by decide) w0.1 r18 (G.rsymm _ _ r58) r59 (G.rsymm _ _ r09))
                          · exact Or.inr (cyc9 0 2 5 9 8 7 6 4 3 (by decide) b02 b25 b59 (G.bsymm _ _ w8.2) (G.bsymm _ _ b78) (G.bsymm _ _ w6.2) (G.bsymm _ _ b46) (G.bsymm _ _ b34) (G.bsymm _ _ b03))
                        · exact Or.inr (cyc9 0 1 2 3 4 6 7 8 9 (by decide) w0.2 b12 w2.2 b34 b46 w6.2 b78 w8.2 (G.bsymm _ _ b09))
                      · exact Or.inr (cyc9 0 1 9 8 7 6 4 3 2 (by decide) w0.2 b19 (G.bsymm _ _ w8.2) (G.bsymm _ _ b78) (G.bsymm _ _ w6.2) (G.bsymm _ _ b46) (G.bsymm _ _ b34) (G.bsymm _ _ w2.2) (G.bsymm _ _ b02))
              · rcases G.cover 1 9 (by decide) (by decide) (by decide) with r19|b19
                · rcases G.cover 2 8 (by decide) (by decide) (by decide) with r28|b28
                  · exact Or.inl (cyc5 1 8 2 3 9 (by decide) r18 (G.rsymm _ _ r28) w2.1 r39 (G.rsymm _ _ r19))
                  · rcases G.cover 1 7 (by decide) (by decide) (by decide) with r17|b17
                    · rcases G.cover 3 7 (by decide) (by decide) (by decide) with r37|b37
                      · exact Or.inl (cyc5 1 7 3 9 8 (by decide) r17 (G.rsymm _ _ r37) r39 (G.rsymm _ _ w8.1) (G.rsymm _ _ r18))
                      · exact Or.inr (cyc9 0 1 2 8 5 4 6 7 3 (by decide) w0.2 b12 b28 (G.bsymm _ _ b58) (G.bsymm _ _ w4.2) b46 w6.2 (G.bsymm _ _ b37) (G.bsymm _ _ b03))
                    · exact Or.inr (cyc9 0 1 7 6 4 5 8 2 3 (by decide) w0.2 b17 (G.bsymm _ _ w6.2) (G.bsymm _ _ b46) w4.2 b58 (G.bsymm _ _ b28) w2.2 (G.bsymm _ _ b03))
                · rcases G.cover 3 7 (by decide) (by decide) (by decide) with r37|b37
                  · rcases G.cover 3 6 (by decide) (by decide) (by decide) with r36|b36
                    · rcases G.cover 0 7 (by decide) (by decide) (by decide) with r07|b07
                      · rcases G.cover 6 8 (by decide) (by decide) (by decide) with r68|b68
                        · exact Or.inl (cyc5 0 1 8 6 7 (by decide) w0.1 r18 (G.rsymm _ _ r68) w6.1 (G.rsymm _ _ r07))
                        · rcases G.cover 3 5 (by decide) (by decide) (by decide) with r35|b35
                          · rcases G.cover 2 7 (by decide) (by decide) (by decide) with r27|b27
                            · rcases G.cover 0 5 (by decide) (by decide) (by decide) with r05|b05
                              · exact Or.inl (cyc5 0 5 3 2 7 (by decide) r05 (G.rsymm _ _ r35) (G.rsymm _ _ w2.1) r27 (G.rsymm _ _ r07))
                              · exact Or.inr (cyc9 0 3 2 1 9 8 6 4 5 (by decide) b03 (G.bsymm _ _ w2.2) (G.bsymm _ _ b12) b19 (G.bsymm _ _ w8.2) (G.bsymm _ _ b68) (G.bsymm _ _ b46) w4.2 (G.bsymm _ _ b05))
                            · exact Or.inr (cyc9 0 1 9 8 5 4 6 7 2 (by decide) w0.2 b19 (G.bsymm _ _ w8.2) (G.bsymm _ _ b58) (G.bsymm _ _ w4.2) b46 w6.2 (G.bsymm _ _ b27) (G.bsymm _ _ b02))
                          · exact Or.inr (cyc9 0 1 9 8 6 4 5 3 2 (by decide) w0.2 b19 (G.bsymm _ _ w8.2) (G.bsymm _ _ b68) (G.bsymm _ _ b46) w4.2 (G.bsymm _ _ b35) (G.bsymm _ _ w2.2) (G.bsymm _ _ b02))
                      · exact Or.inr (cyc9 0 2 1 9 8 5 4 6 7 (by decide) b02 (G.bsymm _ _ b12) b19 (G.bsymm _ _ w8.2) (G.bsymm _ _ b58) (G.bsymm _ _ w4.2) b46 w6.2 (G.bsymm _ _ b07))
                    · exact Or.inr (cyc9 0 1 9 8 5 4 6 3 2 (by decide) w0.2 b19 (G.bsymm _ _ w8.2) (G.bsymm _ _ b58) (G.bsymm _ _ w4.2) b46 (G.bsymm _ _ b36) (G.bsymm _ _ w2.2) (G.bsymm _ _ b02))
                  · exact Or.inr (cyc9 0 1 9 8 5 4 6 7 3 (by decide) w0.2 b19 (G.bsymm _ _ w8.2) (G.bsymm _ _ b58) (G.bsymm _ _ w4.2) b46 w6.2 (G.bsymm _ _ b37) (G.bsymm _ _ b03))
        · rcases G.cover 1 5 (by decide) (by decide) (by decide) with r15|b15
          · rcases G.cover 4 9 (by decide) (by decide) (by decide) with r49|b49
            · exact Or.inl (cyc5 1 5 4 9 8 (by decide) r15 (G.rsymm _ _ w4.1) r49 (G.rsymm _ _ w8.1) (G.rsymm _ _ r18))
            · rcases G.cover 1 7 (by decide) (by decide) (by decide) with r17|b17
              · rcases G.cover 6 9 (by decide) (by decide) (by decide) with r69|b69
                · exact Or.inl (cyc5 1 7 6 9 8 (by decide) r17 (G.rsymm _ _ w6.1) r69 (G.rsymm _ _ w8.1) (G.rsymm _ _ r18))
                · rcases G.cover 5 7 (by decide) (by decide) (by decide) with r57|b57
                  · rcases G.cover 4 8 (by decide) (by decide) (by decide) with r48|b48
                    · exact Or.inl (cyc5 1 7 5 4 8 (by decide) r17 (G.rsymm _ _ r57) (G.rsymm _ _ w4.1) r48 (G.rsymm _ _ r18))
                    · rcases G.cover 5 9 (by decide) (by decide) (by decide) with r59|b59
                      · exact Or.inl (cyc5 1 7 5 9 8 (by decide) r17 (G.rsymm _ _ r57) r59 (G.rsymm _ _ w8.1) (G.rsymm _ _ r18))
                      · rcases G.cover 0 7 (by decide) (by decide) (by decide) with r07|b07
                        · rcases G.cover 6 8 (by decide) (by decide) (by decide) with r68|b68
                          · exact Or.inl (cyc5 0 1 8 6 7 (by decide) w0.1 r18 (G.rsymm _ _ r68) w6.1 (G.rsymm _ _ r07))
                          · rcases G.cover 1 6 (by decide) (by decide) (by decide) with r16|b16
                            · rcases G.cover 0 5 (by decide) (by decide) (by decide) with r05|b05
                              · exact Or.inl (cyc5 0 1 6 7 5 (by decide) w0.1 r16 w6.1 (G.rsymm _ _ r57) (G.rsymm _ _ r05))
                              · rcases G.cover 3 7 (by decide) (by decide) (by decide) with r37|b37
                                · rcases G.cover 1 2 (by decide) (by decide) (by decide) with r12|b12
                                  · exact Or.inl (cyc5 0 1 2 3 7 (by decide) w0.1 r12 w2.1 r37 (G.rsymm _ _ r07))
                                  · exact Or.inr (cyc9 0 1 2 3 9 8 6 4 5 (by decide) w0.2 b12 w2.2 b39 (G.bsymm _ _ w8.2) (G.bsymm _ _ b68) (G.bsymm _ _ b46) w4.2 (G.bsymm _ _ b05))
                                · exact Or.inr (cyc9 0 2 3 7 6 8 9 4 5 (by decide) b02 w2.2 b37 (G.bsymm _ _ w6.2) b68 w8.2 (G.bsymm _ _ b49) w4.2 (G.bsymm _ _ b05))
                            · exact Or.inr (cyc9 0 1 6 8 4 5 9 3 2 (by decide) w0.2 b16 b68 (G.bsymm _ _ b48) w4.2 b59 (G.bsymm _ _ b39) (G.bsymm _ _ w2.2) (G.bsymm _ _ b02))
                        · rcases G.cover 1 2 (by decide) (by decide) (by decide) with r12|b12
                          · rcases G.cover 3 5 (by decide) (by decide) (by decide) with r35|b35
                            · exact Or.inl (cyc5 1 2 3 5 7 (by decide) r12 w2.1 r35 r57 (G.rsymm _ _ r17))
                            · exact Or.inr (cyc9 0 2 3 5 4 8 9 6 7 (by decide) b02 w2.2 b35 (G.bsymm _ _ w4.2) b48 w8.2 (G.bsymm _ _ b69) w6.2 (G.bsymm _ _ b07))
                          · exact Or.inr (cyc9 0 1 2 3 9 5 4 6 7 (by decide) w0.2 b12 w2.2 b39 (G.bsymm _ _ b59) (G.bsymm _ _ w4.2) b46 w6.2 (G.bsymm _ _ b07))
                  · rcases G.cover 1 4 (by decide) (by decide) (by decide) with r14|b14
                    · rcases G.cover 1 6 (by decide) (by decide) (by decide) with r16|b16
                      · rcases G.cover 4 7 (by decide) (by decide) (by decide) with r47|b47
                        · exact Or.inl (cyc5 1 5 4 7 6 (by decide) r15 (G.rsymm _ _ w4.1) r47 (G.rsymm _ _ w6.1) (G.rsymm _ _ r16))
                        · rcases G.cover 0 8 (by decide) (by decide) (by decide) with r08|b08
                          · rcases G.cover 0 5 (by decide) (by decide) (by decide) with r05|b05
                            · exact Or.inl (cyc5 0 5 4 1 8 (by decide) r05 (G.rsymm _ _ w4.1) (G.rsymm _ _ r14) r18 (G.rsymm _ _ r08))
                            · rcases G.cover 1 2 (by decide) (by decide) (by decide) with r12|b12
                              · rcases G.cover 3 8 (by decide) (by decide) (by decide) with r38|b38
                                · exact Or.inl (cyc5 0 1 2 3 8 (by decide) w0.1 r12 w2.1 r38 (G.rsymm _ _ r08))
                                · exact Or.inr (cyc9 0 2 3 8 9 6 7 4 5 (by decide) b02 w2.2 b38 w8.2 (G.bsymm _ _ b69) w6.2 (G.bsymm _ _ b47) w4.2 (G.bsymm _ _ b05))
                              · exact Or.inr (cyc9 0 1 2 3 9 6 7 4 5 (by decide) w0.2 b12 w2.2 b39 (G.bsymm _ _ b69) w6.2 (G.bsymm _ _ b47) w4.2 (G.bsymm _ _ b05))
                          · rcases G.cover 3 5 (by decide) (by decide) (by decide) with r35|b35
                            · rcases G.cover 5 8 (by decide) (by decide) (by decide) with r58|b58
                              · rcases G.cover 3 7 (by decide) (by decide) (by decide) with r37|b37
                                · exact Or.inl (cyc5 1 4 5 3 7 (by decide) r14 w4.1 (G.rsymm _ _ r35) r37 (G.rsymm _ _ r17))
                                · exact Or.inr (cyc9 0 2 3 7 5 4 6 9 8 (by decide) b02 w2.2 b37 (G.bsymm _ _ b57) (G.bsymm _ _ w4.2) b46 b69 (G.bsymm _ _ w8.2) (G.bsymm _ _ b08))
                              · exact Or.inr (cyc9 0 2 3 9 6 7 4 5 8 (by decide) b02 w2.2 b39 (G.bsymm _ _ b69) w6.2 (G.bsymm _ _ b47) w4.2 b58 (G.bsymm _ _ b08))
                            · exact Or.inr (cyc9 0 2 3 5 4 7 6 9 8 (by decide) b02 w2.2 b35 (G.bsymm _ _ w4.2) b47 (G.bsymm _ _ w6.2) b69 (G.bsymm _ _ w8.2) (G.bsymm _ _ b08))
                      · exact Or.inr (cyc9 0 1 6 7 5 4 9 3 2 (by decide) w0.2 b16 w6.2 (G.bsymm _ _ b57) (G.bsymm _ _ w4.2) b49 (G.bsymm _ _ b39) (G.bsymm _ _ w2.2) (G.bsymm _ _ b02))
                    · exact Or.inr (cyc9 0 1 4 5 7 6 9 3 2 (by decide) w0.2 b14 w4.2 b57 (G.bsymm _ _ w6.2) b69 (G.bsymm _ _ b39) (G.bsymm _ _ w2.2) (G.bsymm _ _ b02))
              · rcases G.cover 5 6 (by decide) (by decide) (by decide) with r56|b56
                · rcases G.cover 7 8 (by decide) (by decide) (by decide) with r78|b78
                  · exact Or.inl (cyc5 1 5 6 7 8 (by decide) r15 r56 w6.1 r78 (G.rsymm _ _ r18))
                  · rcases G.cover 5 8 (by decide) (by decide) (by decide) with r58|b58
                    · rcases G.cover 0 5 (by decide) (by decide) (by decide) with r05|b05
                      · rcases G.cover 6 8 (by decide) (by decide) (by decide) with r68|b68
                        · exact Or.inl (cyc5 0 1 8 6 5 (by decide) w0.1 r18 (G.rsymm _ _ r68) (G.rsymm _ _ r56) (G.rsymm _ _ r05))
                        · exact Or.inr (cyc9 0 1 7 8 6 4 9 3 2 (by decide) w0.2 b17 b78 (G.bsymm _ _ b68) (G.bsymm _ _ b46) b49 (G.bsymm _ _ b39) (G.bsymm _ _ w2.2) (G.bsymm _ _ b02))
                      · exact Or.inr (cyc9 0 2 3 9 8 7 6 4 5 (by decide) b02 w2.2 b39 (G.bsymm _ _ w8.2) (G.bsymm _ _ b78) (G.bsymm _ _ w6.2) (G.bsymm _ _ b46) w4.2 (G.bsymm _ _ b05))
                    · exact Or.inr (cyc9 0 1 7 8 5 4 9 3 2 (by decide) w0.2 b17 b78 (G.bsymm _ _ b58) (G.bsymm _ _ w4.2) b49 (G.bsymm _ _ b39) (G.bsymm _ _ w2.2) (G.bsymm _ _ b02))
                · exact Or.inr (cyc9 0 1 7 6 5 4 9 3 2 (by decide) w0.2 b17 (G.bsymm _ _ w6.2) (G.bsymm _ _ b56) (G.bsymm _ _ w4.2) b49 (G.bsymm _ _ b39) (G.bsymm _ _ w2.2) (G.bsymm _ _ b02))
          · rcases G.cover 6 8 (by decide) (by decide) (by decide) with r68|b68
            · rcases G.cover 7 9 (by decide) (by decide) (by decide) with r79|b79
              · rcases G.cover 0 7 (by decide) (by decide) (by decide) with r07|b07
                · exact Or.inl (cyc5 0 1 8 6 7 (by decide) w0.1 r18 (G.rsymm _ _ r68) w6.1 (G.rsymm _ _ r07))
                · rcases G.cover 5 8 (by decide) (by decide) (by decide) with r58|b58
                  · rcases G.cover 4 7 (by decide) (by decide) (by decide) with r47|b47
                    · exact Or.inl (cyc5 4 5 8 6 7 (by decide) w4.1 r58 (G.rsymm _ _ r68) w6.1 (G.rsymm _ _ r47))
                    · rcases G.cover 1 9 (by decide) (by decide) (by decide) with r19|b19
                      · exact Or.inl (cyc5 1 8 6 7 9 (by decide) r18 (G.rsymm _ _ r68) w6.1 r79 (G.rsymm _ _ r19))
                      · exact Or.inr (cyc9 0 2 3 9 1 5 4 6 7 (by decide) b02 w2.2 b39 (G.bsymm _ _ b19) b15 (G.bsymm _ _ w4.2) b46 w6.2 (G.bsymm _ _ b07))
                  · exact Or.inr (cyc9 0 2 3 9 8 5 4 6 7 (by decide) b02 w2.2 b39 (G.bsymm _ _ w8.2) (G.bsymm _ _ b58) (G.bsymm _ _ w4.2) b46 w6.2 (G.bsymm _ _ b07))
              · exact Or.inr (cyc9 0 1 5 4 6 7 9 3 2 (by decide) w0.2 b15 (G.bsymm _ _ w4.2) b46 w6.2 b79 (G.bsymm _ _ b39) (G.bsymm _ _ w2.2) (G.bsymm _ _ b02))
            · exact Or.inr (cyc9 0 1 5 4 6 8 9 3 2 (by decide) w0.2 b15 (G.bsymm _ _ w4.2) b46 b68 w8.2 (G.bsymm _ _ b39) (G.bsymm _ _ w2.2) (G.bsymm _ _ b02))
      · rcases G.cover 3 5 (by decide) (by decide) (by decide) with r35|b35
        · rcases G.cover 5 9 (by decide) (by decide) (by decide) with r59|b59
          · rcases G.cover 2 8 (by decide) (by decide) (by decide) with r28|b28
            · exact Or.inl (cyc5 2 3 5 9 8 (by decide) w2.1 r35 r59 (G.rsymm _ _ w8.1) (G.rsymm _ _ r28))
            · rcases G.cover 3 7 (by decide) (by decide) (by decide) with r37|b37
              · rcases G.cover 6 9 (by decide) (by decide) (by decide) with r69|b69
                · exact Or.inl (cyc5 3 5 9 6 7 (by decide) r35 r59 (G.rsymm _ _ r69) w6.1 (G.rsymm _ _ r37))
                · rcases G.cover 7 8 (by decide) (by decide) (by decide) with r78|b78
                  · exact Or.inl (cyc5 3 5 9 8 7 (by decide) r35 r59 (G.rsymm _ _ w8.1) (G.rsymm _ _ r78) (G.rsymm _ _ r37))
                  · rcases G.cover 1 5 (by decide) (by decide) (by decide) with r15|b15
                    · rcases G.cover 5 7 (by decide) (by decide) (by decide) with r57|b57
                      · rcases G.cover 0 3 (by decide) (by decide) (by decide) with r03|b03
                        · exact Or.inl (cyc5 0 1 5 7 3 (by decide) w0.1 r15 r57 (G.rsymm _ _ r37) (G.rsymm _ _ r03))
                        · rcases G.cover 2 5 (by decide) (by decide) (by decide) with r25|b25
                          · rcases G.cover 7 9 (by decide) (by decide) (by decide) with r79|b79
                            · exact Or.inl (cyc5 2 3 7 9 5 (by decide) w2.1 r37 r79 (G.rsymm _ _ r59) (G.rsymm _ _ r25))
                            · rcases G.cover 0 5 (by decide) (by decide) (by decide) with r05|b05
                              · rcases G.cover 3 4 (by decide) (by decide) (by decide) with r34|b34
                                · rcases G.cover 1 4 (by decide) (by decide) (by decide) with r14|b14
                                  · exact Or.inl (cyc5 0 1 4 3 5 (by decide) w0.1 r14 (G.rsymm _ _ r34) r35 (G.rsymm _ _ r05))
                                  · exact Or.inr (cyc9 0 1 4 6 7 9 8 2 3 (by decide) w0.2 b14 b46 w6.2 b79 (G.bsymm _ _ w8.2) (G.bsymm _ _ b28) w2.2 (G.bsymm _ _ b03))
                                · exact Or.inr (cyc9 0 1 8 9 7 6 4 3 2 (by decide) w0.2 b18 w8.2 (G.bsymm _ _ b79) (G.bsymm _ _ w6.2) (G.bsymm _ _ b46) (G.bsymm _ _ b34) (G.bsymm _ _ w2.2) (G.bsymm _ _ b02))
                              · exact Or.inr (cyc9 0 3 2 8 9 7 6 4 5 (by decide) b03 (G.bsymm _ _ w2.2) b28 w8.2 (G.bsymm _ _ b79) (G.bsymm _ _ w6.2) (G.bsymm _ _ b46) w4.2 (G.bsymm _ _ b05))
                          · exact Or.inr (cyc9 0 1 8 7 6 4 5 2 3 (by decide) w0.2 b18 (G.bsymm _ _ b78) (G.bsymm _ _ w6.2) (G.bsymm _ _ b46) w4.2 (G.bsymm _ _ b25) w2.2 (G.bsymm _ _ b03))
                      · rcases G.cover 3 4 (by decide) (by decide) (by decide) with r34|b34
                        · rcases G.cover 3 9 (by decide) (by decide) (by decide) with r39|b39
                          · rcases G.cover 1 7 (by decide) (by decide) (by decide) with r17|b17
                            · exact Or.inl (cyc5 1 5 4 3 7 (by decide) r15 (G.rsymm _ _ w4.1) (G.rsymm _ _ r34) r37 (G.rsymm _ _ r17))
                            · exact Or.inr (cyc9 0 1 7 5 4 6 9 8 2 (by decide) w0.2 b17 (G.bsymm _ _ b57) (G.bsymm _ _ w4.2) b46 b69 (G.bsymm _ _ w8.2) (G.bsymm _ _ b28) (G.bsymm _ _ b02))
                          · rcases G.cover 1 4 (by decide) (by decide) (by decide) with r14|b14
                            · rcases G.cover 0 5 (by decide) (by decide) (by decide) with r05|b05
                              · exact Or.inl (cyc5 0 1 4 3 5 (by decide) w0.1 r14 (G.rsymm _ _ r34) r35 (G.rsymm _ _ r05))
                              · exact Or.inr (cyc9 0 2 3 9 8 7 6 4 5 (by decide) b02 w2.2 b39 (G.bsymm _ _ w8.2) (G.bsymm _ _ b78) (G.bsymm _ _ w6.2) (G.bsymm _ _ b46) w4.2 (G.bsymm _ _ b05))
                            · exact Or.inr (cyc9 0 1 4 5 7 6 9 3 2 (by decide) w0.2 b14 w4.2 b57 (G.bsymm _ _ w6.2) b69 (G.bsymm _ _ b39) (G.bsymm _ _ w2.2) (G.bsymm _ _ b02))
                        · rcases G.cover 1 9 (by decide) (by decide) (by decide) with r19|b19
                          · rcases G.cover 0 5 (by decide) (by decide) (by decide) with r05|b05
                            · rcases G.cover 1 7 (by decide) (by decide) (by decide) with r17|b17
                              · exact Or.inl (cyc5 0 1 7 3 5 (by decide) w0.1 r17 (G.rsymm _ _ r37) r35 (G.rsymm _ _ r05))
                              · exact Or.inr (cyc9 0 1 7 5 4 6 9 8 2 (by decide) w0.2 b17 (G.bsymm _ _ b57) (G.bsymm _ _ w4.2) b46 b69 (G.bsymm _ _ w8.2) (G.bsymm _ _ b28) (G.bsymm _ _ b02))
                            · exact Or.inr (cyc9 0 1 8 2 3 4 6 7 5 (by decide) w0.2 b18 (G.bsymm _ _ b28) w2.2 b34 b46 w6.2 (G.bsymm _ _ b57) (G.bsymm _ _ b05))
                          · exact Or.inr (cyc9 0 1 9 6 7 5 4 3 2 (by decide) w0.2 b19 (G.bsymm _ _ b69) w6.2 (G.bsymm _ _ b57) (G.bsymm _ _ w4.2) (G.bsymm _ _ b34) (G.bsymm _ _ w2.2) (G.bsymm _ _ b02))
                    · rcases G.cover 0 3 (by decide) (by decide) (by decide) with r03|b03
                      · rcases G.cover 7 9 (by decide) (by decide) (by decide) with r79|b79
                        · rcases G.cover 3 9 (by decide) (by decide) (by decide) with r39|b39
                          · rcases G.cover 4 7 (by decide) (by decide) (by decide) with r47|b47
                            · exact Or.inl (cyc5 3 5 4 7 9 (by decide) r35 (G.rsymm _ _ w4.1) r47 r79 (G.rsymm _ _ r39))
                            · exact Or.inr (cyc9 0 1 5 4 7 6 9 8 2 (by decide) w0.2 b15 (G.bsymm _ _ w4.2) b47 (G.bsymm _ _ w6.2) b69 (G.bsymm _ _ w8.2) (G.bsymm _ _ b28) (G.bsymm _ _ b02))
                          · rcases G.cover 4 7 (by decide) (by decide) (by decide) with r47|b47
                            · rcases G.cover 0 5 (by decide) (by decide) (by decide) with r05|b05
                              · exact Or.inl (cyc5 0 3 7 4 5 (by decide) r03 r37 (G.rsymm _ _ r47) w4.1 (G.rsymm _ _ r05))
                              · exact Or.inr (cyc9 0 2 3 9 8 7 6 4 5 (by decide) b02 w2.2 b39 (G.bsymm _ _ w8.2) (G.bsymm _ _ b78) (G.bsymm _ _ w6.2) (G.bsymm _ _ b46) w4.2 (G.bsymm _ _ b05))
                            · exact Or.inr (cyc9 0 1 5 4 7 6 9 3 2 (by decide) w0.2 b15 (G.bsymm _ _ w4.2) b47 (G.bsymm _ _ w6.2) b69 (G.bsymm _ _ b39) (G.bsymm _ _ w2.2) (G.bsymm _ _ b02))
                        · exact Or.inr (cyc9 0 1 5 4 6 7 9 8 2 (by decide) w0.2 b15 (G.bsymm _ _ w4.2) b46 w6.2 b79 (G.bsymm _ _ w8.2) (G.bsymm _ _ b28) (G.bsymm _ _ b02))
                      · exact Or.inr (cyc9 0 1 5 4 6 7 8 2 3 (by decide) w0.2 b15 (G.bsymm _ _ w4.2) b46 w6.2 b78 (G.bsymm _ _ b28) w2.2 (G.bsymm _ _ b03))
              · rcases G.cover 0 5 (by decide) (by decide) (by decide) with r05|b05
                · rcases G.cover 4 9 (by decide) (by decide) (by decide) with r49|b49
                  · rcases G.cover 1 9 (by decide) (by decide) (by decide) with r19|b19
                    · exact Or.inl (cyc5 0 1 9 4 5 (by decide) w0.1 r19 (G.rsymm _ _ r49) w4.1 (G.rsymm _ _ r05))
                    · rcases G.cover 5 8 (by decide) (by decide) (by decide) with r58|b58
                      · rcases G.cover 0 4 (by decide) (by decide) (by decide) with r04|b04
                        · exact Or.inl (cyc5 0 4 9 8 5 (by decide) r04 r49 (G.rsymm _ _ w8.1) (G.rsymm _ _ r58) (G.rsymm _ _ r05))
                        · exact Or.inr (cyc9 0 1 9 8 2 3 7 6 4 (by decide) w0.2 b19 (G.bsymm _ _ w8.2) (G.bsymm _ _ b28) w2.2 b37 (G.bsymm _ _ w6.2) (G.bsymm _ _ b46) (G.bsymm _ _ b04))
                      · exact Or.inr (cyc9 0 1 8 5 4 6 7 3 2 (by decide) w0.2 b18 (G.bsymm _ _ b58) (G.bsymm _ _ w4.2) b46 w6.2 (G.bsymm _ _ b37) (G.bsymm _ _ w2.2) (G.bsymm _ _ b02))
                  · exact Or.inr (cyc9 0 1 8 9 4 6 7 3 2 (by decide) w0.2 b18 w8.2 (G.bsymm _ _ b49) b46 w6.2 (G.bsymm _ _ b37) (G.bsymm _ _ w2.2) (G.bsymm _ _ b02))
                · exact Or.inr (cyc9 0 1 8 2 3 7 6 4 5 (by decide) w0.2 b18 (G.bsymm _ _ b28) w2.2 b37 (G.bsymm _ _ w6.2) (G.bsymm _ _ b46) w4.2 (G.bsymm _ _ b05))
          · rcases G.cover 3 6 (by decide) (by decide) (by decide) with r36|b36
            · rcases G.cover 2 7 (by decide) (by decide) (by decide) with r27|b27
              · rcases G.cover 4 7 (by decide) (by decide) (by decide) with r47|b47
                · exact Or.inl (cyc5 2 3 5 4 7 (by decide) w2.1 r35 (G.rsymm _ _ w4.1) r47 (G.rsymm _ _ r27))
                · rcases G.cover 3 7 (by decide) (by decide) (by decide) with r37|b37
                  · rcases G.cover 2 6 (by decide) (by decide) (by decide) with r26|b26
                    · rcases G.cover 5 6 (by decide) (by decide) (by decide) with r56|b56
                      · exact Or.inl (cyc5 2 3 5 6 7 (by decide) w2.1 r35 r56 w6.1 (G.rsymm _ _ r27))
                      · rcases G.cover 2 4 (by decide) (by decide) (by decide) with r24|b24
                        · exact Or.inl (cyc5 2 4 5 3 6 (by decide) r24 w4.1 (G.rsymm _ _ r35) r36 (G.rsymm _ _ r26))
                        · exact Or.inr (cyc9 0 1 8 9 5 6 7 4 2 (by decide) w0.2 b18 w8.2 (G.bsymm _ _ b59) b56 w6.2 (G.bsymm _ _ b47) (G.bsymm _ _ b24) (G.bsymm _ _ b02))
                    · exact Or.inr (cyc9 0 1 8 9 5 4 7 6 2 (by decide) w0.2 b18 w8.2 (G.bsymm _ _ b59) (G.bsymm _ _ w4.2) b47 (G.bsymm _ _ w6.2) (G.bsymm _ _ b26) (G.bsymm _ _ b02))
                  · exact Or.inr (cyc9 0 1 8 9 5 4 7 3 2 (by decide) w0.2 b18 w8.2 (G.bsymm _ _ b59) (G.bsymm _ _ w4.2) b47 (G.bsymm _ _ b37) (G.bsymm _ _ w2.2) (G.bsymm _ _ b02))
              · exact Or.inr (cyc9 0 1 8 9 5 4 6 7 2 (by decide) w0.2 b18 w8.2 (G.bsymm _ _ b59) (G.bsymm _ _ w4.2) b46 w6.2 (G.bsymm _ _ b27) (G.bsymm _ _ b02))
            · exact Or.inr (cyc9 0 1 8 9 5 4 6 3 2 (by decide) w0.2 b18 w8.2 (G.bsymm _ _ b59) (G.bsymm _ _ w4.2) b46 (G.bsymm _ _ b36) (G.bsymm _ _ w2.2) (G.bsymm _ _ b02))
        · rcases G.cover 6 9 (by decide) (by decide) (by decide) with r69|b69
          · rcases G.cover 7 8 (by decide) (by decide) (by decide) with r78|b78
            · rcases G.cover 7 9 (by decide) (by decide) (by decide) with r79|b79
              · rcases G.cover 2 6 (by decide) (by decide) (by decide) with r26|b26
                · rcases G.cover 2 8 (by decide) (by decide) (by decide) with r28|b28
                  · exact Or.inl (cyc5 2 6 7 9 8 (by decide) r26 w6.1 r79 (G.rsymm _ _ w8.1) (G.rsymm _ _ r28))
                  · rcases G.cover 3 8 (by decide) (by decide) (by decide) with r38|b38
                    · exact Or.inl (cyc5 2 3 8 7 6 (by decide) w2.1 r38 (G.rsymm _ _ r78) (G.rsymm _ _ w6.1) (G.rsymm _ _ r26))
                    · rcases G.cover 0 7 (by decide) (by decide) (by decide) with r07|b07
                      · rcases G.cover 1 7 (by decide) (by decide) (by decide) with r17|b17
                        · rcases G.cover 1 6 (by decide) (by decide) (by decide) with r16|b16
                          · exact Or.inl (cyc5 0 1 6 9 7 (by decide) w0.1 r16 r69 (G.rsymm _ _ r79) (G.rsymm _ _ r07))
                          · rcases G.cover 0 9 (by decide) (by decide) (by decide) with r09|b09
                            · exact Or.inl (cyc5 0 1 7 6 9 (by decide) w0.1 r17 (G.rsymm _ _ w6.1) r69 (G.rsymm _ _ r09))
                            · exact Or.inr (cyc9 0 1 6 4 5 3 2 8 9 (by decide) w0.2 b16 (G.bsymm _ _ b46) w4.2 (G.bsymm _ _ b35) (G.bsymm _ _ w2.2) b28 w8.2 (G.bsymm _ _ b09))
                        · exact Or.inr (cyc9 0 1 7 6 4 5 3 8 2 (by decide) w0.2 b17 (G.bsymm _ _ w6.2) (G.bsymm _ _ b46) w4.2 (G.bsymm _ _ b35) b38 (G.bsymm _ _ b28) (G.bsymm _ _ b02))
                      · exact Or.inr (cyc9 0 1 8 2 3 5 4 6 7 (by decide) w0.2 b18 (G.bsymm _ _ b28) w2.2 b35 (G.bsymm _ _ w4.2) b46 w6.2 (G.bsymm _ _ b07))
                · rcases G.cover 3 9 (by decide) (by decide) (by decide) with r39|b39
                  · rcases G.cover 2 7 (by decide) (by decide) (by decide) with r27|b27
                    · exact Or.inl (cyc5 2 3 9 6 7 (by decide) w2.1 r39 (G.rsymm _ _ r69) w6.1 (G.rsymm _ _ r27))
                    · rcases G.cover 5 9 (by decide) (by decide) (by decide) with r59|b59
                      · rcases G.cover 4 7 (by decide) (by decide) (by decide) with r47|b47
                        · exact Or.inl (cyc5 4 5 9 6 7 (by decide) w4.1 r59 (G.rsymm _ _ r69) w6.1 (G.rsymm _ _ r47))
                        · rcases G.cover 3 8 (by decide) (by decide) (by decide) with r38|b38
                          · exact Or.inl (cyc5 3 8 7 6 9 (by decide) r38 (G.rsymm _ _ r78) (G.rsymm _ _ w6.1) r69 (G.rsymm _ _ r39))
                          · exact Or.inr (cyc9 0 1 8 3 5 4 6 7 2 (by decide) w0.2 b18 (G.bsymm _ _ b38) b35 (G.bsymm _ _ w4.2) b46 w6.2 (G.bsymm _ _ b27) (G.bsymm _ _ b02))
                      · exact Or.inr (cyc9 0 1 8 9 5 4 6 7 2 (by decide) w0.2 b18 w8.2 (G.bsymm _ _ b59) (G.bsymm _ _ w4.2) b46 w6.2 (G.bsymm _ _ b27) (G.bsymm _ _ b02))
                  · exact Or.inr (cyc9 0 1 8 9 3 5 4 6 2 (by decide) w0.2 b18 w8.2 (G.bsymm _ _ b39) b35 (G.bsymm _ _ w4.2) b46 (G.bsymm _ _ b26) (G.bsymm _ _ b02))
              · rcases G.cover 0 8 (by decide) (by decide) (by decide) with r08|b08
                · rcases G.cover 1 6 (by decide) (by decide) (by decide) with r16|b16
                  · exact Or.inl (cyc5 0 1 6 7 8 (by decide) w0.1 r16 w6.1 r78 (G.rsymm _ _ r08))
                  · rcases G.cover 0 9 (by decide) (by decide) (by decide) with r09|b09
                    · exact Or.inl (cyc5 0 8 7 6 9 (by decide) r08 (G.rsymm _ _ r78) (G.rsymm _ _ w6.1) r69 (G.rsymm _ _ r09))
                    · exact Or.inr (cyc9 0 2 3 5 4 6 1 8 9 (by decide) b02 w2.2 b35 (G.bsymm _ _ w4.2) b46 (G.bsymm _ _ b16) b18 w8.2 (G.bsymm _ _ b09))
                · exact Or.inr (cyc9 0 2 3 5 4 6 7 9 8 (by decide) b02 w2.2 b35 (G.bsymm _ _ w4.2) b46 w6.2 b79 (G.bsymm _ _ w8.2) (G.bsymm _ _ b08))
            · exact Or.inr (cyc9 0 1 8 7 6 4 5 3 2 (by decide) w0.2 b18 (G.bsymm _ _ b78) (G.bsymm _ _ w6.2) (G.bsymm _ _ b46) w4.2 (G.bsymm _ _ b35) (G.bsymm _ _ w2.2) (G.bsymm _ _ b02))
          · exact Or.inr (cyc9 0 1 8 9 6 4 5 3 2 (by decide) w0.2 b18 w8.2 (G.bsymm _ _ b69) (G.bsymm _ _ b46) w4.2 (G.bsymm _ _ b35) (G.bsymm _ _ w2.2) (G.bsymm _ _ b02))


set_option maxRecDepth 2048
set_option maxHeartbeats 2400000
end WildCycles

/- Five against all larger cycles -/

namespace WildCycles

theorem five_row {t : Nat} (ht : 5 ≤ t) : Exact 5 t (t+1) := by
  refine five_from ?_ ht
  intro b low high
  have cases : b = 5 ∨ b = 6 ∨ b = 7 ∨ b = 8 ∨ b = 9 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl
  · exact seed55
  · exact seed56
  · exact seed57
  · exact seed58
  · exact seed59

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
