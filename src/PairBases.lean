import WMSmall
import OffsetPerm

/- Short paths through matched pairs. The consecutive red links
1--2, 3--4, 5--6 put a path through up to four pairs into normal form.
Reversing or permuting whole pairs keeps all wild edges available. -/
set_option autoImplicit false
set_option maxHeartbeats 9600000
namespace WildCycles
namespace PairBases
open Offset (PairMap renFor)
variable {n s t : Nat}

private def Goal (G : Game n) (s t : Nat) := Has n s G.red ∨ Has n t G.blue

private theorem color (G : Game n) (a b : Nat) (ok : a<n ∧ b<n ∧ a≠b) :
    G.red a b ∨ G.blue a b := G.cover a b ok.1 ok.2.1 ok.2.2

private theorem paired (G : Game n) {a b : Nat} (h : a<n ∧ b<n ∧ a/2=b/2 ∧ a≠b) :
    G.red a b ∧ G.blue a b := G.pair h.1 h.2.1 h.2.2

private theorem transfer (p : PairMap n) (G : Game n) (h : Goal (p.game G) s t) :
    Goal G s t := p.pull G h

/- A red link between two pairs gives four possible extensions through
one untouched pair. If they all fail, the leftover edges close a blue six. -/
private theorem threePairs {s : Nat}
    (next : ∀ G : Game 8, G.red 1 2 → G.red 3 4 → Goal G s 6)
    (G : Game 8) (r12 : G.red 1 2) : Goal G s 6 := by
  rcases color G 0 5 (by decide) with r05|b05
  · exact transfer (renFor 8 0x76450123 0x76450123 (by decide)) G (next _ (G.rsymm _ _ r12) r05)
  · rcases color G 0 7 (by decide) with r07|b07
    · exact transfer (renFor 8 0x54670123 0x45760123 (by decide)) G (next _ (G.rsymm _ _ r12) r07)
    · rcases color G 3 4 (by decide) with r34|b34
      · exact next G r12 r34
      · rcases color G 3 6 (by decide) with r36|b36
        · exact transfer (renFor 8 0x54763210 0x54763210 (by decide)) G (next _ r12 r36)
        · exact Or.inr (cyc6 3 4 5 0 7 6 (by decide)
            b34 (paired G (by decide)).2 (G.bsymm _ _ b05) b07 (G.bsymm _ _ (paired G (by decide)).2) (G.bsymm _ _ b36))

private theorem prepare {s : Nat}
    (next : ∀ G : Game 8, G.red 1 2 → Goal G s 6)
    (G : Game 8) : Goal G s 6 := by
  rcases color G 0 5 (by decide) with r05|b05
  · exact transfer (renFor 8 0x76324501 0x76235401 (by decide)) G (next _ r05)
  · rcases color G 2 4 (by decide) with r24|b24
    · exact transfer (renFor 8 0x76105423 0x76320154 (by decide)) G (next _ r24)
    · rcases color G 1 3 (by decide) with r13|b13
      · exact transfer (renFor 8 0x76542310 0x76542310 (by decide)) G (next _ r13)
      · exact Or.inr (cyc6 1 0 5 4 2 3 (by decide)
          (G.bsymm _ _ (paired G (by decide)).2) b05 (G.bsymm _ _ (paired G (by decide)).2) (G.bsymm _ _ b24) (paired G (by decide)).2 (G.bsymm _ _ b13))

/-- A blue six-cycle or a path through three whole matched pairs.
The path case is expressed via its normalized continuation. -/
theorem reduce8 {s : Nat} (next : ∀G : Game 8, G.red 1 2 → G.red 3 4 → Goal G s 6)
    (G : Game 8) : Has 8 s G.red ∨ Has 8 6 G.blue :=
  prepare (threePairs next) G

/- The four-pair endpoint cases are proved first. A three-pair path
can then either be lengthened or closed in one of the two colors. -/
private theorem row66at4
    (G : Game 8) (r12 : G.red 1 2) (r34 : G.red 3 4) (r56 : G.red 5 6) : Goal G 6 6 := by
  rcases color G 0 5 (by decide) with r05|b05
  · exact Or.inl (cyc6 0 1 2 3 4 5 (by decide)
      (paired G (by decide)).1 r12 (paired G (by decide)).1 r34 (paired G (by decide)).1 (G.rsymm _ _ r05))
  · rcases color G 1 6 (by decide) with r16|b16
    · exact Or.inl (cyc6 1 2 3 4 5 6 (by decide)
        r12 (paired G (by decide)).1 r34 (paired G (by decide)).1 r56 (G.rsymm _ _ r16))
    · rcases color G 4 7 (by decide) with r47|b47
      · rcases color G 0 7 (by decide) with r07|b07
        · exact Or.inl (cyc6 0 1 2 3 4 7 (by decide)
            (paired G (by decide)).1 r12 (paired G (by decide)).1 r34 r47 (G.rsymm _ _ r07))
        · rcases color G 1 4 (by decide) with r14|b14
          · rcases color G 2 5 (by decide) with r25|b25
            · exact Or.inl (cyc6 2 1 4 7 6 5 (by decide)
                (G.rsymm _ _ r12) r14 r47 (G.rsymm _ _ (paired G (by decide)).1) (G.rsymm _ _ r56) (G.rsymm _ _ r25))
            · rcases color G 2 7 (by decide) with r27|b27
              · exact Or.inl (cyc6 2 1 4 5 6 7 (by decide)
                  (G.rsymm _ _ r12) r14 (paired G (by decide)).1 r56 (paired G (by decide)).1 (G.rsymm _ _ r27))
              · exact Or.inr (cyc6 2 5 0 1 6 7 (by decide)
                  b25 (G.bsymm _ _ b05) (paired G (by decide)).2 b16 (paired G (by decide)).2 (G.bsymm _ _ b27))
          · exact Or.inr (cyc6 1 6 7 0 5 4 (by decide)
              b16 (paired G (by decide)).2 (G.bsymm _ _ b07) b05 (G.bsymm _ _ (paired G (by decide)).2) (G.bsymm _ _ b14))
      · exact Or.inr (cyc6 4 5 0 1 6 7 (by decide)
          (paired G (by decide)).2 (G.bsymm _ _ b05) (paired G (by decide)).2 b16 (paired G (by decide)).2 (G.bsymm _ _ b47))

private theorem row66at3
    (G : Game 8) (r12 : G.red 1 2) (r34 : G.red 3 4) : Goal G 6 6 := by
  rcases color G 0 5 (by decide) with r05|b05
  · exact Or.inl (cyc6 0 1 2 3 4 5 (by decide)
      (paired G (by decide)).1 r12 (paired G (by decide)).1 r34 (paired G (by decide)).1 (G.rsymm _ _ r05))
  · rcases color G 0 6 (by decide) with r06|b06
    · exact transfer (renFor 8 0x76012345 0x76012345 (by decide)) G (row66at4 _ (G.rsymm _ _ r34) (G.rsymm _ _ r12) r06)
    · rcases color G 0 7 (by decide) with r07|b07
      · exact transfer (renFor 8 0x67012345 0x67012345 (by decide)) G (row66at4 _ (G.rsymm _ _ r34) (G.rsymm _ _ r12) r07)
      · rcases color G 5 7 (by decide) with r57|b57
        · exact transfer (renFor 8 0x67543210 0x67543210 (by decide)) G (row66at4 _ r12 r34 r57)
        · rcases color G 1 4 (by decide) with r14|b14
          · rcases color G 0 2 (by decide) with r02|b02
            · rcases color G 1 5 (by decide) with r15|b15
              · exact Or.inl (cyc6 1 0 2 3 4 5 (by decide)
                  (G.rsymm _ _ (paired G (by decide)).1) r02 (paired G (by decide)).1 r34 (paired G (by decide)).1 (G.rsymm _ _ r15))
              · rcases color G 4 6 (by decide) with r46|b46
                · rcases color G 4 7 (by decide) with r47|b47
                  · rcases color G 1 6 (by decide) with r16|b16
                    · exact Or.inl (cyc6 1 0 2 3 4 6 (by decide)
                        (G.rsymm _ _ (paired G (by decide)).1) r02 (paired G (by decide)).1 r34 r46 (G.rsymm _ _ r16))
                    · rcases color G 3 5 (by decide) with r35|b35
                      · exact Or.inl (cyc6 3 2 0 1 4 5 (by decide)
                          (G.rsymm _ _ (paired G (by decide)).1) (G.rsymm _ _ r02) (paired G (by decide)).1 r14 (paired G (by decide)).1 (G.rsymm _ _ r35))
                      · rcases color G 2 6 (by decide) with r26|b26
                        · exact Or.inl (cyc6 2 0 1 4 7 6 (by decide)
                            (G.rsymm _ _ r02) (paired G (by decide)).1 r14 r47 (G.rsymm _ _ (paired G (by decide)).1) (G.rsymm _ _ r26))
                        · exact Or.inr (cyc6 2 3 5 0 1 6 (by decide)
                            (paired G (by decide)).2 b35 (G.bsymm _ _ b05) (paired G (by decide)).2 b16 (G.bsymm _ _ b26))
                  · exact Or.inr (cyc6 4 5 1 0 6 7 (by decide)
                      (paired G (by decide)).2 (G.bsymm _ _ b15) (G.bsymm _ _ (paired G (by decide)).2) b06 (paired G (by decide)).2 (G.bsymm _ _ b47))
                · exact Or.inr (cyc6 4 5 1 0 7 6 (by decide)
                    (paired G (by decide)).2 (G.bsymm _ _ b15) (G.bsymm _ _ (paired G (by decide)).2) b07 (G.bsymm _ _ (paired G (by decide)).2) (G.bsymm _ _ b46))
            · rcases color G 3 5 (by decide) with r35|b35
              · rcases color G 3 6 (by decide) with r36|b36
                · rcases color G 2 4 (by decide) with r24|b24
                  · rcases color G 2 5 (by decide) with r25|b25
                    · exact transfer (renFor 8 0x76325410 0x76325410 (by decide)) G (row66at4 _ r14 (G.rsymm _ _ r25) r36)
                    · rcases color G 0 3 (by decide) with r03|b03
                      · exact Or.inl (cyc6 0 1 2 4 5 3 (by decide)
                          (paired G (by decide)).1 r12 r24 (paired G (by decide)).1 (G.rsymm _ _ r35) (G.rsymm _ _ r03))
                      · exact Or.inr (cyc6 0 6 7 5 2 3 (by decide)
                          b06 (paired G (by decide)).2 (G.bsymm _ _ b57) (G.bsymm _ _ b25) (paired G (by decide)).2 (G.bsymm _ _ b03))
                  · exact Or.inr (cyc6 2 0 6 7 5 4 (by decide)
                      (G.bsymm _ _ b02) b06 (paired G (by decide)).2 (G.bsymm _ _ b57) (G.bsymm _ _ (paired G (by decide)).2) (G.bsymm _ _ b24))
                · exact Or.inr (cyc6 3 2 0 5 7 6 (by decide)
                    (G.bsymm _ _ (paired G (by decide)).2) (G.bsymm _ _ b02) b05 b57 (G.bsymm _ _ (paired G (by decide)).2) (G.bsymm _ _ b36))
              · exact Or.inr (cyc6 3 2 0 6 7 5 (by decide)
                  (G.bsymm _ _ (paired G (by decide)).2) (G.bsymm _ _ b02) b06 (paired G (by decide)).2 (G.bsymm _ _ b57) (G.bsymm _ _ b35))
          · exact Or.inr (cyc6 1 0 6 7 5 4 (by decide)
              (G.bsymm _ _ (paired G (by decide)).2) b06 (paired G (by decide)).2 (G.bsymm _ _ b57) (G.bsymm _ _ (paired G (by decide)).2) (G.bsymm _ _ b14))

private theorem row76at4
    (G : Game 8) (r12 : G.red 1 2) (r34 : G.red 3 4) (r56 : G.red 5 6) : Goal G 7 6 := by
  rcases color G 0 6 (by decide) with r06|b06
  · exact Or.inl (cyc7 0 1 2 3 4 5 6 (by decide)
      (paired G (by decide)).1 r12 (paired G (by decide)).1 r34 (paired G (by decide)).1 r56 (G.rsymm _ _ r06))
  · rcases color G 1 7 (by decide) with r17|b17
    · exact Or.inl (cyc7 1 2 3 4 5 6 7 (by decide)
        r12 (paired G (by decide)).1 r34 (paired G (by decide)).1 r56 (paired G (by decide)).1 (G.rsymm _ _ r17))
    · rcases color G 1 6 (by decide) with r16|b16
      · rcases color G 0 2 (by decide) with r02|b02
        · exact Or.inl (cyc7 0 1 6 5 4 3 2 (by decide)
            (paired G (by decide)).1 r16 (G.rsymm _ _ r56) (G.rsymm _ _ (paired G (by decide)).1) (G.rsymm _ _ r34) (G.rsymm _ _ (paired G (by decide)).1) (G.rsymm _ _ r02))
        · rcases color G 1 3 (by decide) with r13|b13
          · rcases color G 3 6 (by decide) with r36|b36
            · rcases color G 2 7 (by decide) with r27|b27
              · exact Or.inl (cyc7 2 1 3 4 5 6 7 (by decide)
                  (G.rsymm _ _ r12) r13 r34 (paired G (by decide)).1 r56 (paired G (by decide)).1 (G.rsymm _ _ r27))
              · rcases color G 0 4 (by decide) with r04|b04
                · exact Or.inl (cyc7 0 1 2 3 6 5 4 (by decide)
                    (paired G (by decide)).1 r12 (paired G (by decide)).1 r36 (G.rsymm _ _ r56) (G.rsymm _ _ (paired G (by decide)).1) (G.rsymm _ _ r04))
                · rcases color G 2 5 (by decide) with r25|b25
                  · rcases color G 3 7 (by decide) with r37|b37
                    · exact Or.inl (cyc7 3 4 5 2 1 6 7 (by decide)
                        r34 (paired G (by decide)).1 (G.rsymm _ _ r25) (G.rsymm _ _ r12) r16 (paired G (by decide)).1 (G.rsymm _ _ r37))
                    · rcases color G 5 7 (by decide) with r57|b57
                      · exact Or.inl (cyc7 5 4 3 2 1 6 7 (by decide)
                          (G.rsymm _ _ (paired G (by decide)).1) (G.rsymm _ _ r34) (G.rsymm _ _ (paired G (by decide)).1) (G.rsymm _ _ r12) r16 (paired G (by decide)).1 (G.rsymm _ _ r57))
                      · exact Or.inr (cyc6 5 4 0 2 3 7 (by decide)
                          (G.bsymm _ _ (paired G (by decide)).2) (G.bsymm _ _ b04) b02 (paired G (by decide)).2 b37 (G.bsymm _ _ b57))
                  · exact Or.inr (cyc6 2 7 1 0 4 5 (by decide)
                      b27 (G.bsymm _ _ b17) (G.bsymm _ _ (paired G (by decide)).2) b04 (paired G (by decide)).2 (G.bsymm _ _ b25))
            · exact Or.inr (cyc6 3 2 0 1 7 6 (by decide)
                (G.bsymm _ _ (paired G (by decide)).2) (G.bsymm _ _ b02) (paired G (by decide)).2 b17 (G.bsymm _ _ (paired G (by decide)).2) (G.bsymm _ _ b36))
          · exact Or.inr (cyc6 1 7 6 0 2 3 (by decide)
              b17 (G.bsymm _ _ (paired G (by decide)).2) (G.bsymm _ _ b06) b02 (paired G (by decide)).2 (G.bsymm _ _ b13))
      · rcases color G 1 3 (by decide) with r13|b13
        · rcases color G 0 7 (by decide) with r07|b07
          · exact Or.inl (cyc7 0 1 3 4 5 6 7 (by decide)
              (paired G (by decide)).1 r13 r34 (paired G (by decide)).1 r56 (paired G (by decide)).1 (G.rsymm _ _ r07))
          · rcases color G 2 7 (by decide) with r27|b27
            · exact Or.inl (cyc7 2 1 3 4 5 6 7 (by decide)
                (G.rsymm _ _ r12) r13 r34 (paired G (by decide)).1 r56 (paired G (by decide)).1 (G.rsymm _ _ r27))
            · rcases color G 3 6 (by decide) with r36|b36
              · rcases color G 0 3 (by decide) with r03|b03
                · rcases color G 2 6 (by decide) with r26|b26
                  · exact Or.inl (cyc7 2 1 0 3 4 5 6 (by decide)
                      (G.rsymm _ _ r12) (G.rsymm _ _ (paired G (by decide)).1) r03 r34 (paired G (by decide)).1 r56 (G.rsymm _ _ r26))
                  · rcases color G 3 7 (by decide) with r37|b37
                    · rcases color G 0 4 (by decide) with r04|b04
                      · exact Or.inl (cyc7 0 1 2 3 6 5 4 (by decide)
                          (paired G (by decide)).1 r12 (paired G (by decide)).1 r36 (G.rsymm _ _ r56) (G.rsymm _ _ (paired G (by decide)).1) (G.rsymm _ _ r04))
                      · rcases color G 1 4 (by decide) with r14|b14
                        · exact Or.inl (cyc7 1 0 3 7 6 5 4 (by decide)
                            (G.rsymm _ _ (paired G (by decide)).1) r03 r37 (G.rsymm _ _ (paired G (by decide)).1) (G.rsymm _ _ r56) (G.rsymm _ _ (paired G (by decide)).1) (G.rsymm _ _ r14))
                        · exact Or.inr (cyc6 1 6 2 7 0 4 (by decide)
                            b16 (G.bsymm _ _ b26) b27 (G.bsymm _ _ b07) b04 (G.bsymm _ _ b14))
                    · exact Or.inr (cyc6 3 2 6 0 1 7 (by decide)
                        (G.bsymm _ _ (paired G (by decide)).2) b26 (G.bsymm _ _ b06) (paired G (by decide)).2 b17 (G.bsymm _ _ b37))
                · exact Or.inr (cyc6 0 1 6 7 2 3 (by decide)
                    (paired G (by decide)).2 b16 (paired G (by decide)).2 (G.bsymm _ _ b27) (paired G (by decide)).2 (G.bsymm _ _ b03))
              · exact Or.inr (cyc6 3 2 7 0 1 6 (by decide)
                  (G.bsymm _ _ (paired G (by decide)).2) b27 (G.bsymm _ _ b07) (paired G (by decide)).2 b16 (G.bsymm _ _ b36))
        · rcases color G 0 2 (by decide) with r02|b02
          · rcases color G 0 7 (by decide) with r07|b07
            · exact Or.inl (cyc7 0 2 3 4 5 6 7 (by decide)
                r02 (paired G (by decide)).1 r34 (paired G (by decide)).1 r56 (paired G (by decide)).1 (G.rsymm _ _ r07))
            · rcases color G 2 6 (by decide) with r26|b26
              · rcases color G 0 3 (by decide) with r03|b03
                · exact Or.inl (cyc7 0 1 2 6 5 4 3 (by decide)
                    (paired G (by decide)).1 r12 r26 (G.rsymm _ _ r56) (G.rsymm _ _ (paired G (by decide)).1) (G.rsymm _ _ r34) (G.rsymm _ _ r03))
                · rcases color G 2 7 (by decide) with r27|b27
                  · rcases color G 0 4 (by decide) with r04|b04
                    · exact Or.inl (cyc7 0 1 2 7 6 5 4 (by decide)
                        (paired G (by decide)).1 r12 r27 (G.rsymm _ _ (paired G (by decide)).1) (G.rsymm _ _ r56) (G.rsymm _ _ (paired G (by decide)).1) (G.rsymm _ _ r04))
                    · rcases color G 4 6 (by decide) with r46|b46
                      · rcases color G 1 5 (by decide) with r15|b15
                        · exact Or.inl (cyc7 1 0 2 3 4 6 5 (by decide)
                            (G.rsymm _ _ (paired G (by decide)).1) r02 (paired G (by decide)).1 r34 r46 (G.rsymm _ _ r56) (G.rsymm _ _ r15))
                        · exact Or.inr (cyc6 1 6 7 0 4 5 (by decide)
                            b16 (paired G (by decide)).2 (G.bsymm _ _ b07) b04 (paired G (by decide)).2 (G.bsymm _ _ b15))
                      · exact Or.inr (cyc6 4 0 3 1 7 6 (by decide)
                          (G.bsymm _ _ b04) b03 (G.bsymm _ _ b13) b17 (G.bsymm _ _ (paired G (by decide)).2) (G.bsymm _ _ b46))
                  · exact Or.inr (cyc6 2 3 0 1 6 7 (by decide)
                      (paired G (by decide)).2 (G.bsymm _ _ b03) (paired G (by decide)).2 b16 (paired G (by decide)).2 (G.bsymm _ _ b27))
              · exact Or.inr (cyc6 2 3 1 0 7 6 (by decide)
                  (paired G (by decide)).2 (G.bsymm _ _ b13) (G.bsymm _ _ (paired G (by decide)).2) b07 (G.bsymm _ _ (paired G (by decide)).2) (G.bsymm _ _ b26))
          · exact Or.inr (cyc6 0 6 7 1 3 2 (by decide)
              b06 (paired G (by decide)).2 (G.bsymm _ _ b17) b13 (G.bsymm _ _ (paired G (by decide)).2) (G.bsymm _ _ b02))

private theorem row76at3
    (G : Game 8) (r12 : G.red 1 2) (r34 : G.red 3 4) : Goal G 7 6 := by
  rcases color G 0 6 (by decide) with r06|b06
  · exact transfer (renFor 8 0x76012345 0x76012345 (by decide)) G (row76at4 _ (G.rsymm _ _ r34) (G.rsymm _ _ r12) r06)
  · rcases color G 0 7 (by decide) with r07|b07
    · exact transfer (renFor 8 0x67012345 0x67012345 (by decide)) G (row76at4 _ (G.rsymm _ _ r34) (G.rsymm _ _ r12) r07)
    · rcases color G 5 6 (by decide) with r56|b56
      · exact row76at4 G r12 r34 r56
      · rcases color G 1 4 (by decide) with r14|b14
        · rcases color G 5 7 (by decide) with r57|b57
          · exact transfer (renFor 8 0x67543210 0x67543210 (by decide)) G (row76at4 _ r12 r34 r57)
          · rcases color G 0 5 (by decide) with r05|b05
            · rcases color G 1 6 (by decide) with r16|b16
              · exact transfer (renFor 8 0x76105432 0x76321054 (by decide)) G (row76at4 _ r34 (G.rsymm _ _ r05) r16)
              · rcases color G 4 6 (by decide) with r46|b46
                · exact transfer (renFor 8 0x76450123 0x76450123 (by decide)) G (row76at4 _ (G.rsymm _ _ r12) r05 r46)
                · exact Or.inr (cyc6 4 5 7 0 1 6 (by decide)
                    (paired G (by decide)).2 b57 (G.bsymm _ _ b07) (paired G (by decide)).2 b16 (G.bsymm _ _ b46))
            · rcases color G 0 2 (by decide) with r02|b02
              · rcases color G 1 6 (by decide) with r16|b16
                · exact transfer (renFor 8 0x76102345 0x76012354 (by decide)) G (row76at4 _ (G.rsymm _ _ r34) (G.rsymm _ _ r02) r16)
                · rcases color G 4 6 (by decide) with r46|b46
                  · rcases color G 4 7 (by decide) with r47|b47
                    · rcases color G 1 7 (by decide) with r17|b17
                      · exact Or.inl (cyc7 1 0 2 3 4 6 7 (by decide)
                          (G.rsymm _ _ (paired G (by decide)).1) r02 (paired G (by decide)).1 r34 r46 (paired G (by decide)).1 (G.rsymm _ _ r17))
                      · rcases color G 3 5 (by decide) with r35|b35
                        · exact transfer (renFor 8 0x76453210 0x76453210 (by decide)) G (row76at4 _ r12 r35 r46)
                        · rcases color G 3 6 (by decide) with r36|b36
                          · exact Or.inl (cyc7 3 2 0 1 4 7 6 (by decide)
                              (G.rsymm _ _ (paired G (by decide)).1) (G.rsymm _ _ r02) (paired G (by decide)).1 r14 r47 (G.rsymm _ _ (paired G (by decide)).1) (G.rsymm _ _ r36))
                          · exact Or.inr (cyc6 3 5 0 1 7 6 (by decide)
                              b35 (G.bsymm _ _ b05) (paired G (by decide)).2 b17 (G.bsymm _ _ (paired G (by decide)).2) (G.bsymm _ _ b36))
                    · exact Or.inr (cyc6 4 5 0 1 6 7 (by decide)
                        (paired G (by decide)).2 (G.bsymm _ _ b05) (paired G (by decide)).2 b16 (paired G (by decide)).2 (G.bsymm _ _ b47))
                  · exact Or.inr (cyc6 4 5 7 0 1 6 (by decide)
                      (paired G (by decide)).2 b57 (G.bsymm _ _ b07) (paired G (by decide)).2 b16 (G.bsymm _ _ b46))
              · rcases color G 3 5 (by decide) with r35|b35
                · rcases color G 3 6 (by decide) with r36|b36
                  · rcases color G 2 4 (by decide) with r24|b24
                    · rcases color G 3 7 (by decide) with r37|b37
                      · rcases color G 2 5 (by decide) with r25|b25
                        · exact transfer (renFor 8 0x76325410 0x76325410 (by decide)) G (row76at4 _ r14 (G.rsymm _ _ r25) r36)
                        · rcases color G 1 6 (by decide) with r16|b16
                          · exact Or.inl (cyc7 1 2 4 5 3 7 6 (by decide)
                              r12 r24 (paired G (by decide)).1 (G.rsymm _ _ r35) r37 (G.rsymm _ _ (paired G (by decide)).1) (G.rsymm _ _ r16))
                          · exact Or.inr (cyc6 1 0 2 5 7 6 (by decide)
                              (G.bsymm _ _ (paired G (by decide)).2) b02 b25 b57 (G.bsymm _ _ (paired G (by decide)).2) (G.bsymm _ _ b16))
                      · exact Or.inr (cyc6 3 2 0 5 6 7 (by decide)
                          (G.bsymm _ _ (paired G (by decide)).2) (G.bsymm _ _ b02) b05 b56 (paired G (by decide)).2 (G.bsymm _ _ b37))
                    · exact Or.inr (cyc6 2 0 6 7 5 4 (by decide)
                        (G.bsymm _ _ b02) b06 (paired G (by decide)).2 (G.bsymm _ _ b57) (G.bsymm _ _ (paired G (by decide)).2) (G.bsymm _ _ b24))
                  · exact Or.inr (cyc6 3 2 0 5 7 6 (by decide)
                      (G.bsymm _ _ (paired G (by decide)).2) (G.bsymm _ _ b02) b05 b57 (G.bsymm _ _ (paired G (by decide)).2) (G.bsymm _ _ b36))
                · exact Or.inr (cyc6 3 2 0 6 7 5 (by decide)
                    (G.bsymm _ _ (paired G (by decide)).2) (G.bsymm _ _ b02) b06 (paired G (by decide)).2 (G.bsymm _ _ b57) (G.bsymm _ _ b35))
        · exact Or.inr (cyc6 1 0 7 6 5 4 (by decide)
            (G.bsymm _ _ (paired G (by decide)).2) b07 (G.bsymm _ _ (paired G (by decide)).2) (G.bsymm _ _ b56) (G.bsymm _ _ (paired G (by decide)).2) (G.bsymm _ _ b14))

/- On three pairs, only the normalized two-link path remains. -/
private theorem row55at3
    (G : Game 6) (r12 : G.red 1 2) (r34 : G.red 3 4) : Goal G 5 5 := by
  rcases color G 0 4 (by decide) with r04|b04
  · exact Or.inl (cyc5 0 1 2 3 4 (by decide)
      (paired G (by decide)).1 r12 (paired G (by decide)).1 r34 (G.rsymm _ _ r04))
  · rcases color G 1 5 (by decide) with r15|b15
    · exact Or.inl (cyc5 1 2 3 4 5 (by decide)
        r12 (paired G (by decide)).1 r34 (paired G (by decide)).1 (G.rsymm _ _ r15))
    · rcases color G 1 4 (by decide) with r14|b14
      · rcases color G 0 2 (by decide) with r02|b02
        · exact Or.inl (cyc5 0 1 4 3 2 (by decide)
            (paired G (by decide)).1 r14 (G.rsymm _ _ r34) (G.rsymm _ _ (paired G (by decide)).1) (G.rsymm _ _ r02))
        · rcases color G 3 5 (by decide) with r35|b35
          · exact Or.inl (cyc5 3 2 1 4 5 (by decide)
              (G.rsymm _ _ (paired G (by decide)).1) (G.rsymm _ _ r12) r14 (paired G (by decide)).1 (G.rsymm _ _ r35))
          · exact Or.inr (cyc5 3 2 0 1 5 (by decide)
              (G.bsymm _ _ (paired G (by decide)).2) (G.bsymm _ _ b02) (paired G (by decide)).2 b15 (G.bsymm _ _ b35))
      · rcases color G 1 3 (by decide) with r13|b13
        · rcases color G 0 5 (by decide) with r05|b05
          · exact Or.inl (cyc5 0 1 3 4 5 (by decide)
              (paired G (by decide)).1 r13 r34 (paired G (by decide)).1 (G.rsymm _ _ r05))
          · rcases color G 2 5 (by decide) with r25|b25
            · exact Or.inl (cyc5 2 1 3 4 5 (by decide)
                (G.rsymm _ _ r12) r13 r34 (paired G (by decide)).1 (G.rsymm _ _ r25))
            · rcases color G 2 4 (by decide) with r24|b24
              · rcases color G 0 2 (by decide) with r02|b02
                · exact Or.inl (cyc5 0 1 3 4 2 (by decide)
                    (paired G (by decide)).1 r13 r34 (G.rsymm _ _ r24) (G.rsymm _ _ r02))
                · exact Or.inr (cyc5 0 1 4 5 2 (by decide)
                    (paired G (by decide)).2 b14 (paired G (by decide)).2 (G.bsymm _ _ b25) (G.bsymm _ _ b02))
              · exact Or.inr (cyc5 2 5 0 1 4 (by decide)
                  b25 (G.bsymm _ _ b05) (paired G (by decide)).2 b14 (G.bsymm _ _ b24))
        · rcases color G 2 4 (by decide) with r24|b24
          · rcases color G 0 3 (by decide) with r03|b03
            · exact Or.inl (cyc5 0 1 2 4 3 (by decide)
                (paired G (by decide)).1 r12 r24 (G.rsymm _ _ r34) (G.rsymm _ _ r03))
            · exact Or.inr (cyc5 0 4 5 1 3 (by decide)
                b04 (paired G (by decide)).2 (G.bsymm _ _ b15) b13 (G.bsymm _ _ b03))
          · exact Or.inr (cyc5 2 3 1 0 4 (by decide)
              (paired G (by decide)).2 (G.bsymm _ _ b13) (G.bsymm _ _ (paired G (by decide)).2) b04 (G.bsymm _ _ b24))

private theorem firstLink (G : Game 6) (r12 : G.red 1 2) : Goal G 5 5 := by
  rcases color G 3 4 (by decide) with r34|b34
  · exact row55at3 G r12 r34
  rcases color G 0 5 (by decide) with r05|b05
  · exact transfer (renFor 6 0x321054 0x105432 (by decide)) G
      (row55at3 _ (G.rsymm _ _ r05) r12)
  · have h : Goal G.swap 5 5 := transfer (renFor 6 0x105432 0x321054 (by decide)) G.swap
      (row55at3 _ b34 (G.bsymm _ _ b05))
    exact Or.symm h

end PairBases

/-- Among the three ordinary links 12, 34, 50 in an alternating
hexagon, two have the same color. Rotate by whole pairs to align them. -/
theorem seed55 (G : Game 6) : Has 6 5 G.red ∨ Has 6 5 G.blue := by
  rcases G.cover 1 2 (by decide) (by decide) (by decide) with r|b
  · exact PairBases.firstLink G r
  · exact Or.symm (PairBases.firstLink G.swap b)

theorem five_row {t : Nat} (ht : 5≤t) : Exact 5 t (t+1) := by
  refine Short.row (.inr rfl) ?_ ht
  intro b low high
  rw [show b=5 by omega]
  exact seed55


theorem seed66 (G : Game 8) : Has 8 6 G.red ∨ Has 8 6 G.blue :=
  PairBases.reduce8 PairBases.row66at3 G

theorem seed67 (G : Game 8) : Has 8 6 G.red ∨ Has 8 7 G.blue :=
  (PairBases.reduce8 PairBases.row76at3 G.swap).symm

end WildCycles

namespace WildCycles

theorem six_six : Exact 6 6 8 := exact_of_upper (by decide) (by decide) seed66
theorem six_seven : Exact 6 7 8 := exact_of_upper (by decide) (by decide) seed67

end WildCycles

namespace WildCycles
variable {s t : Nat}

/-- All of the row with shorter cycle six, including the diagonal. -/
theorem six_row (ht : 6 ≤ t) : Exact 6 t (target 6 t) := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases small : t = 6 ∨ t = 7
    · rcases small with rfl|rfl
      · exact six_six
      · exact six_seven
    apply exact_of_upper (by omega) ht
    exact lift_off (by omega) (by omega) (ih (t-1) (by omega) (by omega)).1 (six_step (by omega))

end WildCycles
