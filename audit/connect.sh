#!/bin/sh
set -eu
cd "$(dirname "$0")"
{
  echo 'import FormulaXVII'
  echo 'set_option autoImplicit false'
  sed -n '/^namespace WildCycles.Finish$/,$p' Statement.lean
  sed -n '/^namespace DefinitionAudit$/,$p' ThreeColours.lean
  sed -n '/^namespace DefinitionAudit$/,$p' Count.lean
  echo 'example : WildCycles.Finish.Claim := WildCycles.Finish.finite'
  echo 'theorem threeLabelThreshold : DefinitionAudit.Target := DefinitionAudit.final_equivalence.mp WildCycles.Finish.finite'
  echo '#print axioms threeLabelThreshold'
  sed -n '/^namespace FixedMatching$/,$p' FixedMatching.lean
  cat <<'LEAN'
open WildCycles.FiniteBoard
theorem anyMaximum {s t l : Nat} (hs : 3 ≤ s) (ht : s ≤ t)
    (hl : l < (if s=3 ∧ t=3 then 5
      else if s=t ∧ s%3=0 then 4*((s+2)/3)
      else t+(s+2)/3-1))
    (M : Edges l) (H : FixedMatching.Maximum M) :
    ∃ R B : Edges l, Colouring R B ∧ (∀ x y, (R x y ∧ B x y) ↔ M x y) ∧
        ¬ Cycle s R ∧ ¬ Cycle t B :=
  FixedMatching.prescribed (WildCycles.Finish.finite s t hs ht) hl H
#print axioms anyMaximum
LEAN
} | lean --stdin -j1 -DElab.async=false -DwarningAsError=true
