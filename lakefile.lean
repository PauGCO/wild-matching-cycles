import Lake
open Lake DSL
package wildCycles where
  version := v!"1.0.0"

/-- Run the full certificate decoder, Lean compiler, controls and audit. -/
script verify do
  let child ← IO.Process.spawn { cmd := "bash", args := #["verify.sh"] }
  child.wait
