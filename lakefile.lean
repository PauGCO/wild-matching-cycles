import Lake
open Lake DSL
package wildCycles where
  version := v!"2.0.1"

/-- Compile in a clean directory and check the statement and axioms. -/
script verify do
  let child ← IO.Process.spawn { cmd := "bash", args := #["verify.sh"] }
  child.wait
