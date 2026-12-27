# Verification record for v2.0.1

The patch keeps all 240 files in `src/`, the review statement and the main verification script byte-for-byte identical to v2.0.0. The earlier full build record is preserved below. The v2.0.1 checks are recorded in [Patch-2.0.1.txt](Patch-2.0.1.txt).

- For the core, we checked the source files against the frozen manifest, matched the source and dependency fingerprints for the existing compiled objects, then ran `leanchecker --fresh -v FormulaXVII` over the 240 modules. We also reran the statement, witness and matching checks. The core replay reuses verified build objects.
- For the independent lower-bound supplement, `bash audit/check-flexible.sh` builds WMCore and FlexibleLower from source in an empty temporary directory and runs `leanchecker --fresh -v FlexibleLower`. The public theorem imports neither the supplement nor the audit scripts.

## Original v2.0.0 build records

The 240 proof modules are byte-for-byte identical to the verified second working copy. Publication updates the package version, documentation and file manifest.

The two earlier directories were kept separate. Their original SHA-256 manifests were verified, with 1,036 entries for v1.0.0 and 459 for the intermediate copy. Metrics.txt compares each with the present copy. The digest of the intermediate copy archive is included there to identify the recovery point.

### Main proof

The verification command was `REPLAY=1 JOBS=6 bash verify.sh` with Lean 4.28.0. The comparison of public definitions and the finite conclusion runs before compilation. The original ReviewStatement.lean was kept byte for byte.

Build.txt is the output of this run. Each of the 240 Lean modules in src was compiled from source into an initially empty temporary directory with one Lean thread, asynchronous elaboration disabled and warnings treated as errors. Only this object directory was set as the project search path. The source digests were fixed before this run and checked again afterwards. All 240 modules are in the import closure of FormulaXVII. No previous project artifacts or external proof trees were used.

The script checks the reported axioms for WildCycles.Finish.finite. It also checks the seven-vertex witness, the review statements and the implications for three labels and a prescribed matching, compiling them against the fresh proof. Finally, `leanchecker --fresh -v FormulaXVII` replays the imported declarations in a fresh environment. This uses the Lean kernel again. It does not substitute for external review of the definitions or the mathematical argument.

### Separate tests

Audit.txt records the isolated audit, 378 numerical comparisons, four rejected mutations and the comparison with the source of v1.0.0. The comparison count is two models times nine orders from zero to eight times 21 ordered targets with 3 ≤ s ≤ t ≤ 8. The optional enumeration has no role in the Lean proof. The numerical expression for ordinary Ramsey numbers is an input to a supplementary comparison. The main result does not assume the classical cycle Ramsey theorem.
