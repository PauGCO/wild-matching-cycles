# Verification record for v2.0.2

[Patch-2.0.2.txt](Patch-2.0.2.txt) records this build and the supplementary checks. The older logs below describe earlier snapshots. Each release has its own `SHA256SUMS`. To reproduce the checks, start with a clean copy of this version and Lean 4.28.0.

```bash
sha256sum -c SHA256SUMS
REPLAY=1 JOBS=5 bash verify.sh
bash audit/check-flexible.sh
sh audit/run.sh
python3 audit/negative.py
python3 checks/metrics.py
```

For the additional historical comparison, run `python3 audit/check-source.py /path/to/v1.0.0` on an unmodified copy of the original release. The enumeration requires a C++17 compiler. The proof and kernel replay use only the standard Lean distribution, Python and shell utilities.

## What was checked

1. **Statement.** The text check compares the active `Claim` with the quantified conclusion of `finite`. It also checks the v2.0.1 SHA-256 digests of `audit/Statement.lean`, `src/FiniteXVII.lean`, `src/FormulaXVII.lean` and `ReviewStatement.lean`. The four tests in [test_boundary.py](../checks/test_boundary.py) exercise single and simultaneous changes. Separately, [connect.sh](../audit/connect.sh) asks Lean to accept the actual proof at the type of the active claim and to derive the three-label and prescribed-matching results.
2. **Proof.** Each of the 240 modules was compiled in dependency order into an initially empty directory. Warnings were treated as errors. The search path for project objects contained only that directory. The script checked the axiom report for `WildCycles.Finish.finite`, the seven-vertex example and the review statements, then ran `leanchecker --fresh -v FormulaXVII`. Source hashes were compared before and after the run.
3. **Supplement.** The separate lower-bound script built `WMCore` and `FlexibleLower` in another empty directory, checked the axiom reports for its three theorems and replayed the supplement with `leanchecker --fresh`.
4. **Small orders.** The isolated audit regenerated the stored enumeration and tested 378 combinations of models, orders and target lengths. Four negative controls tested the translation between the two representations.

The text check is a regression test for these particular source files. Lean checks the mathematical implication. Kernel replay uses Lean's own kernel again. The results are open to independent mathematical review.

## Source changes relative to v2.0.1

The parent revision is [37df6f827e68](https://github.com/PauGCO/wild-matching-cycles/commit/37df6f827e6860f2d97b2a2a18bbd7fb43bde77e). Of the 240 modules, 236 are byte-for-byte identical. The imports are unchanged.

- [DisjointEndXI.lean](../src/DisjointEndXI.lean) drops an unused membership premise in `Track.two_cliques`. The caller now names the vertex explicitly.
- [NextWalks.lean](../src/NextWalks.lean) drops one unused edge premise from each of `Split.Next.bothLong` and `Split.Next.twoV`. [NextPaths.lean](../src/NextPaths.lean) updates the two calls.
- [WMCore.lean](../src/WMCore.lean) changes only the opening comment. Symmetry holds globally in the internal model.
- Outside the 240 proof modules, [FixedMatching.lean](../audit/FixedMatching.lean) drops an unused inequality from the private helper `extend` and updates its two calls.

## Historical v2.0.1 checks

The v2.0.1 patch kept all 240 files in `src/`, the review statement and the main verification script byte-for-byte identical to v2.0.0. The earlier full build record is preserved below. The v2.0.1 checks are recorded in [Patch-2.0.1.txt](Patch-2.0.1.txt).

- For the core, we checked the source files against the frozen manifest, matched the source and dependency fingerprints for the existing compiled objects, then ran `leanchecker --fresh -v FormulaXVII` over the 240 modules. We also reran the statement, witness and matching checks. The core replay reuses verified build objects.
- For the independent lower-bound supplement, `bash audit/check-flexible.sh` builds WMCore and FlexibleLower from source in an empty temporary directory and runs `leanchecker --fresh -v FlexibleLower`. The public theorem imports neither the supplement nor the audit scripts.

## Original v2.0.0 build records

In v2.0.0 the 240 proof modules were byte-for-byte identical to the verified second working copy. Publication updates the package version, documentation and file manifest.

The two earlier directories were kept separate. Their original SHA-256 manifests were verified, with 1,036 entries for v1.0.0 and 459 for the intermediate copy. Metrics.txt compares each with v2.0.0. The digest of the intermediate copy archive is included there to identify the recovery point.

### Main proof

The verification command was `REPLAY=1 JOBS=6 bash verify.sh` with Lean 4.28.0. The comparison of public definitions and the finite conclusion runs before compilation. The original ReviewStatement.lean was kept byte for byte.

Build.txt is the output of this run. Each of the 240 Lean modules in src was compiled from source into an initially empty temporary directory with one Lean thread, asynchronous elaboration disabled and warnings treated as errors. Only this object directory was set as the project search path. The source digests were fixed before this run and checked again afterwards. All 240 modules are in the import closure of FormulaXVII. No previous project artifacts or external proof trees were used.

The script checks the reported axioms for WildCycles.Finish.finite. It also checks the seven-vertex witness, the review statements and the implications for three labels and a prescribed matching, compiling them against the fresh proof. Finally, `leanchecker --fresh -v FormulaXVII` replays the imported declarations in a fresh environment. This uses the Lean kernel again. It does not substitute for external review of the definitions or the mathematical argument.

### Separate tests

Audit.txt records the isolated audit, 378 numerical comparisons, four rejected mutations and the comparison with the source of v1.0.0. The comparison count is two models times nine orders from zero to eight times 21 ordered targets with 3 ≤ s ≤ t ≤ 8. The optional enumeration has no role in the Lean proof. The numerical expression for ordinary Ramsey numbers is an input to a supplementary comparison. The main result does not assume the classical cycle Ramsey theorem.
