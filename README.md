# Wild-matching Ramsey numbers for cycles

**v2.0.2 · Lean 4 proof for independent review · 27 December 2026**

[Read the 19-page guide](Proof-guide.pdf) · [Check the public theorem](src/FormulaXVII.lean) · [Verify the proof](#how-to-verify) · [Licenses](#licenses)

The proof contains 28,282 lines in 240 modules. This patch strengthens the statement checks and removes four redundant hypotheses from internal and supplementary lemmas. The public theorem, finite graph definitions and [review statement](ReviewStatement.lean) are unchanged from [v2.0.1](https://github.com/PauGCO/wild-matching-cycles/tree/v2.0.1).

Pau Gallego Chacón initiated and directed the project and is the contact for review. OpenAI's ChatGPT and Codex developed the mathematical argument, formalization, reductions and tests, and drafted the explanatory material. The project makes no claim of priority or independent peer review.

## What Lean proves

Give the edges of a maximum matching in a complete graph both colors. Give every remaining edge exactly one of red and blue. Let 3 ≤ s ≤ t and k = ⌈s/3⌉. The least order forcing a red s-cycle or a blue t-cycle is

- 5 for s = t = 3
- 4k for s = t = 3k with k ≥ 2
- t + k − 1 otherwise

[FiniteXVII.lean](src/FiniteXVII.lean) gives the finite-vertex model. A cycle is injective and includes the edge returning to the first vertex. The public theorem [WildCycles.Finish.finite](src/FormulaXVII.lean) quantifies over all legal colorings at the stated order. For every smaller order there is a legal avoiding coloring. The definitions through `Sharp` and the public theorem signature match v1.0.0.

The supplementary lemma [FixedMatching.prescribed](audit/FixedMatching.lean) also proves that the matching at a smaller order can be specified in advance. The check [connect.sh](audit/connect.sh) instantiates this lemma with the actual theorem. It also derives the three-label version using an explicit count of wild edges. The supplemental lemmas are separate from the proof of the public theorem.

## Lower-bound construction clarification

For the ordinary lower bound, take consecutive parts X and Y of sizes t − 1 and k − 1. Pair consecutive vertices starting at 0. At most one matched edge crosses the cut. Ordinary edges inside X are blue and ordinary edges between the parts are red. Each matched edge retains both colors.

**Ordinary edges within Y can be colored independently.** The proof of Theorem 4.1 in [Crawford et al.](https://arxiv.org/abs/2612.40025) and the v2.0.0 guide use blue. The Lean construction [splitGame](src/WMCore.lean) uses red. A blue cycle cannot cross the cut twice, and a red cycle has at most two consecutive vertices in X between visits to Y. Page 2 of the [guide](Proof-guide.pdf) gives the common argument. The file [WMCore.lean](src/WMCore.lean) gives the ordinary and diagonal lower bounds. [WMSmall.lean](src/WMSmall.lean) proves the exceptional value for two triangles.

[FlexibleLower.lean](audit/FlexibleLower.lean) proves the general statement (`avoids`), checks both choices (`bothConstructions`) and exhibits the difference on edge 10–12 for (s, t) = (10, 11) (`edgeDifference`). The main theorem does not depend on these lemmas.

To check the supplement separately, run the following command from the repository root. It builds WMCore and the supplement in a temporary directory, checks the axiom reports and runs a fresh kernel replay.

```bash
bash audit/check-flexible.sh
```

## How to verify

Use the standard Lean 4.28.0 distribution, Python 3.10 or later and Bash. No Mathlib dependency, downloaded proof data, precompiled project artifacts or certificate decoder is required. With the pinned Lean toolchain installed, run from this directory.

```bash
sha256sum -c SHA256SUMS
JOBS=2 bash verify.sh
```

Use `REPLAY=1 JOBS=2 bash verify.sh` to additionally replay the theorem with its entire dependency closure in a fresh Lean environment. This is a second use of the Lean kernel, so it does not constitute an independent implementation of a proof checker.

The quick check compares the active `Claim` in [Statement.lean](audit/Statement.lean) with the type of `finite`. It also checks the hashes of four frozen files. [Four regression tests](checks/test_boundary.py) exercise this check on temporary copies. Lean separately checks that the actual theorem has the required type.

The same standard verification can be invoked via `lake run verify`. The script compiles every module under src into an empty temporary directory, treats warnings as errors, checks the final dependencies and runs the statement, matching and seven-vertex tests. JOBS controls the maximum number of simultaneous Lean processes. The files are arranged by imports, so some parts build sequentially. The baseline uses the same module names. Never put its object files on the search path for this proof.

For the optional independent enumeration use a C++17 compiler and run these additional commands.

```bash
sh audit/run.sh
python3 audit/negative.py
python3 checks/metrics.py
```

To compare with a separate unmodified v1.0.0 checkout, pass its root to `python3 audit/check-source.py` and to `python3 checks/metrics.py`. The first checks the baseline hashes and statement. The second reports the size comparison.

## What changed

### Patch v2.0.2

- The previous quick text check could accept a change to the active proposition because it compared a commented signature. The Lean check already rejected that change. Both checks now reject it.
- The auxiliary signatures of `Track.two_cliques`, `Split.Next.bothLong`, `Split.Next.twoV` and the private `FixedMatching.extend` each drop one unused premise. Calls have been updated. The comment in [WMCore.lean](src/WMCore.lean) clarifies where symmetry, coverage and double coloring are required.
- The guide identifies the separate triangle proof on page 2 and gives the replay and supplement commands on page 19. The [verification record](records/Method.md) distinguishes this build from earlier ones.
- The [license notice](LICENSE) assigns separate terms to code and documentation.

### Proof size

| Source metric | v1.0.0 | Intermediate copy | v2.0.0 and v2.0.1 | v2.0.2 |
|---|---:|---:|---:|---:|
| Physical lines in `src/*.lean` | 961,304 | 55,215 | 28,282 | 28,282 |
| Bytes in `src/*.lean` | 98,674,480 | 4,074,728 | 1,503,054 | 1,502,993 |
| Lean modules in `src` | 1,002 | 423 | 240 | 240 |
| External row-14 proof tree bytes | 29,481,706 | 0 | 0 | 0 |

All embedded data, proof terms, comments and blank lines are counted. The line reduction is 48.78% against the intermediate copy and 97.06% against v1.0.0. Separate documents, scripts and supplementary tests are excluded throughout. These figures measure source size only.

- [Induction for all 10 ≤ s ≤ t](notes/DIRECT.md). [Direct.lean](src/Direct.lean) maximizes the number of blue contacts simultaneously over all eligible cycles and all outsiders. The resulting bound survives a change of cycle. The same extension now covers the entire range, including the diagonal multiples of three. It replaces the former length tables and the 41 templates and five remaining triples for (10,10).
- [Lengths four and five](notes/SHORT-ROWS.md). A usable matched pair and closure under cyclic succession give one extension for every t ≥ 6. This eliminates the former individual checks of (4,6) and (5,6) through (5,9).
- [Length nine](notes/NINE.md). A red path, two shared neighbours and a matching argument handle the tight closure. The [alternating fan](notes/FAN.md) treats the extremal decagon. One extension covers every t ≥ 11, including (9,11) and (9,12) without contact tables.
- The [four-outsider argument](notes/WINDOW-REDUCTION.md) and [matched-pair symmetries](notes/PAIRS.md) remain part of the proof.

### Remaining finite arguments

The induction still uses 14 initial pairs. For s = 3, 4 and 5, use s ≤ t ≤ 5. For each of s = 6, 7, 8 and 9, use t = s and t = s + 1. See [WMSmall.lean](src/WMSmall.lean), [PairBases.lean](src/PairBases.lean) and the six Seed modules. Some proofs split explicitly on colours or short paths. The global result still depends on those finite arguments. The C++ enumeration in the audit is a separate test, outside the proof.

## Reading the result

Start with the four-page Spanish [overview of the v2.0.0 reduction](Reduccion-Lean-II.pdf) or the 19-page English [mathematical guide](Proof-guide.pdf). These are guides to the proof. The full derivation is in the Lean files. The Spanish [audit notes](audit/README.md) include the seven-vertex witness and the independent counting method. The [verification log](records/Patch-2.0.2.txt) contains the results for this version.

[ReviewStatement.lean](ReviewStatement.lean) is unchanged. It derives the diagonal formula and compares the numerical threshold to an expression for the classical cycle Ramsey number. Its interpretation as a comparison with ordinary Ramsey numbers uses the external classical theorem. That classical theorem is not proved here and is not an assumption of the main result.

The mathematically relevant Lean dependency report is the one for `WildCycles.Finish.finite`. The standard dependencies are `propext`, `Classical.choice` and `Quot.sound`. Definition checks and finite experiments complement the kernel check. The correspondence with the intended research question remains appropriate for independent mathematical review.

## Licenses

The code, including Lean proofs and verification scripts, is distributed under the [MIT License](LICENSES/MIT.txt). The separate guides, notes, README files and verification records are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). See [LICENSE](LICENSE) for the scope of each license and [the full CC BY 4.0 terms](LICENSES/CC-BY-4.0.txt).

The [Zenodo metadata](.zenodo.json) specifies MIT for the software and identifies the documentation license in the description. These terms apply to this distribution. Older archives retain their original files and notices.

## Archive history

The [project DOI](https://doi.org/10.5281/zenodo.25685675) covers the whole series and resolves to its latest archived version. For a reproducible citation, use the DOI of the specific version you checked and verify its own `SHA256SUMS`.

- [v2.0.1](https://doi.org/10.5281/zenodo.25690302) introduced the lower-bound clarification and the supplementary proof. It predates the checker and license changes in v2.0.2.
- [v2.0.0](https://doi.org/10.5281/zenodo.25689650) is the original reduced proof. Its guide illustrates the blue choice inside the smaller part.
- [v1.0.0](https://doi.org/10.5281/zenodo.25685676) is the original 961,304-line proof.

At the time of this patch, the public metadata for v2.0.0 and v2.0.1 listed CC BY 4.0 while the corresponding repository files contained a narrower review notice. This patch documents the licenses for v2.0.2 and leaves earlier grants and records untouched.
