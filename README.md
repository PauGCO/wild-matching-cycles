# Wild-matching Ramsey numbers for cycles

**Direct Lean proof • v2.0.0 for independent review • 27 December 2026**

This version contains the reduced Lean 4 proof and its verification records. The comparison baseline is [PauGCO/wild-matching-cycles v1.0.0](https://github.com/PauGCO/wild-matching-cycles/tree/v1.0.0), archived at [10.5281/zenodo.25685676](https://doi.org/10.5281/zenodo.25685676). That DOI identifies v1.0.0. The [project DOI](https://doi.org/10.5281/zenodo.25685675) covers the version series.

Project initiator and contact — Pau Gallego Chacón. OpenAI's ChatGPT and Codex developed the mathematical argument, formalization, reductions and tests, and drafted the explanatory material. The project initiator directed the investigation. This is a research copy for independent review. It makes no claim of priority or peer review. The original review permission is preserved in LICENSE.

## What Lean proves

Give the edges of a maximum matching in a complete graph both colors. Give every remaining edge exactly one of red and blue. Let 3 ≤ s ≤ t and k = ⌈s/3⌉. The least order forcing a red s-cycle or a blue t-cycle is

- 5 for s = t = 3
- 4k for s = t = 3k with k ≥ 2
- t + k − 1 otherwise

[FiniteXVII.lean](src/FiniteXVII.lean) gives the finite-vertex model. A cycle is injective and includes the edge returning to the first vertex. The public theorem [WildCycles.Finish.finite](src/FormulaXVII.lean) quantifies over all legal colorings at the stated order. For every smaller order there is a legal avoiding coloring. Both the definitions through Sharp and the public theorem signature match the baseline.

The supplementary lemma [FixedMatching.prescribed](audit/FixedMatching.lean) also proves that the matching at a smaller order can be specified in advance. The check [connect.sh](audit/connect.sh) instantiates this lemma with the actual theorem. It also derives the three-label version using an explicit count of wild edges. The supplemental lemmas are separate from the proof of the public theorem.

## How to verify

Use the standard Lean 4.28.0 distribution, Python 3.10 or later and Bash. No Mathlib dependency, downloaded proof data, precompiled project artifacts or certificate decoder is required. With the pinned Lean toolchain installed, run from this directory.

```bash
sha256sum -c SHA256SUMS
JOBS=2 bash verify.sh
```

Use `REPLAY=1 JOBS=2 bash verify.sh` to additionally replay the theorem with its entire dependency closure in a fresh Lean environment. This is a second use of the Lean kernel, so it does not constitute an independent implementation of a proof checker.

The same standard verification can be invoked via `lake run verify`. The script compiles every module under src into an empty temporary directory, treats warnings as errors, checks the final dependencies and runs the statement, matching and seven-vertex tests. JOBS controls the maximum number of simultaneous Lean processes. The files are arranged by imports, so some parts build sequentially. The baseline uses the same module names. Never put its object files on the v2.0.0 search path.

For the optional independent enumeration use a C++17 compiler and run these additional commands.

```bash
sh audit/run.sh
python3 audit/negative.py
python3 checks/metrics.py
```

To compare with a separate unmodified v1.0.0 checkout, pass its root to `python3 audit/check-source.py` and to `python3 checks/metrics.py`. The first checks the baseline hashes and statement. The second reports the size comparison.

## What changed

| Source metric | v1.0.0 | Intermediate copy | v2.0.0 |
|---|---:|---:|---:|
| Physical lines in src/*.lean | 961,304 | 55,215 | 28,282 |
| Bytes in src/*.lean | 98,674,480 | 4,074,728 | 1,503,054 |
| Lean modules in src | 1,002 | 423 | 240 |
| External row-14 proof tree bytes | 29,481,706 | 0 | 0 |

All embedded data, proof terms, comments and blank lines are counted. The line reduction is 48.78% against the intermediate copy and 97.06% against v1.0.0. Separate documents, scripts and supplementary tests are excluded throughout. These figures measure source size only.

- [Induction for all 10 ≤ s ≤ t](notes/DIRECT.md). [Direct.lean](src/Direct.lean) maximizes the number of blue contacts simultaneously over all eligible cycles and all outsiders. The resulting bound survives a change of cycle. The same extension now covers the entire range, including the diagonal multiples of three. It replaces the former length tables and the 41 templates and five remaining triples for (10,10).
- [Lengths four and five](notes/SHORT-ROWS.md). A usable matched pair and closure under cyclic succession give one extension for every t ≥ 6. This eliminates the former individual checks of (4,6) and (5,6) through (5,9).
- [Length nine](notes/NINE.md). A red path, two shared neighbours and a matching argument handle the tight closure. The [alternating fan](notes/FAN.md) treats the extremal decagon. One extension covers every t ≥ 11, including (9,11) and (9,12) without contact tables.
- The [four-outsider argument](notes/WINDOW-REDUCTION.md) and [matched-pair symmetries](notes/PAIRS.md) remain part of the proof.

### Remaining finite arguments

The induction still uses 14 initial pairs. For s = 3, 4 and 5, use s ≤ t ≤ 5. For each of s = 6, 7, 8 and 9, use t = s and t = s + 1. See [WMSmall.lean](src/WMSmall.lean), [PairBases.lean](src/PairBases.lean) and the six Seed modules. Some proofs split explicitly on colours or short paths. The global result still depends on those finite arguments. The C++ enumeration in the audit is a separate test, outside the proof.

## Reading the result

Start with the four-page Spanish [overview](Reduccion-Lean-II.pdf) or the 19-page English [mathematical guide](Proof-guide.pdf). These are guides to the proof. The full derivation is in the Lean files. The Spanish [audit notes](audit/README.md) include the seven-vertex witness and the independent counting method. The [verification record](records/Method.md) describes the checks performed on this copy.

[ReviewStatement.lean](ReviewStatement.lean) is unchanged. It derives the diagonal formula and compares the numerical threshold to an expression for the classical cycle Ramsey number. Its interpretation as a comparison with ordinary Ramsey numbers uses the external classical theorem. That classical theorem is not proved here and is not an assumption of the main result.

The mathematically relevant Lean dependency report is the one for `WildCycles.Finish.finite`. The standard dependencies are `propext`, `Classical.choice` and `Quot.sound`. Definition checks and finite experiments complement the kernel check. The correspondence with the intended research question remains appropriate for independent mathematical review.
