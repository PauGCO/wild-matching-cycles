# Wild-matching Ramsey numbers for cycles

**Version 1.0.0 · 27 December 2026 · Formal proof for independent review**

Project initiator and contact — Pau Gallego Chacón. OpenAI's ChatGPT and Codex developed the mathematical argument, generated the formalization and finite certificates, operated the checking tools and drafted the documentation. The project initiator requested and directed the investigation. He has not independently checked the entire argument. This is a research release with no claim of priority or peer review.

## The statement

Give every edge of a maximum matching in a complete graph both colours. Give each other edge red or blue. For 3 ≤ s ≤ t let k = ⌈s/3⌉. The least order forcing a red s-cycle or a blue t-cycle is

- 5 for s = t = 3
- 4k for s = t = 3k with k ≥ 2
- t + k − 1 otherwise

This allows any maximum matching. There is a legal avoiding colouring at every smaller order. The diagonal is ⌊4m/3⌋ for m ≥ 4. Comparing with the classical formula gives equality with the classical cycle Ramsey number precisely for s = 4, t ≥ 6 or s = t = 6.

## Five-minute review

1. Read [Review-brief.pdf](Review-brief.pdf) for the claim, provenance and definition audit.
2. Inspect [FiniteXVII.lean](src/FiniteXVII.lean) through the definition of Sharp. The common edges have degree at most one, with at most one vertex left uncovered. Cycles use injective maps on finite index sets and include the edge back to the start.
3. Inspect WildCycles.Finish.finite in [FormulaXVII.lean](src/FormulaXVII.lean). It takes only s, t and the two inequalities.
4. [ReviewStatement.lean](ReviewStatement.lean) imports the final proof. It constructs a legal board of every order, spells out the ceiling and the quantifiers, and proves the diagonal and numerical comparison. The interpretation of the comparison uses the classical formula from Table 1 of Crawford et al. The wild-matching theorem itself has no such premise.

[Proof-guide.pdf](Proof-guide.pdf) explains the closing argument. It summarises earlier reductions. The full proof is in the Lean sources and finite certificate inputs. See [ThirdXVII.lean](src/ThirdXVII.lean) and [FourthXVII.lean](src/FourthXVII.lean) for the final local cases. [ReductionXV.lean](src/ReductionXV.lean) connects the local result to the global formula.

## Reproduce the result

Use native Lean 4.28.0, Bash and Python 3.10 or later with assertions enabled on Linux. No Mathlib or external Python packages are needed. From the extracted root run

```sh
sha256sum --quiet -c SHA256SUMS
lean --version
JOBS=2 bash verify.sh > my-build.txt 2> my-review.txt
python3 checks/audit.py my-build.txt
```

With Lake installed, `JOBS=2 lake run verify` invokes the same script. A plain lake build is insufficient. Reduce JOBS to 1 if memory is tight. The full run is substantial. The script regenerates the data in src/Derived, builds the 1,002 core modules in a temporary directory, tests a valid and a deliberately corrupted witness, audits the transcript and checks ReviewStatement.lean against the newly built objects. Successful exit is required. Review output is on stderr. No compiled Lean objects are distributed.

For a faster transcript audit use `python3 checks/audit.py`. That checks recorded output only. For the local extension alone run `python3 checks/localXVII.py --replay`. For an independent small-order model test run `python3 checks/examplesXVII.py`. The latter two checks do not establish the entire theorem.

## Evidence and scope

The original 1,002 Lean sources and the required proof data are unchanged from the private build. The archived full run and the supplemental review ran in separate invocations against the same compiled modules. The release wrapper combines those steps. The verification record is in [records](records). Build-XVII.txt describes the original stages, Lean-XVII.txt contains the full core transcript, Uniform-XVII.txt records the local replay, and Review.txt records the supplementary check. No independent reproduction is claimed. The main result reports only propext, Classical.choice and Quot.sound. The 798 dependency reports apply to the core tree. The supplemental review has four further reports.

The source release excludes private research notes, conversations, experimental branches and exploratory scripts. No raw conversation is required for verification. The file hashes identify the contents of the release and do not certify its publication date.

## Context

- N. Crawford, A. Dawkins, E. Heath, O. Henderschedt and C. Schwieder, [Wild-matching Ramsey numbers](https://arxiv.org/abs/2612.40025), Section 4 and Table 1.
- H. C. Jung, [public abstract for record 1367](https://www.transoperability.com/research/1367/), 25 December 2026. The abstract reports overlapping long-cycle results, small cases and a diagonal lower bound. Only the abstract was available for comparison.

See [LICENSE](LICENSE) for review permissions.
