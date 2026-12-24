# Directional certificates for planar first-passage percolation shapes

**Fırat Mıhcı** · Mihci AI Studios LLC  
**AI co-author of the repository** · OpenAI Codex

[**Read the paper (PDF)**](Mihci-Planar-FPP.pdf) · [LaTeX source](main.tex) · [Lean theorem](lean/RegionAudit.lean) · [Verification log](verification.txt)

This repository contains a Lean 4 proof of a countable characterization for the planar i.i.d. first-passage model in [ProofAtlas 326](https://www.proofatlas.ai/open-problems/#problem-which-compact-convex-sets-are-realizable-as-limit-shapes-in-two-dimensional-first-passage-percolation). The principal theorem takes the classical shape theorem as an explicit mathematical input. This is a research preprint for review. It has not been refereed and no human expert has checked it. No claim of priority is made.

## What the statement means

On the square lattice, independently assign each undirected edge a nonnegative travel time from the same distribution. As time passes, the set accessible from the origin approaches a deterministic shape after rescaling. Which shapes can occur as the distribution varies?

Every compact convex candidate must satisfy the geometric checks in [UnitBall.lean](lean/UnitBall.lean). The test then asks for a single integer K that works at every precision r. For each r a rational probability table must pass **both** a lower test on crossings of a finite box and upper tests on finite lists of walks. For example, constant travel times of one produce the diamond. The finite tests do not give a stopping rule when a search fails. The square and disk questions are not decided here.

## Formal statement

The theorem in [RegionAudit.lean](lean/RegionAudit.lean) uses the real occupied region with each reached lattice point enlarged by the half-open unit square.

```lean
theorem region_iff_test (base : CoxDurrett) (C : Set Plane)
    (compact : IsCompact C) (cv : Convex ℝ C) : realRegionShape C ↔ test C
```

| Source | Role |
| --- | --- |
| [Classes](lean/Classes.lean), [Classical](lean/Classical.lean) | Law class and classical input, including the square-symmetric limiting norm and the two lattice inclusions |
| [Tables](lean/Tables.lean), [CompactLaw](lean/CompactLaw.lean), [Density](lean/Density.lean) | Finite probability tables, compactness and approximation |
| [Directions](lean/Directions.lean), [Short](lean/Short.lean) | Lower and upper tests, continuity in the law |
| [Recognition](lean/Recognition.lean) | The same table at a fixed precision and a common law in the limit |
| [BallAudit](lean/BallAudit.lean), [RegionAudit](lean/RegionAudit.lean) | Uniqueness from lattice inclusions and extension to all real points |

The classical input and the square bond threshold are taken from the literature. The finite probability expressions in Lean use measures and integrals. The Python examples have not been formally proved equivalent to them.

## Reproduction

Use Lean 4.36.0 and a built checkout of [Mathlib at the tested revision](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842). If starting from a fresh checkout, fetch the corresponding Mathlib cache with `lake exe cache get` in that checkout. On a Unix-like system with Git, Python 3.11 or later and the Lean tools on PATH, run the following from the repository root.

```sh
export MATHLIB_DIR=/absolute/path/to/mathlib4
bash lean/verify.sh
python3 -B checks/recognition.py
```

The optional command `bash lean/verify.sh --independent` additionally needs `leanexport`, `leanchecker`, `leanchecker-paranoid` and `nanoda_bin` on PATH. [Recorded output](verification.txt) includes both the sample computations and the clean build. The 44,104 declarations checked in the export include dependencies.

## Related work

The question appears in [Auffinger, Damron and Hanson, question (2.12)](https://arxiv.org/pdf/1511.03262v2#page=21). The proof here was developed independently. A subsequent literature review located an [earlier radial criterion for the same question](https://github.com/VictorLiwentao/first-passage-shapes/tree/912139b0eec60475cbcad86ec3563b0e3517da30). Our tests use the contracted gauge directly and clipped walk minima.

## Contributions

Fırat Mıhcı selected the problem, set the direction of the work and its mathematical architecture, and directed the verification, which was carried out in Lean 4 and by AI checks. The author also requested the priority review. OpenAI Codex developed the mathematical argument, wrote the Lean formalization and example code, ran verification, assisted the literature search and drafted the paper. The AI credit here records the development process. The manuscript credits the tool in a disclosure and identifies the human author separately.
