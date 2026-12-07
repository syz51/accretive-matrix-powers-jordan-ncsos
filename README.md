# Accretive Matrix Powers, Nilpotent Real-Part Barriers, and Jordan-Split Noncommutative Sum-of-Squares Inequalities

[![Verification](https://github.com/syz51/accretive-matrix-powers-jordan-ncsos/actions/workflows/verify.yml/badge.svg)](https://github.com/syz51/accretive-matrix-powers-jordan-ncsos/actions/workflows/verify.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24947344.svg)](https://doi.org/10.5281/zenodo.24947344)
[![License](https://img.shields.io/badge/License-MIT%20%2F%20CC--BY--4.0-blue.svg)](LICENSE)

**[Read the Paper (PDF)](paper/accretive-matrix-powers-jordan-ncsos.pdf)** · [Zenodo Preprint (`v1.0.0`)](https://doi.org/10.5281/zenodo.24947344) · [Yizhe Sun](https://orcid.org/0009-0005-6505-5461) (2026)

This repository contains the LaTeX source, end-to-end Mathlib-closed Lean 4 formalization (`leanprover/lean4:v4.36.0`, verified across five independent Lean kernels in three languages — start with [`lean/Headline.lean`](lean/Headline.lean) or [`lean/Statement.lean`](lean/Statement.lean)), and 60-digit FLINT / SymPy verification suite.

> **Companion Split Note:** This standalone manuscript is Paper 3 of 3 focused, journal-ready papers separated from the archival compendium [`syz51/matrix-multinomial-majorization-ncsos`](https://github.com/syz51/matrix-multinomial-majorization-ncsos) (Zenodo [`10.5281/zenodo.24864983`](https://doi.org/10.5281/zenodo.24864983), Palomar [`PALOMAR-2026-12-06-000007`](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-06-000007&version=1)), alongside companion repositories [`syz51/matrix-multinomial-schatten-majorization`](https://github.com/syz51/matrix-multinomial-schatten-majorization) and [`syz51/zhang-binomial-majorization-obstruction`](https://github.com/syz51/zhang-binomial-majorization-obstruction). In addition to focused exposition and literature context on accretive and sector matrices, this paper upgrades the sextic $`23/48`$ unsplit dual impossibility to the complete 13-word complex $`(R, B)`$-basis Gram matrix directly in both prose and Lean 4 (eliminating the earlier symmetry-reduction caveat completely).

## Main Results

For an accretive matrix $`T = A + iB`$ ($`A \succeq 0`$, $`B = B^{\ast}`$), while $`\lVert (A + iB)^r \rVert_F^2 \ge \mathrm{Re}\,\mathrm{tr}(A^{2r})`$ holds at $`r = 1, 2`$, it fails for $`r \ge 3`$ even at $`n = 2`$. We determine sharp, tight, and near-sharp angle-free, dimension-free Frobenius stability bounds across $`r = 2, 3, 4, 5`$:

1. **All-Order Nilpotent Real-Part Barrier (Lemma 1):** If $`U^r = 0`$ and $`I + U + U^{\ast} \succeq 0`$, then $`I + U + U^{\ast} \preceq r I`$, attained for every $`r \ge 1`$ by the strictly upper-triangular all-ones block $`U_r`$.
2. **Shifted Quartic Lower Bound for Semibounded $`A`$ (Theorem 2):** For all Hermitian $`A, B`$ and $`c \in \mathbb{R}`$ with $`A + cI \succeq 0`$,
   $`\sum_{j=1}^n \lambda_j(A)^4 - 2c^2 \sum_{j=1}^n \max(\lambda_j(A), 0)^2 \le \lVert (A + iB)^2 \rVert_F^2`$,
   with exact zero-slack attainment (`1225/16`) at $`A = \mathrm{diag}(3, -1/2)`$, $`B = \sqrt{3/2}\,\sigma_x`$, $`c = 1/2`$.
3. **Exact Sextic Unsplit Ceiling & Jordan-Split Sharp Constant (Theorem 3):**
   - A one-line four-square unsplit NC-SOS identity certifies $`\frac{23}{48}\,\mathrm{Re}\,\mathrm{tr}(A^6) \le \lVert (A + iB)^3 \rVert_F^2`$.
   - A full $`13 \times 13`$ real-symmetric PSD dual pseudo-moment functional on all 13 weight 6 words in $`(R, B)`$ (with single nonzero non-`(A, B)` moment $`t_{R^3 B^2 R B^2} = 25/144`$, factoring into 6 Hermitian squares over $`\mathbb{C}^{13}`$) proves that $`23/48`$ is the **exact ceiling** of the unsplit degree 6 NC-SOS relaxation.
   - Spectral Jordan splitting $`B = P - M`$ ($`P, M \succeq 0`$, $`PM = MP = 0`$) breaks this barrier and determines the exact sharp constant $`c_3^{\ast} = (73 - 13\sqrt{13})/54 \approx 0.48385`$ ($`23/48 < c_3^{\ast}`$), attained on $`2 \times 2`$ matrices.
4. **Octic & Decic Hierarchy, Unconditional $`n = 3 < 2`$ Dimension Drop, and Indefinite Counterexamples (Theorem 4):**
   - Universal all-dimension bounds: $`\frac{5}{64} < \frac{831}{10000}`$ at $`r = 4`$ (tight Jordan-split $`831/10000`$ lies within 0.0985% of the explicit $`3 \times 3`$ witness $`0.083182`$) and near-sharp unsplit $`\frac{69}{10000}`$ at $`r = 5`$ (within 8.47% of an explicit $`3 \times 3`$ witness).
   - Unconditional strict dimension drop at $`r = 4`$: every nonzero $`2 \times 2`$ PSD $`A`$ and arbitrary Hermitian $`B`$ obey $`\lVert (A + iB)^4 \rVert_F^2 > \frac{877}{10000}\,\mathrm{Re}\,\mathrm{tr}(A^8)`$, whereas an explicit $`3 \times 3`$ tridiagonal pair achieves $`< \frac{832}{10000}`$.
   - Decomposing $`U_3, U_4`$ into Hermitian parts destroys all positive lower bounds at $`r = 3, 4`$ ($`\mathrm{Re}\,\mathrm{tr}(A^6) = 33/32`$, $`\mathrm{Re}\,\mathrm{tr}(A^8) = 1641/64`$, yet $`\lVert (A + iB)^r \rVert_F^2 = 0`$).

## Repository Layout

| Path | Description |
| :--- | :--- |
| [`paper/accretive-matrix-powers-jordan-ncsos.pdf`](paper/accretive-matrix-powers-jordan-ncsos.pdf) | Compiled manuscript (`amsart`, 0 TeX/BibTeX warnings) |
| [`paper/accretive-matrix-powers-jordan-ncsos.tex`](paper/accretive-matrix-powers-jordan-ncsos.tex) | LaTeX source & [`paper/references.bib`](paper/references.bib) |
| [`lean/Headline.lean`](lean/Headline.lean) | Five-minute referee showcase (4 raw-Mathlib corollaries, zero custom wrappers) |
| [`lean/Statement.lean`](lean/Statement.lean) | Proof-free specification of all 17 comparator-checked theorems |
| [`lean/Solution.lean`](lean/Solution.lean) | Zero-`sorry` proof entry point checked by 5 independent Lean kernels |
| [`lean/INDEX.md`](lean/INDEX.md) | 1-to-1 map from printed PDF theorem numbers to Lean declarations |
| [`lean/DEPARTURES.md`](lean/DEPARTURES.md) | Paper-to-Lean representation notes (**Bucket B = 0**) |
| [`scripts/verify_flint.py`](scripts/verify_flint.py) | 60-digit FLINT/Arb & exact SymPy verification suite |
| [`REFERENCES.md`](REFERENCES.md) | Primary-source verification record & prior-art search log |

## Reproducing Locally

```bash
# 1. Verify all 17 Lean 4 theorems + 4 raw-Mathlib headline corollaries
cd lean
lake exe cache get
lake build --wfail Solution Headline
lake env leanchecker Solution
lake env leanchecker Headline
lake env lean AccretiveNCSOS/VerifyAxioms.lean

# 2. Run independent 60-digit FLINT/Arb & exact SymPy verification
cd ../scripts
uv run python verify_flint.py
```

## Five-Kernel, Three-Language CI Architecture

The GitHub Actions workflow [`.github/workflows/verify.yml`](.github/workflows/verify.yml) verifies all 17 declarations in [`lean/comparator.json`](lean/comparator.json) directly from Mathlib with zero custom verification scripts in the trusted computing base:

1. **C++ Official Lean Kernel:** `bwrap`-sandboxed `lake comparator`, `lake build --wfail`, `leanchecker`, and `leanchecker-paranoid`.
2. **Rust `nanoda_bin` (`ammkrn/nanoda_lib`):** independent Rust kernel replay inside sandboxed `lake comparator`.
3. **Rust `con-ron --verified` (`leanprover/con-ron`):** Aeneas-verified Rust checker on SHA-256-verified NDJSON proof exports.
4. **Lean `con-leche --verified` (`leanprover/con-leche`):** formally verified Lean checker on the same exports.
5. **Lean `lean4lean --fresh` (`digama0/lean4lean`):** pure-Lean full transitive-closure replay of both `Solution` and `Headline`.

## Acknowledgments and Transparency Disclosure

The author conceived the overarching research program, designed and engineered the automated research, formal-audit, and multi-kernel verification workflow, chose the research direction and publication scope, directed the AI agents, and takes responsibility for the release and its formal-verification pipeline. Large-language-model agents (Gemini 4 Neon via Antigravity) carried out the mathematical derivations, literature and primary-source checks, Lean 4 formalization, Python/FLINT verification scripts, LaTeX manuscript drafting, and isolated adversarial referee audits. The author did not independently hand-verify every mathematical proof step on paper; instead, mathematical soundness rests on end-to-end machine checking of every numbered result directly from standard Mathlib definitions across the five independent Lean 4 kernels listed above (and in Section 5 of the paper), whose exact theorem statements can be audited directly in [`lean/AccretiveNCSOS/Defs.lean`](lean/AccretiveNCSOS/Defs.lean), [`lean/Statement.lean`](lean/Statement.lean), and [`lean/Headline.lean`](lean/Headline.lean).
