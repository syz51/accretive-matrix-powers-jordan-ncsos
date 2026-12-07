# Paper-to-Lean Representation Notes (`DEPARTURES.md`)

**Zero mathematical gaps (Bucket B = 0).** Every numbered theorem and lemma in [`paper/accretive-matrix-powers-jordan-ncsos.pdf`](../paper/accretive-matrix-powers-jordan-ncsos.pdf) — including the all-order nilpotent real-part barrier and upper-ones sharpness for every $`r \ge 1`$, the shifted quartic spectral bypass and exact zero-slack $`2 \times 2`$ saturation (`1225/16`), the one-line unsplit $`23/48`$ sextic NC-SOS identity, the **full 13-word complex dual pseudo-moment ceiling and formal weak-duality impossibility `c ≤ 23/48`** over arbitrary finite lists of complex linear combinations `ps : List (Fin 13 → ℂ)` (zero symmetry-reduction or real-coefficient caveats), the exact Jordan-split sextic constant $`c_3^{\ast} = (73 - 13\sqrt{13})/54`$ and $`2 \times 2`$ attainment, the all-dimension octic ($`5/64`$ unsplit, $`831/10000`$ Jordan-split) and decic ($`69/10000`$) bounds, the completely unconstrained $`n = 3 < n = 2`$ octic dimension drop (`octic_2x2_lower_bound` with zero trace-orthogonality assumptions), and the exact indefinite nilpotent counterexamples $`U_3`$ (`33/32`) and $`U_4`$ (`1641/64`) — is formally verified in Lean 4 across all **17 comparator-checked theorems** and **five independent kernels in three languages**.

## Bucket A — Inherent Equivalent Mathlib Representation Choices

1. **Zero-indexed `Fin n` vs. one-indexed $`1, \dots, n`$.**
   - *Manuscript:* Indexes matrix entries and eigenvalues from $`1`$ to $`n`$.
   - *Lean 4:* Uses standard Mathlib `Fin n` (zero-indexed) for finite-dimensional matrices `Matrix n n ℂ` and `IsHermitian.eigenvalues`.

2. **Free $`\ast`$-algebra word basis representation in `sextic_unsplit_23_48_sos_impossibility`.**
   - *Manuscript:* States that no finite sum of squares of arbitrary complex weight 6 polynomials in the free $`\ast`$-algebra $`\mathbb{C}\langle R, B \rangle`$ ($`w(R) = 1, w(B) = 2`$) whose $`\mathrm{Re}\,\mathrm{tr}`$ expansion matches $`\lVert (R^2 + iB)^3 \rVert_F^2 - c\,\mathrm{Re}\,\mathrm{tr}(R^{12})`$ modulo cyclic shifts and reversal can certify $`c > 23/48`$.
   - *Lean 4 (`Statement.lean`, `SexticJordanC3Star.lean`):* Encodes each weight 6 polynomial directly as its exact complex coefficient vector `p : Fin 13 → ℂ` on the complete list `rbWeight6Word : Fin 13 → List RBLetter` of all 13 weight 6 words in $`\{R, B\}`$, and matches cyclic-reversal word classes via the computable canonicalizer `rbCycRevCanon`. This is mathematically equivalent to the free $`\ast`$-algebra statement over all complex weight 6 polynomials (and strictly stronger than matching only pure cyclic equivalence or real symmetry-adapted blocks), with zero dropped words and zero symmetry assumptions.

3. **Contextual decimal approximations and numerical comparison witnesses in prose.**
   - All 17 comparator-checked theorems (Lemma 1 and Theorems 2–4) and 4 raw-Mathlib headline corollaries (`Headline.lean`) are 100% formally verified in Lean 4 with exact rational or algebraic constants.
   - Contextual decimal illustrations and empirical comparison numbers in prose (`c_3^* ≈ 0.4838487670`, `0.968%` unsplit sextic gap, `c_4^*(2) ≈ 0.0877426888`, `0.0985%` octic gap vs. the explicit `3 × 3` witness `0.083182`, `0.00753830` / `8.47%` decic `3 × 3` upper witness gap, and the `lambda_min ≈ -0.1603 < 0` check showing necessity of `t_{R^3 B^2 R B^2} = 25/144`) are independently cross-checked to 60 digits (and exact SymPy arithmetic) in [`scripts/verify_flint.py`](../scripts/verify_flint.py).

## Bucket B — Avoidable Statement Weakenings or Unexported Bounds

None (**Bucket B = 0**).
