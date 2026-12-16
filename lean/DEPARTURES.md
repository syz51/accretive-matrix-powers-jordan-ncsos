# Paper-to-Lean Representation Notes (`DEPARTURES.md`)

**Zero mathematical gaps (Bucket B = 0).** Every numbered main theorem in [`paper/accretive-matrix-powers-jordan-ncsos.pdf`](../paper/accretive-matrix-powers-jordan-ncsos.pdf) — Theorem 1 (shifted quartic lower bound and exact zero-slack $`2 \times 2`$ saturation at `1225/16`), Theorem 2(i) (one-line four-square unsplit $`23/48`$ sextic NC-SOS identity), Theorem 2(ii) (**full 13-word complex dual pseudo-moment impossibility `c ≤ 23/48`** over arbitrary finite lists `ps : List (Fin 13 → ℂ)` with zero symmetry-reduction or real-coefficient caveats), Theorem 2(iii) (exact Jordan-split sextic constant $`c_3^{\ast} = (73 - 13\sqrt{13})/54`$ and $`2 \times 2`$ attainment), Theorem 3(i) (all-dimension Jordan-split octic $`831/10000`$ and unsplit decic $`69/10000`$ bounds), and Theorem 3(ii) (unconditional $`n = 3 < n = 2`$ octic dimension drop with zero trace-orthogonality assumptions) — is formally verified in Lean 4 across all **7 Table-A comparator-checked theorems** and **five independent kernels in three languages**. Auxiliary completeness results (Table B of [`INDEX.md`](INDEX.md): Lemma 4 and Remark 6) are likewise formalized from Mathlib without `sorry` and excluded from `comparator.json` and headline counts.

## Bucket A — Inherent Equivalent Mathlib Representation Choices

1. **Zero-indexed `Fin n` vs. one-indexed $`1, \dots, n`$.**
   - *Manuscript:* Indexes matrix entries and eigenvalues from $`1`$ to $`n`$.
   - *Lean 4:* Uses standard Mathlib `Fin n` (zero-indexed) for finite-dimensional matrices `Matrix n n ℂ` and `IsHermitian.eigenvalues`.

2. **Free $`\ast`$-algebra word basis representation in `sextic_unsplit_23_48_sos_impossibility`.**
   - *Manuscript:* States that no finite sum of squares of arbitrary complex weight 6 polynomials in the free $`\ast`$-algebra $`\mathbb{C}\langle R, B \rangle`$ ($`w(R) = 1, w(B) = 2`$) whose $`\mathrm{Re}\,\mathrm{tr}`$ expansion matches $`\lVert (R^2 + iB)^3 \rVert_F^2 - c\,\mathrm{Re}\,\mathrm{tr}(R^{12})`$ modulo cyclic shifts and reversal can certify $`c > 23/48`$.
   - *Lean 4 (`Statement.lean`, `SexticJordanC3Star.lean`):* Encodes each weight 6 polynomial directly as its exact complex coefficient vector `p : Fin 13 → ℂ` on the complete list `rbWeight6Word : Fin 13 → List RBLetter` of all 13 weight 6 words in $`\{R, B\}`$, and matches cyclic-reversal word classes via the computable canonicalizer `rbCycRevCanon`. This is mathematically equivalent to the free $`\ast`$-algebra statement over all complex weight 6 polynomials (and strictly stronger than matching only pure cyclic equivalence or real symmetry-adapted blocks), with zero dropped words and zero symmetry assumptions.

3. **Contextual decimal approximations and numerical comparison witnesses in prose.**
   - All 7 Table-A comparator-checked theorems (Theorems 1–3) and 3 raw-Mathlib headline corollaries (`Headline.lean`) are 100% formally verified in Lean 4 with exact rational or algebraic constants.
   - Contextual decimal illustrations and empirical comparison numbers in prose (`c_3^* ≈ 0.4838487670`, `0.968%` unsplit sextic gap, `c_4^*(2) ≈ 0.0877426888`, `0.0985%` octic gap vs. the explicit `3 × 3` witness `0.083182`, `0.00753830` / `8.47%` decic `3 × 3` upper witness gap, and the `lambda_min ≈ -0.1603 < 0` check showing necessity of `t_{R^3 B^2 R B^2} = 25/144`) are independently cross-checked to 60 digits (and exact SymPy arithmetic) in [`scripts/verify_flint.py`](../scripts/verify_flint.py).

## Bucket B — Avoidable Statement Weakenings or Unexported Bounds

None (**Bucket B = 0**).
