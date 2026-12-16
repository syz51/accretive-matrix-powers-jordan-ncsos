# Lean 4 Formalization Guide (`lean/README.md`)

This directory contains the complete, zero-`sorry`, zero-custom-axiom Lean 4 formalization (`leanprover/lean4:v4.36.0`, pinned Mathlib `v4.36.0`) of *Accretive Matrix Powers and Jordan-Split Noncommutative Sum-of-Squares Inequalities*.

## Quick Audit Entry Points

1. **Five-minute raw-Mathlib audit:** Read [`Headline.lean`](Headline.lean) — three flagship corollaries stated directly in raw Mathlib types (`Matrix.PosSemidef`, `Matrix.IsHermitian`, `Matrix.trace`, `Real.sqrt`, `IsHermitian.eigenvalues`) with zero custom wrapper definitions.
2. **Full specification audit:** Read [`AccretiveNCSOS/Defs.lean`](AccretiveNCSOS/Defs.lean) and [`Statement.lean`](Statement.lean) — proof-free statements of all 7 Table-A comparator-checked original theorems.
3. **1-to-1 paper mapping & representation notes:** Read [`INDEX.md`](INDEX.md) (separated into Table A original results vs. Table B completeness formalizations) and [`DEPARTURES.md`](DEPARTURES.md) (**Bucket B = 0**).

## Module Layout

| File | Role |
| :--- | :--- |
| [`AccretiveNCSOS/Defs.lean`](AccretiveNCSOS/Defs.lean) | Core definitions (`frobSq`, `psdSqrt`, `upperOnesMatrix`, and exact 13-word `(R, B)` cyclic-reversal canonicalizer) |
| [`AccretiveNCSOS/CoreHelpers.lean`](AccretiveNCSOS/CoreHelpers.lean) | Four elementary Frobenius/trace positivity lemmas |
| [`AccretiveNCSOS/QubitBlochReduction.lean`](AccretiveNCSOS/QubitBlochReduction.lean) | Simultaneous $`2 \times 2`$ unitary Bloch-plane reduction (`exists_unitary_bloch_plane`) |
| [`AccretiveNCSOS/ShiftedQuartic.lean`](AccretiveNCSOS/ShiftedQuartic.lean) | Theorem 1: shifted quartic lower bound for semibounded $`A + cI \succeq 0`$ |
| [`AccretiveNCSOS/SexticUnsplitNCSOS.lean`](AccretiveNCSOS/SexticUnsplitNCSOS.lean) | Theorem 2(i): four-square $`23/48`$ unsplit sextic identity and coordinate-free bound |
| [`AccretiveNCSOS/BareissMatrixPSD.lean`](AccretiveNCSOS/BareissMatrixPSD.lean) | Fraction-free integer Bareiss elimination PSD verifier & spectral Jordan split |
| [`AccretiveNCSOS/NCSOSWordAlgebra.lean`](AccretiveNCSOS/NCSOSWordAlgebra.lean) | Cyclic-reversal trace word algebra engine for `(A, B)` and `(A, P, M)` |
| [`AccretiveNCSOS/Q4SchurEngine.lean`](AccretiveNCSOS/Q4SchurEngine.lean) | Exact $`\mathbb{Z}[t]/(3t^4 + t^2 - 1)`$ rank-revealing Schur pivot PSD verifier |
| [`AccretiveNCSOS/SexticJordanC3Star.lean`](AccretiveNCSOS/SexticJordanC3Star.lean) | Theorem 2(ii)–(iii): full 13-word complex unsplit dual impossibility and exact $`c_3^{\ast} = (73 - 13\sqrt{13})/54`$ Jordan-split certificate |
| [`AccretiveNCSOS/OcticJordanNCSOS.lean`](AccretiveNCSOS/OcticJordanNCSOS.lean) | Theorem 3(i): Jordan-split $`831/10000`$ octic NC-SOS certificate |
| [`AccretiveNCSOS/DecicUnsplitNCSOS.lean`](AccretiveNCSOS/DecicUnsplitNCSOS.lean) | Theorem 3(i): unsplit $`69/10000`$ decic NC-SOS certificate |
| [`AccretiveNCSOS/Octic2x2UnconstrainedSOS.lean`](AccretiveNCSOS/Octic2x2UnconstrainedSOS.lean) | Theorem 3(ii): 16-block swap-symmetrized polynomial SOS proving $`> 877/10000`$ for all unconstrained $`2 \times 2`$ pairs |
| [`AccretiveNCSOS/NCSOSWitnesses.lean`](AccretiveNCSOS/NCSOSWitnesses.lean) | Exact matrix sharpness witnesses, $`3 \times 3`$ separation witness, and bundled Table-A comparator statements |
| [`AccretiveNCSOS/NilpotentBarrier.lean`](AccretiveNCSOS/NilpotentBarrier.lean) | Table B (Lemma 4): known specialization of $`r`$-block PSD pinching (Bhatia, 1997), formalized for completeness |
| [`AccretiveNCSOS/OcticUnsplitNCSOS.lean`](AccretiveNCSOS/OcticUnsplitNCSOS.lean) | Table B (Remark 6): dominated unsplit $`5/64`$ octic baseline, formalized for completeness |
| [`AccretiveNCSOS/VerifyAxioms.lean`](AccretiveNCSOS/VerifyAxioms.lean) | `#print axioms` audit target for all 7 comparator theorems, 3 headline corollaries, and Table-B declarations |

## Local Verification Commands

```bash
cd lean
lake exe cache get
lake build --wfail Solution Headline
lake env leanchecker Solution
lake env leanchecker Headline
lake env lean AccretiveNCSOS/VerifyAxioms.lean
```
