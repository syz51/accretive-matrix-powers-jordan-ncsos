# Lean 4 Formalization Guide (`lean/README.md`)

This directory contains the complete, zero-`sorry`, zero-custom-axiom Lean 4 formalization (`leanprover/lean4:v4.36.0`, pinned Mathlib `v4.36.0`) of *Accretive Matrix Powers, Nilpotent Real-Part Barriers, and Jordan-Split Noncommutative Sum-of-Squares Inequalities*.

## Quick Audit Entry Points

1. **Five-minute raw-Mathlib audit:** Read [`Headline.lean`](Headline.lean) — four flagship corollaries stated directly in raw Mathlib types (`Matrix.PosSemidef`, `Matrix.IsHermitian`, `Matrix.trace`, `Real.sqrt`, `IsHermitian.eigenvalues`) with zero custom wrapper definitions.
2. **Full specification audit:** Read [`AccretiveNCSOS/Defs.lean`](AccretiveNCSOS/Defs.lean) and [`Statement.lean`](Statement.lean) — proof-free statements of all 17 comparator-checked theorems.
3. **1-to-1 paper mapping & representation notes:** Read [`INDEX.md`](INDEX.md) and [`DEPARTURES.md`](DEPARTURES.md) (**Bucket B = 0**).

## Module Layout

| File | Role |
| :--- | :--- |
| [`AccretiveNCSOS/Defs.lean`](AccretiveNCSOS/Defs.lean) | Core definitions (`frobSq`, `psdSqrt`, `upperOnesMatrix`, and exact 13-word `(R, B)` cyclic-reversal canonicalizer) |
| [`AccretiveNCSOS/CoreHelpers.lean`](AccretiveNCSOS/CoreHelpers.lean) | Four elementary Frobenius/trace positivity lemmas |
| [`AccretiveNCSOS/QubitBlochReduction.lean`](AccretiveNCSOS/QubitBlochReduction.lean) | Simultaneous $`2 \times 2`$ unitary Bloch-plane reduction (`exists_unitary_bloch_plane`) |
| [`AccretiveNCSOS/NilpotentBarrier.lean`](AccretiveNCSOS/NilpotentBarrier.lean) | Lemma 1: orthogonal kernel flag proof of $`I + U + U^{\ast} \preceq r I`$ |
| [`AccretiveNCSOS/ShiftedQuartic.lean`](AccretiveNCSOS/ShiftedQuartic.lean) | Theorem 2: shifted quartic lower bound for semibounded $`A + cI \succeq 0`$ |
| [`AccretiveNCSOS/SexticUnsplitNCSOS.lean`](AccretiveNCSOS/SexticUnsplitNCSOS.lean) | Theorem 3(i): four-square $`23/48`$ unsplit sextic identity and coordinate-free bound |
| [`AccretiveNCSOS/BareissMatrixPSD.lean`](AccretiveNCSOS/BareissMatrixPSD.lean) | Fraction-free integer Bareiss elimination PSD verifier |
| [`AccretiveNCSOS/NCSOSWordAlgebra.lean`](AccretiveNCSOS/NCSOSWordAlgebra.lean) | Cyclic-reversal trace word algebra engine for `(A, B)` and `(A, P, M)` |
| [`AccretiveNCSOS/Q4SchurEngine.lean`](AccretiveNCSOS/Q4SchurEngine.lean) | Exact $`\mathbb{Z}[t]/(3t^4 + t^2 - 1)`$ rank-revealing Schur pivot PSD verifier |
| [`AccretiveNCSOS/SexticJordanC3Star.lean`](AccretiveNCSOS/SexticJordanC3Star.lean) | Theorem 3(ii)–(iii): exact $`c_3^{\ast} = (73 - 13\sqrt{13})/54`$ Jordan-split certificate and full 13-word complex unsplit dual impossibility |
| [`AccretiveNCSOS/OcticUnsplitNCSOS.lean`](AccretiveNCSOS/OcticUnsplitNCSOS.lean) | Theorem 4(i): unsplit $`5/64`$ octic NC-SOS certificate |
| [`AccretiveNCSOS/OcticJordanNCSOS.lean`](AccretiveNCSOS/OcticJordanNCSOS.lean) | Theorem 4(i): Jordan-split $`831/10000`$ octic NC-SOS certificate |
| [`AccretiveNCSOS/DecicUnsplitNCSOS.lean`](AccretiveNCSOS/DecicUnsplitNCSOS.lean) | Theorem 4(i): unsplit $`69/10000`$ decic NC-SOS certificate |
| [`AccretiveNCSOS/Octic2x2UnconstrainedSOS.lean`](AccretiveNCSOS/Octic2x2UnconstrainedSOS.lean) | Theorem 4(ii): 16-block swap-symmetrized polynomial SOS proving $`> 877/10000`$ for all unconstrained $`2 \times 2`$ pairs |
| [`AccretiveNCSOS/NCSOSWitnesses.lean`](AccretiveNCSOS/NCSOSWitnesses.lean) | Exact matrix sharpness, $`3 \times 3`$ separation, and indefinite $`U_3, U_4`$ witnesses |
| [`AccretiveNCSOS/VerifyAxioms.lean`](AccretiveNCSOS/VerifyAxioms.lean) | `#print axioms` audit target for all 17 theorems + 4 headline corollaries |

## Local Verification Commands

```bash
cd lean
lake exe cache get
lake build --wfail Solution Headline
lake env leanchecker Solution
lake env leanchecker Headline
lake env lean AccretiveNCSOS/VerifyAxioms.lean
```
