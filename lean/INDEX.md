# Theorem-to-Lean Declaration Map (`INDEX.md`)

Complete 1-to-1 correspondence between the numbered results in [`paper/accretive-matrix-powers-jordan-ncsos.pdf`](../paper/accretive-matrix-powers-jordan-ncsos.pdf) and the Lean 4 formalization, strictly separated into **Table A (Original Main Results)** checked by [`comparator.json`](comparator.json) (`Statement.lean` vs. `Solution.lean`, **7 theorems**) and **Table B (Known / Dominated / Auxiliary Declarations Formalized for Completeness)**.

## Table A — Original Main Results (`comparator.json`, 7 theorems)

| Printed Number | Paper Statement | Lean 4 Declaration | Module(s) |
| :--- | :--- | :--- | :--- |
| **Theorem 1** | Shifted quartic lower bound for semibounded $`A + cI \succeq 0`$ & zero-slack $`2 \times 2`$ attainment (exact LHS = RHS = $`1225/16`$) | `AccretiveNCSOS.shifted_quartic_sharp_lower_bound` | [`ShiftedQuartic.lean`](AccretiveNCSOS/ShiftedQuartic.lean), [`NCSOSWitnesses.lean`](AccretiveNCSOS/NCSOSWitnesses.lean) |
| **Theorem 2(i)** | One-line four-square unsplit $`23/48`$ sextic NC-SOS identity | `AccretiveNCSOS.sextic_ncsos_23_48_exact_identity` | [`SexticUnsplitNCSOS.lean`](AccretiveNCSOS/SexticUnsplitNCSOS.lean) |
| **Theorem 2(ii)** | Full 13-word complex dual pseudo-moment impossibility $`c \le 23/48`$ over all `List (Fin 13 → ℂ)` | `AccretiveNCSOS.sextic_unsplit_23_48_sos_impossibility` | [`SexticJordanC3Star.lean`](AccretiveNCSOS/SexticJordanC3Star.lean) |
| **Theorem 2(iii)** | Exact sharp sextic Jordan-split constant $`c_3^{\ast} = (73 - 13\sqrt{13})/54`$ & $`2 \times 2`$ attainment | `AccretiveNCSOS.sextic_jordan_exact_c3star_sharp` | [`SexticJordanC3Star.lean`](AccretiveNCSOS/SexticJordanC3Star.lean), [`NCSOSWitnesses.lean`](AccretiveNCSOS/NCSOSWitnesses.lean) |
| **Theorem 3(i) (octic)** | All-dimension Jordan-split octic lower bound $`831/10000`$ | `AccretiveNCSOS.octic_jordan_831_10000_inequality` | [`OcticJordanNCSOS.lean`](AccretiveNCSOS/OcticJordanNCSOS.lean) |
| **Theorem 3(i) (decic)** | All-dimension unsplit decic lower bound $`69/10000`$ | `AccretiveNCSOS.decic_unsplit_69_10000_inequality` | [`DecicUnsplitNCSOS.lean`](AccretiveNCSOS/DecicUnsplitNCSOS.lean) |
| **Theorem 3(ii)** | Unconditional strict $`n = 3 < n = 2`$ octic dimension drop ($`> 877/10000`$ for all nonzero $`2 \times 2`$ PSD $`A`$ and arbitrary Hermitian $`B`$ vs. $`< 832/10000`$ on explicit $`3 \times 3`$ witness) | `AccretiveNCSOS.octic_dimension_drop_n3_lt_n2` | [`Octic2x2UnconstrainedSOS.lean`](AccretiveNCSOS/Octic2x2UnconstrainedSOS.lean), [`NCSOSWitnesses.lean`](AccretiveNCSOS/NCSOSWitnesses.lean) |

## Table B — Known / Classical Prerequisites & Auxiliary Formalizations for Completeness

The following declarations are formally proved from Mathlib inside `AccretiveNCSOS` for completeness and benchmarking, and are **excluded** from `comparator.json`, `Headline.lean`, and headline novel theorem counts:

| Manuscript Reference | Classification & Statement | Lean 4 Declaration(s) | Module(s) |
| :--- | :--- | :--- | :--- |
| **Lemma 4** | Known specialization of $`r`$-block PSD pinching (Bhatia, 1997): $`U^r = 0, I + U + U^{\ast} \succeq 0 \implies I + U + U^{\ast} \preceq rI`$ & upper-ones attainment $`U_r`$ | `AccretiveNCSOS.nilpotent_real_part_barrier`, `AccretiveNCSOS.nilpotent_upper_ones_sharp_all_r` | [`NilpotentBarrier.lean`](AccretiveNCSOS/NilpotentBarrier.lean), [`NCSOSWitnesses.lean`](AccretiveNCSOS/NCSOSWitnesses.lean) |
| **Remark 6** | Dominated unsplit octic baseline $`5/64 < 831/10000`$ (included only to benchmark the Jordan-splitting gain at $`r = 4`$) | `AccretiveNCSOS.octic_ncsos_5_64_inequality` | [`OcticUnsplitNCSOS.lean`](AccretiveNCSOS/OcticUnsplitNCSOS.lean) |
| **Sec. 3–4 prerequisite** | Classical spectral Jordan decomposition $`B = P - M`$ ($`P, M \succeq 0`$, $`PM = MP = 0`$) | `AccretiveNCSOS.hermitian_jordan_split` | [`BareissMatrixPSD.lean`](AccretiveNCSOS/BareissMatrixPSD.lean) |
| **Sec. 3 helpers** | Coordinate-free $`23/48`$ corollary of Theorem 2(i) & standalone 13-word dual Gram PSD lemma feeding Theorem 2(ii) | `AccretiveNCSOS.sextic_ncsos_23_48_inequality`, `AccretiveNCSOS.sextic_unsplit_23_48_dual_ceiling` | [`SexticUnsplitNCSOS.lean`](AccretiveNCSOS/SexticUnsplitNCSOS.lean), [`SexticJordanC3Star.lean`](AccretiveNCSOS/SexticJordanC3Star.lean) |

## Elementary Wrapper-Free Showcase (`Headline.lean`)

In addition to the 7 comparator-checked Table-A theorems above, [`Headline.lean`](Headline.lean) proves three self-contained flagship corollaries (`elementary_shifted_quartic`, `elementary_sextic_jordan_exact_c3star`, `elementary_octic_jordan_and_decic_unsplit`) stated exclusively in raw Mathlib expressions with zero custom definitions from `Defs.lean`.
