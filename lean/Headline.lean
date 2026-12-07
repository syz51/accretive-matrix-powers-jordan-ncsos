import Solution

/-!
# Headline Five-Minute Referee Showcase (`Headline.lean`)

Four self-contained flagship corollaries stated **directly in raw Mathlib primitives**
(`Matrix.PosSemidef`, `Matrix.IsHermitian`, `Matrix.trace`, `Real.sqrt`,
`IsHermitian.eigenvalues`) with zero custom wrapper definitions from `Defs.lean`
in the theorem statements, so any external auditor can verify the paper's main
results in five minutes without opening `Defs.lean`.
-/

set_option autoImplicit false

open scoped Matrix BigOperators ComplexOrder

namespace AccretiveNCSOS.Headline

/-- **Headline Theorem 1 (Shifted Quartic Lower Bound & Zero-Slack Attainment):**
For every `n`, every Hermitian `A, B : Matrix n n ℂ`, and every `c : ℝ` with `A + c I ≥ 0`,
`∑ λ_i(A)⁴ - 2 c² ∑ max(λ_i(A), 0)² ≤ ‖(A + i B)²‖_F²`, with exact equality (`1225/16`) at `n = 2`. -/
theorem elementary_shifted_quartic :
    (∀ {n : Type*} [Fintype n] [DecidableEq n] {A B : Matrix n n ℂ} {c : ℝ}
      (hA : A.IsHermitian) (_hB : B.IsHermitian)
      (_hAc : (A + (c : ℂ) • (1 : Matrix n n ℂ)).PosSemidef),
      let V := A + Complex.I • B
      (∑ i : n, hA.eigenvalues i ^ 4) - 2 * c ^ 2 * (∑ i : n, (max (hA.eigenvalues i) 0) ^ 2) ≤
        (((V * V)ᴴ * (V * V)).trace).re) ∧
    (∃ (A B : Matrix (Fin 2) (Fin 2) ℂ) (hA : A.IsHermitian),
      B.IsHermitian ∧
      (A + (1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).PosSemidef ∧
      let V := A + Complex.I • B
      (∑ i : Fin 2, hA.eigenvalues i ^ 4) -
        2 * (1 / 2 : ℝ) ^ 2 * (∑ i : Fin 2, (max (hA.eigenvalues i) 0) ^ 2) =
        (((V * V)ᴴ * (V * V)).trace).re ∧
      (((V * V)ᴴ * (V * V)).trace).re = (1225 / 16 : ℝ)) := by
  refine ⟨fun hA hB hAc => AccretiveNCSOS.shifted_quartic_spectral_bypass hA hB hAc, ?_⟩
  obtain ⟨hA, hB, hpsd, heq, hval⟩ := AccretiveNCSOS.shifted_quartic_sharpness_witness_psd
  exact ⟨_, _, hA, hB, hpsd, heq, hval⟩

/-- **Headline Theorem 2 (Exact Sharp Sextic Jordan-Split Constant `c₃* = (73 - 13√13)/54`):**
For every `n`, every PSD `A : Matrix n n ℂ`, and every Hermitian `B : Matrix n n ℂ`,
`((73 - 13√13)/54) Re tr(A⁶) ≤ ‖(A + i B)³‖_F²`, with exact attainment on `2 × 2` (`A ≠ 0`). -/
theorem elementary_sextic_jordan_exact_c3star :
    (∀ {n : Type*} [Fintype n] [DecidableEq n] {A B : Matrix n n ℂ},
      A.PosSemidef → B.IsHermitian →
      let A3 := A * A * A
      let V := A + Complex.I • B
      ((73 - 13 * Real.sqrt 13) / 54 : ℝ) * ((A3 * A3).trace).re ≤
        (((V * V * V)ᴴ * (V * V * V)).trace).re) ∧
    (∃ (A B : Matrix (Fin 2) (Fin 2) ℂ),
      A.PosSemidef ∧ B.IsHermitian ∧ A ≠ 0 ∧
      let A3 := A * A * A
      let V := A + Complex.I • B
      (((V * V * V)ᴴ * (V * V * V)).trace).re =
        ((73 - 13 * Real.sqrt 13) / 54 : ℝ) * ((A3 * A3).trace).re) := by
  refine ⟨fun hA hB => AccretiveNCSOS.sextic_jordan_exact_c3star_inequality hA hB, ?_⟩
  have hw := AccretiveNCSOS.sextic_c3star_2x2_sharpness_witness
  dsimp only at hw
  refine ⟨!![1, 0; 0, 0],
    !![0, (Real.sqrt ((Real.sqrt 13 - 1) / 6) : ℂ); (Real.sqrt ((Real.sqrt 13 - 1) / 6) : ℂ), 0],
    hw.1, hw.2.1, ?_, hw.2.2⟩
  intro h0
  have h00 := congrFun (congrFun h0 0) 0
  simp at h00

/-- **Headline Theorem 3 (All-Dimension Octic `831/10000` & Decic `69/10000` Bounds + Unconstrained `n = 3 < 2` Separation):**
(i) For every `n`, every PSD `A`, and every Hermitian `B`,
`(831/10000) Re tr(A⁸) ≤ ‖(A + i B)⁴‖_F²` and `(69/10000) Re tr(A¹⁰) ≤ ‖(A + i B)⁵‖_F²`.
(ii) Unconstrained dimension drop at `r = 4`: every nonzero `2 × 2` PSD `A` and arbitrary `2 × 2`
Hermitian `B` satisfy `(877/10000) Re tr(A⁸) < ‖(A + i B)⁴‖_F²`, whereas an explicit `3 × 3`
PSD/Hermitian pair achieves `‖(A + i B)⁴‖_F² < (832/10000) Re tr(A⁸)`. -/
theorem elementary_octic_jordan_and_decic_unsplit :
    (∀ {n : Type*} [Fintype n] [DecidableEq n] {A B : Matrix n n ℂ},
      A.PosSemidef → B.IsHermitian →
      let V := A + Complex.I • B
      let A2 := A * A
      let A4 := A2 * A2
      let A5 := A4 * A
      (831 / 10000 : ℝ) * ((A4 * A4).trace).re ≤
        ((((V * V) * (V * V))ᴴ * ((V * V) * (V * V))).trace).re ∧
      (69 / 10000 : ℝ) * ((A5 * A5).trace).re ≤
        ((((V * V) * (V * V) * V)ᴴ * ((V * V) * (V * V) * V)).trace).re) ∧
    (∀ {A B : Matrix (Fin 2) (Fin 2) ℂ},
      A.PosSemidef → A ≠ 0 → B.IsHermitian →
      let V := A + Complex.I • B
      let A4 := (A * A) * (A * A)
      (877 / 10000 : ℝ) * ((A4 * A4).trace).re <
        ((((V * V) * (V * V))ᴴ * ((V * V) * (V * V))).trace).re) ∧
    (∃ (A B : Matrix (Fin 3) (Fin 3) ℂ),
      A.PosSemidef ∧ B.IsHermitian ∧
      let V := A + Complex.I • B
      let A4 := (A * A) * (A * A)
      ((((V * V) * (V * V))ᴴ * ((V * V) * (V * V))).trace).re <
        (832 / 10000 : ℝ) * ((A4 * A4).trace).re) := by
  refine ⟨fun hA hB => ⟨AccretiveNCSOS.octic_jordan_831_10000_inequality hA hB,
      AccretiveNCSOS.decic_unsplit_69_10000_inequality hA hB⟩,
    fun hA hAne hB => AccretiveNCSOS.octic_2x2_lower_bound hA hAne hB, ?_⟩
  have hw := AccretiveNCSOS.octic_3x3_matrix_upper_witness
  dsimp only at hw
  exact ⟨_, _, hw.1, hw.2.1, hw.2.2.2.2⟩

/-- **Headline Theorem 4 (All-Order Nilpotent Real-Part Barrier & Sharpness):**
For every `r ≥ 1` and every `n × n` nilpotent matrix `U^r = 0` with `I + U + Uᴴ ≥ 0`,
one has `I + U + Uᴴ ≤ r I`, and the constant `r` is attained for every `r ≥ 1`. -/
theorem elementary_nilpotent_barrier_all_r :
    (∀ {n : Type*} [Fintype n] [DecidableEq n] {r : ℕ} {U : Matrix n n ℂ},
      U ^ r = 0 → (1 + U + Uᴴ).PosSemidef →
      ((r : ℂ) • (1 : Matrix n n ℂ) - (1 + U + Uᴴ)).PosSemidef) ∧
    (∀ (r : ℕ), 1 ≤ r →
      ∃ U : Matrix (Fin r) (Fin r) ℂ,
        U ^ r = 0 ∧ (1 + U + Uᴴ).PosSemidef ∧
        (1 + U + Uᴴ) *ᵥ (fun _ : Fin r => (1 : ℂ)) = (r : ℂ) • (fun _ : Fin r => (1 : ℂ))) :=
  ⟨fun hU hH => AccretiveNCSOS.nilpotent_real_part_barrier hU hH,
   fun r hr => ⟨AccretiveNCSOS.upperOnesMatrix r,
     AccretiveNCSOS.nilpotent_upper_ones_sharp_all_r hr⟩⟩

end AccretiveNCSOS.Headline
