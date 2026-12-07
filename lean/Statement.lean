import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic
import AccretiveNCSOS.Defs

/-!
# Proof-Free Theorem Specification (`Statement.lean`)

Exact proof-free specification of all 17 theorems in the manuscript
*Accretive Matrix Powers, Nilpotent Real-Part Barriers, and Jordan-Split
Noncommutative Sum-of-Squares Inequalities*. Every declaration is verified
against `Solution.lean` by five independent Lean 4 kernels across three languages.
-/

set_option autoImplicit false

open scoped Matrix BigOperators ComplexOrder

universe u

namespace AccretiveNCSOS

section MainStatements

theorem nilpotent_real_part_barrier {n : Type u} [Fintype n] [DecidableEq n] {r : ℕ} {U : Matrix n n ℂ}
    (hUr : U ^ r = 0) (hH : (1 + U + Uᴴ).PosSemidef) :
    ((r : ℂ) • (1 : Matrix n n ℂ) - (1 + U + Uᴴ)).PosSemidef := by
  sorry

theorem shifted_quartic_spectral_bypass {n : Type u} [Fintype n] [DecidableEq n] {A B : Matrix n n ℂ} {c : ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hAc : (A + (c : ℂ) • (1 : Matrix n n ℂ)).PosSemidef) :
    let ev := hA.eigenvalues
    let V := A + Complex.I • B
    (∑ i : n, ev i ^ 4) - 2 * c ^ 2 * (∑ i : n, (max (ev i) 0) ^ 2) ≤ frobSq (V * V) := by
  sorry

theorem sextic_ncsos_23_48_exact_identity {n : Type u} [Fintype n] [DecidableEq n] {R B : Matrix n n ℂ}
    (hR : R.IsHermitian) (hB : B.IsHermitian) :
    let A := R * R
    let A2 := A * A
    let A3 := A2 * A
    let B2 := B * B
    let B3 := B2 * B
    let V := A + Complex.I • B
    48 * frobSq (V * V * V) =
      23 * ((A3 * A3).trace).re
      + frobSq ((5 : ℂ) • A3 - (12 : ℂ) • (R * B2 * R))
      + 12 * frobSq (A2 * B + B * A2 - (2 : ℂ) • (A * B * A) - (2 : ℂ) • B3)
      + 72 * frobSq (A * B * A)
      + 192 * frobSq (A * R * B * R) := by
  sorry

theorem sextic_ncsos_23_48_inequality {n : Type u} [Fintype n] [DecidableEq n] {A B : Matrix n n ℂ}
    (hA : A.PosSemidef) (hB : B.IsHermitian) :
    let A3 := A * A * A
    let V := A + Complex.I • B
    (23 / 48 : ℝ) * ((A3 * A3).trace).re ≤ frobSq (V * V * V) := by
  sorry

theorem sextic_jordan_exact_c3star_inequality {n : Type u} [Fintype n] [DecidableEq n] {A B : Matrix n n ℂ}
    (hA : A.PosSemidef) (hB : B.IsHermitian) :
    let A3 := A * A * A
    let V := A + Complex.I • B
    ((73 - 13 * Real.sqrt 13) / 54 : ℝ) * ((A3 * A3).trace).re ≤ frobSq (V * V * V) := by
  sorry

theorem sextic_unsplit_23_48_dual_ceiling :
    (sexticDualMoment [.R, .R, .R, .R, .R, .R, .R, .R, .R, .R, .R, .R]
      - 2 * sexticDualMoment [.R, .R, .R, .R, .R, .R, .R, .R, .B, .B]
      + 2 * sexticDualMoment [.R, .R, .R, .R, .R, .R, .B, .R, .R, .B]
      + 3 * sexticDualMoment [.R, .R, .R, .R, .B, .R, .R, .R, .R, .B]
      + 3 * sexticDualMoment [.R, .R, .B, .B, .R, .R, .B, .B]
      - 2 * sexticDualMoment [.R, .R, .R, .R, .B, .B, .B, .B]
      + 2 * sexticDualMoment [.R, .R, .B, .B, .B, .R, .R, .B]
      + sexticDualMoment [.B, .B, .B, .B, .B, .B] = 23 / 48)
    ∧ (∀ v : Fin 13 → ℂ,
        0 ≤ ∑ i : Fin 13, ∑ j : Fin 13,
          sexticDualMoment ((rbWeight6Word i).reverse ++ rbWeight6Word j) * (star (v i) * v j).re) := by
  sorry

theorem sextic_unsplit_23_48_sos_impossibility (c : ℝ) (ps : List (Fin 13 → ℂ))
    (hmatch : ∀ u : List RBLetter,
      (ps.map fun p => ∑ i : Fin 13, ∑ j : Fin 13,
        if rbCycRevCanon ((rbWeight6Word i).reverse ++ rbWeight6Word j) = rbCycRevCanon u
        then (star (p i) * p j).re else 0).sum =
      sexticTargetCoeff c (rbCycRevCanon u)) :
    c ≤ 23 / 48 := by
  sorry

theorem octic_ncsos_5_64_inequality {n : Type u} [Fintype n] [DecidableEq n] {A B : Matrix n n ℂ}
    (hA : A.PosSemidef) (hB : B.IsHermitian) :
    let A2 := A * A
    let A4 := A2 * A2
    let V := A + Complex.I • B
    (5 / 64 : ℝ) * ((A4 * A4).trace).re ≤ frobSq ((V * V) * (V * V)) := by
  sorry

theorem octic_jordan_831_10000_inequality {n : Type u} [Fintype n] [DecidableEq n] {A B : Matrix n n ℂ}
    (hA : A.PosSemidef) (hB : B.IsHermitian) :
    let A2 := A * A
    let A4 := A2 * A2
    let V := A + Complex.I • B
    (831 / 10000 : ℝ) * ((A4 * A4).trace).re ≤ frobSq ((V * V) * (V * V)) := by
  sorry

theorem decic_unsplit_69_10000_inequality {n : Type u} [Fintype n] [DecidableEq n] {A B : Matrix n n ℂ}
    (hA : A.PosSemidef) (hB : B.IsHermitian) :
    let A2 := A * A
    let A5 := A2 * A2 * A
    let V := A + Complex.I • B
    (69 / 10000 : ℝ) * ((A5 * A5).trace).re ≤ frobSq ((V * V) * (V * V) * V) := by
  sorry

theorem nilpotent_upper_ones_sharp_all_r {r : ℕ} (hr : 1 ≤ r) :
    let U := upperOnesMatrix r
    U ^ r = 0 ∧
      (1 + U + Uᴴ).PosSemidef ∧
      (1 + U + Uᴴ) *ᵥ (fun _ : Fin r => (1 : ℂ)) = (r : ℂ) • (fun _ : Fin r => (1 : ℂ)) := by
  sorry

theorem shifted_quartic_sharpness_witness_psd :
    let A : Matrix (Fin 2) (Fin 2) ℂ := !![3, 0; 0, -(1 / 2 : ℂ)]
    let s : ℝ := Real.sqrt (3 / 2)
    let B : Matrix (Fin 2) (Fin 2) ℂ := !![0, (s : ℂ); (s : ℂ), 0]
    let V := A + Complex.I • B
    ∃ hA : A.IsHermitian, B.IsHermitian ∧
      (A + (1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).PosSemidef ∧
      (∑ i : Fin 2, hA.eigenvalues i ^ 4) -
        2 * (1 / 2 : ℝ) ^ 2 * (∑ i : Fin 2, (max (hA.eigenvalues i) 0) ^ 2) = frobSq (V * V) ∧
      frobSq (V * V) = (1225 / 16 : ℝ) := by
  sorry

theorem sextic_c3star_2x2_sharpness_witness :
    let xstar : ℝ := (Real.sqrt 13 - 1) / 6
    let s : ℝ := Real.sqrt xstar
    let A : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 0]
    let B : Matrix (Fin 2) (Fin 2) ℂ := !![0, (s : ℂ); (s : ℂ), 0]
    let V := A + Complex.I • B
    let A3 := A * A * A
    A.PosSemidef ∧ B.IsHermitian ∧
      frobSq (V * V * V) = ((73 - 13 * Real.sqrt 13) / 54 : ℝ) * ((A3 * A3).trace).re := by
  sorry

theorem octic_2x2_lower_bound {A B : Matrix (Fin 2) (Fin 2) ℂ}
    (hA : A.PosSemidef) (hA_ne : A ≠ 0) (hB : B.IsHermitian) :
    let V := A + Complex.I • B
    let A4 := (A * A) * (A * A)
    (877 / 10000 : ℝ) * ((A4 * A4).trace).re < frobSq ((V * V) * (V * V)) := by
  sorry

theorem octic_3x3_matrix_upper_witness :
    let x : ℝ := 416 / 1000
    let y : ℝ := 73 / 1000
    let sx : ℝ := Real.sqrt x
    let sy : ℝ := Real.sqrt y
    let A : Matrix (Fin 3) (Fin 3) ℂ := !![1, 0, 0; 0, 0, 0; 0, 0, 0]
    let B : Matrix (Fin 3) (Fin 3) ℂ := !![0, (sx : ℂ), 0; (sx : ℂ), 0, (sy : ℂ); 0, (sy : ℂ), 0]
    let V := A + Complex.I • B
    let A4 := (A * A) * (A * A)
    A.PosSemidef ∧ B.IsHermitian ∧ B.trace = 0 ∧ (A * B).trace = 0 ∧
      frobSq ((V * V) * (V * V)) < (832 / 10000 : ℝ) * ((A4 * A4).trace).re := by
  sorry

theorem sextic_indefinite_U3_witness :
    let U3 : Matrix (Fin 3) (Fin 3) ℂ := !![0, 1, 1; 0, 0, 1; 0, 0, 0]
    let A : Matrix (Fin 3) (Fin 3) ℂ := (1 / 2 : ℂ) • (U3 + U3ᴴ)
    let B : Matrix (Fin 3) (Fin 3) ℂ := (-(Complex.I / 2)) • (U3 - U3ᴴ)
    let A3 := A * A * A
    A.IsHermitian ∧ B.IsHermitian ∧ A + Complex.I • B = U3 ∧
      frobSq ((A + Complex.I • B) * (A + Complex.I • B) * (A + Complex.I • B)) = 0 ∧
      ((A3 * A3).trace).re = (33 / 32 : ℝ) := by
  sorry

theorem octic_indefinite_U4_witness :
    let U4 : Matrix (Fin 4) (Fin 4) ℂ :=
      !![0, 1, 1, 1; 0, 0, 1, 1; 0, 0, 0, 1; 0, 0, 0, 0]
    let A : Matrix (Fin 4) (Fin 4) ℂ := (1 / 2 : ℂ) • (U4 + U4ᴴ)
    let B : Matrix (Fin 4) (Fin 4) ℂ := (-(Complex.I / 2)) • (U4 - U4ᴴ)
    let A2 := A * A
    let A4 := A2 * A2
    A.IsHermitian ∧ B.IsHermitian ∧ A + Complex.I • B = U4 ∧
      frobSq (((A + Complex.I • B) * (A + Complex.I • B)) * ((A + Complex.I • B) * (A + Complex.I • B))) = 0 ∧
      ((A4 * A4).trace).re = (1641 / 64 : ℝ) := by
  sorry

end MainStatements

end AccretiveNCSOS
