import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic
import AccretiveNCSOS.Defs

/-!
# Minimal Shared Matrix Positivity Helpers (`AccretiveNCSOS.CoreHelpers`)

Four elementary trace/Frobenius positivity lemmas shared across the shifted-quartic and
NC-SOS proof modules.
-/

set_option autoImplicit false

open scoped Matrix BigOperators ComplexOrder

namespace AccretiveNCSOS

section Helpers

variable {n : Type*} [Fintype n]

lemma frobSq_nonneg (M : Matrix n n ℂ) : 0 ≤ frobSq M := by
  have hpsd : (Mᴴ * M).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self M
  exact (Complex.le_def.mp hpsd.trace_nonneg).1

lemma re_trace_conjTranspose (A : Matrix n n ℂ) :
    ((Aᴴ).trace).re = (A.trace).re := by
  rw [Matrix.trace_conjTranspose]
  exact Complex.conj_re A.trace

lemma posSemidef_quad_re_nonneg {M : Matrix n n ℂ}
    (hM : M.PosSemidef) (x : n → ℂ) :
    0 ≤ (star x ⬝ᵥ (M *ᵥ x)).re :=
  (Complex.le_def.mp (hM.dotProduct_mulVec_nonneg x)).1

lemma re_trace_mul_posSemidef_nonneg [DecidableEq n] {A B : Matrix n n ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ ((A * B).trace).re := by
  have hAh : A.IsHermitian := hA.isHermitian
  have heig_nonneg : ∀ i : n, 0 ≤ hAh.eigenvalues i :=
    hAh.posSemidef_iff_eigenvalues_nonneg.mp hA
  set U : Matrix n n ℂ := (hAh.eigenvectorUnitary : Matrix n n ℂ)
  set D : Matrix n n ℂ := Matrix.diagonal (RCLike.ofReal ∘ hAh.eigenvalues)
  have hspec : A = U * D * Uᴴ := by
    simpa [U, D, Matrix.star_eq_conjTranspose] using hAh.spectral_theorem
  set C : Matrix n n ℂ := Uᴴ * B * U
  have htr : (A * B).trace = (D * C).trace := by
    calc
      (A * B).trace = (U * D * Uᴴ * B).trace := by rw [hspec]
      _ = (U * (D * Uᴴ * B)).trace := by simp only [Matrix.mul_assoc]
      _ = (D * Uᴴ * B * U).trace := Matrix.trace_mul_comm _ _
      _ = (D * C).trace := by simp only [C, Matrix.mul_assoc]
  have hUBU : C.PosSemidef := hB.conjTranspose_mul_mul_same U
  rw [htr]
  simp only [D, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply, ite_mul,
    zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Function.comp_apply, Complex.re_sum]
  refine Finset.sum_nonneg fun i _ => ?_
  have hdiag_nonneg : 0 ≤ (C i i).re := by
    have hq := posSemidef_quad_re_nonneg hUBU (Pi.single i 1)
    simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using hq
  have h_re : ((RCLike.ofReal (hAh.eigenvalues i) : ℂ) * C i i).re =
      hAh.eigenvalues i * (C i i).re := by
    simp [Complex.mul_re]
  rw [h_re]
  exact mul_nonneg (heig_nonneg i) hdiag_nonneg

end Helpers

end AccretiveNCSOS
