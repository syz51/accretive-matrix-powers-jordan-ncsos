import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic

/-!
# Core Definitions (`AccretiveNCSOS.Defs`)

Minimal human-auditable definitions shared between the proof-free theorem specification
(`Statement.lean`) and the zero-`sorry` proof modules (`Solution.lean`):

1. `frobSq`: squared Frobenius (Hilbert–Schmidt) norm `‖M‖_F² = Re tr(Mᴴ M)`;
2. `psdSqrt`: positive semidefinite square root `A^{1/2}` of a PSD matrix `A`;
3. `upperOnesMatrix`: strictly upper-triangular `r × r` all-ones nilpotent matrix `U_r`;
4. `RBLetter`, `rbWeight6Word`, `rbCycRevCanon`, `sexticTargetCoeff`, `sexticDualMoment`:
   exact free `∗`-algebra word basis (all 13 weight-6 words in `(R, B)` with `w(R) = 1, w(B) = 2`),
   cyclic-reversal canonicalization, sextic objective coefficients, and rational dual pseudo-moment
   functional (with `t_{R³ B² R B²} = 25/144`) for the unsplit degree-6 NC-SOS impossibility theorem.
-/

set_option autoImplicit false

open scoped Matrix BigOperators ComplexOrder

namespace AccretiveNCSOS

section CoreDefs

variable {n : Type*} [Fintype n]

/-- Squared Frobenius (Hilbert–Schmidt) norm `‖M‖_F² = Re tr(Mᴴ M)`. -/
def frobSq (M : Matrix n n ℂ) : ℝ :=
  ((Mᴴ * M).trace).re

/-- Positive semidefinite square root `A^{1/2} = U diag(√λ_i) Uᴴ` of a PSD matrix `A`. -/
noncomputable def psdSqrt {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix m m ℂ} (hA : A.PosSemidef) : Matrix m m ℂ :=
  Unitary.conjStarAlgAut ℂ (Matrix m m ℂ) hA.isHermitian.eigenvectorUnitary
    (Matrix.diagonal (fun i => (Real.sqrt (hA.isHermitian.eigenvalues i) : ℂ)))

/-- Strictly upper-triangular `r × r` all-ones nilpotent matrix `U_r` (`(U_r)_{ij} = 1` iff `i < j`). -/
def upperOnesMatrix (r : ℕ) : Matrix (Fin r) (Fin r) ℂ :=
  Matrix.of fun i j => if i < j then 1 else 0

/-- Generators of the free `∗`-algebra `ℂ⟨R, B⟩` with Hermitian `R` (`A = R²`, weight `1`)
and Hermitian `B` (weight `2`). -/
inductive RBLetter : Type
  | R
  | B
  deriving DecidableEq, Repr

/-- Lexicographic order on `List RBLetter` (`R < B`). -/
def rbListLe : List RBLetter → List RBLetter → Bool
  | [], _ => true
  | _ :: _, [] => false
  | RBLetter.R :: _, RBLetter.B :: _ => true
  | RBLetter.B :: _, RBLetter.R :: _ => false
  | RBLetter.R :: xs, RBLetter.R :: ys => rbListLe xs ys
  | RBLetter.B :: xs, RBLetter.B :: ys => rbListLe xs ys

/-- All cyclic rotations of a word in `{R, B}`. -/
def rbRotations (w : List RBLetter) : List (List RBLetter) :=
  (List.range w.length).map fun k => w.drop k ++ w.take k

/-- Canonical representative of a word in `{R, B}` under cyclic shift and reversal (`w ↦ w^*`). -/
def rbCycRevCanon (w : List RBLetter) : List RBLetter :=
  let cands := rbRotations w ++ rbRotations w.reverse
  cands.foldl (fun acc x => if rbListLe x acc then x else acc) w

/-- Complete list of all 13 weight-6 monomials in `(R, B)` (`w(R) = 1, w(B) = 2`):
indices `0..6` are the 7 even-in-`B` words (`R⁶, R²B², RBRB, RB²R, BR²B, BRBR, B²R²`),
and indices `7..12` are the 6 odd-in-`B` words (`R⁴B, R³BR, R²BR², RBR³, BR⁴, B³`). -/
def rbWeight6Word : Fin 13 → List RBLetter
  | ⟨0, _⟩  => [.R, .R, .R, .R, .R, .R]
  | ⟨1, _⟩  => [.R, .R, .B, .B]
  | ⟨2, _⟩  => [.R, .B, .R, .B]
  | ⟨3, _⟩  => [.R, .B, .B, .R]
  | ⟨4, _⟩  => [.B, .R, .R, .B]
  | ⟨5, _⟩  => [.B, .R, .B, .R]
  | ⟨6, _⟩  => [.B, .B, .R, .R]
  | ⟨7, _⟩  => [.R, .R, .R, .R, .B]
  | ⟨8, _⟩  => [.R, .R, .R, .B, .R]
  | ⟨9, _⟩  => [.R, .R, .B, .R, .R]
  | ⟨10, _⟩ => [.R, .B, .R, .R, .R]
  | ⟨11, _⟩ => [.B, .R, .R, .R, .R]
  | ⟨12, _⟩ => [.B, .B, .B]

/-- Coefficient of each canonical weight-12 cyclic-reversal orbit in the formal trace expansion
of `‖(R² + i B)³‖_F² - c Re tr(R¹²)`. -/
def sexticTargetCoeff (c : ℝ) (w : List RBLetter) : ℝ :=
  match w with
  | [.R, .R, .R, .R, .R, .R, .R, .R, .R, .R, .R, .R] => 1 - c
  | [.R, .R, .R, .R, .R, .R, .R, .R, .B, .B]         => -2
  | [.R, .R, .R, .R, .R, .R, .B, .R, .R, .B]         => 2
  | [.R, .R, .R, .R, .B, .R, .R, .R, .R, .B]         => 3
  | [.R, .R, .R, .R, .B, .B, .B, .B]                 => -2
  | [.R, .R, .B, .R, .R, .B, .B, .B]                 => 2
  | [.R, .R, .B, .B, .R, .R, .B, .B]                 => 3
  | [.B, .B, .B, .B, .B, .B]                         => 1
  | _                                                 => 0

/-- Scaled (`× 144`) integer dual pseudo-moment functional on canonical weight-12 cyclic-reversal
orbits in `{R, B}`: sets the eight `(A, B)`-orbit values to `(144, 60, 0, 0, 30, 0, 25, 30)`,
sets the single non-`(A, B)` orbit `R³ B² R B²` to `25`, and sets all remaining orbits
(including all odd-`B` orbits and the other six non-`(A, B)` even-`B` orbits) to `0`. -/
def sexticDualMoment144 (w : List RBLetter) : ℤ :=
  match w with
  | [.R, .R, .R, .R, .R, .R, .R, .R, .R, .R, .R, .R] => 144
  | [.R, .R, .R, .R, .R, .R, .R, .R, .B, .B]         => 60
  | [.R, .R, .R, .R, .B, .B, .B, .B]                 => 30
  | [.R, .R, .B, .B, .R, .R, .B, .B]                 => 25
  | [.B, .B, .B, .B, .B, .B]                         => 30
  | [.R, .R, .R, .B, .B, .R, .B, .B]                 => 25
  | _                                                 => 0

/-- Real-valued dual pseudo-moment functional `L(w)` on arbitrary weight-12 words in `{R, B}`. -/
noncomputable def sexticDualMoment (w : List RBLetter) : ℝ :=
  (sexticDualMoment144 (rbCycRevCanon w) : ℝ) / 144

end CoreDefs

end AccretiveNCSOS
