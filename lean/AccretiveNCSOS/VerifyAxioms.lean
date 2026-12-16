import Solution
import Headline

/-!
# Axiom Verification Target (`AccretiveNCSOS.VerifyAxioms`)

Prints the axiom dependencies of all 7 comparator-checked Table-A theorems, all 3
headline corollaries, and the Table-B auxiliary declarations. Every theorem depends
only on `[propext, Classical.choice, Quot.sound]`.
-/

-- Table A (comparator.json, 7 theorems)
#print axioms AccretiveNCSOS.shifted_quartic_sharp_lower_bound
#print axioms AccretiveNCSOS.sextic_ncsos_23_48_exact_identity
#print axioms AccretiveNCSOS.sextic_unsplit_23_48_sos_impossibility
#print axioms AccretiveNCSOS.sextic_jordan_exact_c3star_sharp
#print axioms AccretiveNCSOS.octic_jordan_831_10000_inequality
#print axioms AccretiveNCSOS.decic_unsplit_69_10000_inequality
#print axioms AccretiveNCSOS.octic_dimension_drop_n3_lt_n2

-- Headline showcase (3 raw-Mathlib corollaries)
#print axioms AccretiveNCSOS.Headline.elementary_shifted_quartic
#print axioms AccretiveNCSOS.Headline.elementary_sextic_jordan_exact_c3star
#print axioms AccretiveNCSOS.Headline.elementary_octic_jordan_and_decic_unsplit

-- Table B (known / dominated / auxiliary completeness declarations)
#print axioms AccretiveNCSOS.nilpotent_real_part_barrier
#print axioms AccretiveNCSOS.nilpotent_upper_ones_sharp_all_r
#print axioms AccretiveNCSOS.octic_ncsos_5_64_inequality
#print axioms AccretiveNCSOS.hermitian_jordan_split
#print axioms AccretiveNCSOS.sextic_ncsos_23_48_inequality
#print axioms AccretiveNCSOS.sextic_unsplit_23_48_dual_ceiling
