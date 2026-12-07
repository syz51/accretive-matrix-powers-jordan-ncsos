import Solution
import Headline

/-!
# Axiom Verification Target (`AccretiveNCSOS.VerifyAxioms`)

Prints the axiom dependencies of all 17 comparator-checked theorems and all 4
headline corollaries. Every theorem depends only on `[propext, Classical.choice, Quot.sound]`.
-/

#print axioms AccretiveNCSOS.nilpotent_real_part_barrier
#print axioms AccretiveNCSOS.shifted_quartic_spectral_bypass
#print axioms AccretiveNCSOS.sextic_ncsos_23_48_exact_identity
#print axioms AccretiveNCSOS.sextic_ncsos_23_48_inequality
#print axioms AccretiveNCSOS.sextic_jordan_exact_c3star_inequality
#print axioms AccretiveNCSOS.sextic_unsplit_23_48_dual_ceiling
#print axioms AccretiveNCSOS.sextic_unsplit_23_48_sos_impossibility
#print axioms AccretiveNCSOS.octic_ncsos_5_64_inequality
#print axioms AccretiveNCSOS.octic_jordan_831_10000_inequality
#print axioms AccretiveNCSOS.decic_unsplit_69_10000_inequality
#print axioms AccretiveNCSOS.nilpotent_upper_ones_sharp_all_r
#print axioms AccretiveNCSOS.shifted_quartic_sharpness_witness_psd
#print axioms AccretiveNCSOS.sextic_c3star_2x2_sharpness_witness
#print axioms AccretiveNCSOS.octic_2x2_lower_bound
#print axioms AccretiveNCSOS.octic_3x3_matrix_upper_witness
#print axioms AccretiveNCSOS.sextic_indefinite_U3_witness
#print axioms AccretiveNCSOS.octic_indefinite_U4_witness

#print axioms AccretiveNCSOS.Headline.elementary_shifted_quartic
#print axioms AccretiveNCSOS.Headline.elementary_sextic_jordan_exact_c3star
#print axioms AccretiveNCSOS.Headline.elementary_octic_jordan_and_decic_unsplit
#print axioms AccretiveNCSOS.Headline.elementary_nilpotent_barrier_all_r
