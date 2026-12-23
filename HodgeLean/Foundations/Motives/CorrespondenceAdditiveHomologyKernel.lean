module

public import Mathlib.Algebra.Homology.ShortComplex.Ab
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex

@[expose] public section

noncomputable section
open CategoryTheory
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

/-- A global cycle has zero cohomology class exactly when it comes from the preceding differential. -/
theorem additiveComplex_homologyπ_eq_zero_iff_boundary
    (K : CochainComplex AddCommGrpCat.{0} ℤ) (i n : ℤ)
    (hin : (ComplexShape.up ℤ).Rel i n) (z : K.cycles n) :
    K.homologyπ n z = 0 ↔ ∃ x : K.X i, K.toCycles i n x = z := by
  let S := ShortComplex.mk (K.toCycles i n) (K.homologyπ n) (K.toCycles_comp_homologyπ i n)
  have hS : S.Exact := ShortComplex.exact_of_g_is_cokernel S
    (K.homologyIsCokernel i n ((ComplexShape.up ℤ).prev_eq' hin))
  exact (S.ab_exact_iff_function_exact.mp hS) z

end HodgeLean.Foundations.Motives
