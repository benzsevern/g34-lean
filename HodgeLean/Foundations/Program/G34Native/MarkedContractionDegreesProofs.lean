module

public import HodgeLean.Foundations.Program.CycleFoundationsIntegration
public import HodgeLean.Foundations.Program.CycleFoundationsDimension
public import HodgeLean.Foundations.Program.G34Native.SignedSchoenContractionChecksDefs

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint MonoidalCategory
open HodgeLean.Adapters HodgeLean.RealDefs HodgeLean.Foundations
open HodgeLean.Foundations.Program HodgeLean.Papers
open scoped CategoryTheory.MonObj TensorProduct BigOperators

namespace HodgeLean.Foundations.Program.G34Native

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
public theorem orderedProductVariety_dim_eq_sum_aux
    {r : ℕ} (Q : Fin r → AbelianQuotient.Variety) :
    TopologicalSpace.dim (orderedProductVariety Q).X.left =
      ∑ j, TopologicalSpace.dim (Q j).X.left := by
  induction r with
  | zero =>
    rw [Fin.sum_univ_zero]
    change TopologicalSpace.dim (PrimeSpectrum ℂ) = 0
    unfold TopologicalSpace.dim
    rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim, ringKrullDim_eq_zero_of_field]
    rfl
  | succ r ih =>
    rw [Fin.sum_univ_succ]
    let tail := orderedProductVariety (fun j : Fin r => Q j.succ)
    have htail : TopologicalSpace.dim tail.X.left =
        ∑ j : Fin r, TopologicalSpace.dim (Q j.succ).X.left :=
      ih (fun j => Q j.succ)
    change TopologicalSpace.dim ((Q 0).X ⊗ tail.X).left = _
    exact cfd_product_dimension (Q 0).X tail.X _ _ rfl htail

public theorem contraction_degree_equations_of_even_degree_aux
    (q d v : ℕ) (hv : v ≤ 2 * d) (heven : v % 2 = 0) :
    (2 * q + v = 2 * (q + v / 2)) ∧ (v + 2 * (d - v / 2) = 2 * d) := by
  have hdouble : 2 * (v / 2) = v :=
    Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero heven)
  have hhalf : v / 2 ≤ d := by omega
  constructor
  · rw [Nat.mul_add, hdouble]
  · calc
      v + 2 * (d - v / 2) = 2 * (v / 2) + 2 * (d - v / 2) :=
        congrArg (· + 2 * (d - v / 2)) hdouble.symm
      _ = 2 * d := by rw [← Nat.mul_add, Nat.add_sub_of_le hhalf]

public theorem contraction_trace_ne_zero_of_cycle_degree_aux
    (B : Over (Spec ↧ℂ)) [IsIntegral B.left] [Smooth B.hom] [IsProjective B.hom]
    (d : ℕ) (I : HQ B (2 * d) ≃ₗ[ℚ] ℚ)
    (t : AlgebraicCycle B.left ℚ)
    (ht : I (ccm3_cycleClass B d t) = AlgebraicCycle.degree B.hom t)
    (hdeg : 0 < AlgebraicCycle.degree B.hom t)
    (a : ℂ) (ha : a ≠ 0)
    (w : ℂ ⊗[ℚ] HQ B (2 * d))
    (hw : w = a ⊗ₜ[ℚ] ccm3_cycleClass B d t) :
    TensorProduct.AlgebraTensorModule.rid ℚ ℂ ℂ (I.toLinearMap.baseChange ℂ w) ≠ 0 := by
  rw [hw, LinearMap.baseChange_tmul, TensorProduct.AlgebraTensorModule.rid_tmul]
  change I (ccm3_cycleClass B d t) • a ≠ 0
  rw [ht, Algebra.smul_def]
  exact mul_ne_zero (Rat.cast_ne_zero.mpr (ne_of_gt hdeg)) ha

end HodgeLean.Foundations.Program.G34Native
