module

public import HodgeLean.Foundations.SingularComparison
public import HodgeLean.Foundations.Program.SchoenTransferQ2ComparisonNormalization
public import HodgeLean.Adapters.HolomorphicPeriodsComparisonProofs
public import HodgeLean.Foundations.Library.Topology.RationalSheafComparison
public import HodgeLean.Foundations.Library.AlgebraicGeometry.ComplexTopology.Basis

@[expose] public section

/-! # Proof obligations for `HodgeLean.Foundations.SingularComparisonNatural` (P-d unit PD3)
-/

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
namespace HodgeLean.Foundations

theorem rationalCohomologyLinearEquivSingular_eq_comparison_aux (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (hX : ∀ (x : ComplexPoint X) (U : Opens (ComplexPoint X)), x ∈ U →
      ∃ V : Opens (ComplexPoint X), x ∈ V ∧ ContractibleSpace V ∧ V ≤ U) (n : ℕ)
    (v : AlgebraicTopology.Singular.Cohomology ℚ (TopCat.of (ComplexPoint X)) n) :
    (rationalCohomologyLinearEquivSingular X n).symm v =
      HodgeLean.Topology.RationalSheafComparison.comparison (TopCat.of (ComplexPoint X)) hX n v := by
  have h := HodgeLean.Adapters.singularToFieldCohomology_rationalCohomologyLinearEquivSingular X n
    ((rationalCohomologyLinearEquivSingular X n).symm v)
  rw [LinearEquiv.apply_symm_apply] at h
  rw [HodgeLean.Foundations.Program.Q2.comparison_eq_singularToFieldCohomology X hX n v]
  exact h.symm

theorem comparisonSing_natural_aux (X Y : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (f : TopCat.of (ComplexPoint X) ⟶ TopCat.of (ComplexPoint Y)) (n : ℕ)
    (v : AlgebraicTopology.Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y)) n) :
    (rationalCohomologyLinearEquivSingular X n).symm
        (AlgebraicTopology.Singular.cohomologyMap ℚ n f v) =
      HodgeLean.Topology.RationalSheafComparison.sheafPullback f n
        ((rationalCohomologyLinearEquivSingular Y n).symm v) := by
  letI (U : Opens (TopCat.of (ComplexPoint X))) : ParacompactSpace U := openParacompactSpace X U
  letI (U : Opens (TopCat.of (ComplexPoint Y))) : ParacompactSpace U := openParacompactSpace Y U
  rw [rationalCohomologyLinearEquivSingular_eq_comparison_aux X (ComplexTopology.finiteType_basis X),
    rationalCohomologyLinearEquivSingular_eq_comparison_aux Y (ComplexTopology.finiteType_basis Y)]
  exact HodgeLean.Topology.RationalSheafComparison.comparison_naturality _
    (ComplexTopology.finiteType_basis X) _ (ComplexTopology.finiteType_basis Y) f n v

end HodgeLean.Foundations
