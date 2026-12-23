module

public import HodgeLean.Foundations.WitnessSelection.StageTwo.ProjectivePairProjectiveMatrix
public import HodgeLean.Foundations.WitnessSelection.StageTwo.ProjectivePairKernelContinuity
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Projective

@[expose] public section

/-! A compact matrix embedding of finite-dimensional complex projective space. -/
noncomputable section
set_option maxHeartbeats 400000
open scoped LinearAlgebra.Projectivization
namespace HodgeLean.WitnessSelection.StageTwo

/-- The Hermitian matrix realization is a closed topological embedding of complex projective space.
Source: Bochnak, Coste and Roy, Real Algebraic Geometry (1998), §§2.1–2.2;
Hartshorne, Algebraic Geometry, II.2 and II.7. -/
theorem s2e_pair_projectiveMatrix_isClosedEmbedding (n : ℕ) :
    Topology.IsClosedEmbedding
      (s2e_pair_projectiveMatrix (ι := Fin (n + 1))) := by
  have hc : Continuous (s2e_pair_projectiveMatrix (ι := Fin (n + 1))) := by
    apply isQuotientMap_quotient_mk'.continuous_iff.mpr
    exact s2e_pair_projectiveKernel_continuous
  exact hc.isClosedEmbedding s2e_pair_projectiveMatrix_injective

end HodgeLean.WitnessSelection.StageTwo
