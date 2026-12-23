module

public import HodgeLean.Foundations.Motives.CorrespondenceNormalizedPrimeClass
public import HodgeLean.Adapters.NormalConeB4aClassSupport
public import HodgeLean.Adapters.CycleClassFlatPullbackDefs

@[expose] public section

/-! # Supported relative realization for rational cycles
-/

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open AlgebraicTopology.Singular TopologicalSpace Classical
open HodgeLean.Adapters HodgeLean.RealDefs
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false

set_option quotPrecheck false in
local notation "TopCat.Sheaf.supportH" => _root_.TopCat.Sheaf.supportH.{0, 0}

/-- Forget support and compare relative singular cohomology with rational sheaf cohomology. -/
def supportedRelativeToField
    (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (S : Set (ComplexPoint X)) (n : ℕ) :
    RelativeCohomology ℚ (neighborhoodSupportComplementPair Set.univ S) n →+ HQ X n :=
  (singularToFieldCohomology ℚ X n).comp
    ((cohomologyMap ℚ n
      (TopCat.ofHom ⟨(Homeomorph.Set.univ (ComplexPoint X)).symm,
        (Homeomorph.Set.univ (ComplexPoint X)).symm.continuous⟩)).toAddMonoidHom.comp
      (relativeCohomologyToAbsolute ℚ
        (neighborhoodSupportComplementPair (Set.univ : Set (ComplexPoint X)) S) n).toAddMonoidHom)

/-- The relative realization agrees with forgetting support in the sheaf model. -/
theorem supportedRelativeToField_supportedSingularClass
    (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (S : Closeds (ComplexPoint X)) (n : ℕ)
    (u : TopCat.Sheaf.supportH (TopCat.of (ComplexPoint X)) S
      ((TopCat.Sheaf.constantFunctor (TopCat.of (ComplexPoint X))).obj (AddCommGrpCat.of ℚ)) n) :
    supportedRelativeToField X S n (supportedSingularClass X S n u) =
      ComplexPoint.forgetSupport ℚ X S n u :=
  bh11_forget_support_singular X S n u

/-- Relative realization is unchanged after enlarging the support. -/
theorem supportedRelativeToField_enlarge
    (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    {S T : Closeds (ComplexPoint X)} (h : S ≤ T) (n : ℕ)
    (u : TopCat.Sheaf.supportH (TopCat.of (ComplexPoint X)) S
      ((TopCat.Sheaf.constantFunctor (TopCat.of (ComplexPoint X))).obj (AddCommGrpCat.of ℚ)) n) :
    supportedRelativeToField X T n
      (relativeCohomologyMap ℚ n
        (neighborhoodSupportEnlargePairMap Set.univ (SetLike.coe_subset_coe.mpr h))
        (supportedSingularClass X S n u)) = ComplexPoint.forgetSupport ℚ X S n u := by
  have heq := supportedSingularClass_restrict X h n u
  change supportedSingularClass X T n (supportEnlarge X h n u) =
    relativeCohomologyMap ℚ n
      (neighborhoodSupportEnlargePairMap Set.univ (SetLike.coe_subset_coe.mpr h))
      (supportedSingularClass X S n u) at heq
  rw [← heq, supportedRelativeToField_supportedSingularClass]
  exact (forgetSupport_restrict X h n u).symm

end HodgeLean.Foundations.Motives
