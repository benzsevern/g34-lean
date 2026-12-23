module

public import HodgeLean.Foundations.Motives.CorrespondenceIntegerBilinearDescent
public import HodgeLean.Foundations.Motives.CorrespondenceTensorCycleHomologyLeftKernel
public import HodgeLean.Foundations.Motives.CorrespondenceTensorCycleHomologyRightKernel

@[expose] public section

noncomputable section
open CategoryTheory
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false

/-- The actual global cocycle tensor map descends to an integer-bilinear map on both cohomology groups. -/
def additiveSheafGlobalCohomologyTensorProduct (Y : TopCat.{0})
    (I J : CochainComplex (TopCat.Sheaf AddCommGrpCat.{0} Y) ℕ) (p q : ℕ) :
    (TopCat.Sheaf.globalSectionsComplexInt Y
      (I.extend ComplexShape.embeddingUpNat)).homology (p : ℤ) →ₗ[ℤ]
    (TopCat.Sheaf.globalSectionsComplexInt Y
      (J.extend ComplexShape.embeddingUpNat)).homology (q : ℤ) →ₗ[ℤ]
    (TopCat.Sheaf.globalSectionsComplexInt Y
      ((additiveSheafTensorComplex Y I J).extend ComplexShape.embeddingUpNat)).homology
        ((p + q : ℕ) : ℤ) := by
  let G := TopCat.Sheaf.globalSectionsComplexInt Y (I.extend ComplexShape.embeddingUpNat)
  let H := TopCat.Sheaf.globalSectionsComplexInt Y (J.extend ComplexShape.embeddingUpNat)
  let qI := (G.homologyπ (p : ℤ)).hom.toIntLinearMap
  let qJ := (H.homologyπ (q : ℤ)).hom.toIntLinearMap
  let B := additiveSheafTensorGlobalCycleHomologyBilinear Y I J p q
  have hI : qI.ker ≤ B.ker := by
    intro z hz
    apply LinearMap.mem_ker.mpr
    apply LinearMap.ext
    intro w
    exact additiveSheafTensorGlobalCycleHomologyBilinear_left_kernel Y I J p q z w
      (LinearMap.mem_ker.mp hz)
  have hJ : qJ.ker ≤ B.flip.ker := by
    intro w hw
    apply LinearMap.mem_ker.mpr
    apply LinearMap.ext
    intro z
    exact additiveSheafTensorGlobalCycleHomologyBilinear_right_kernel Y I J p q z w
      (LinearMap.mem_ker.mp hw)
  have hqI : Function.Surjective qI := (AddCommGrpCat.epi_iff_surjective (G.homologyπ (p : ℤ))).mp inferInstance
  have hqJ : Function.Surjective qJ := (AddCommGrpCat.epi_iff_surjective (H.homologyπ (q : ℤ))).mp inferInstance
  exact integerBilinearDescendSurjective qI qJ hqI hqJ B hI hJ

end HodgeLean.Foundations.Motives
