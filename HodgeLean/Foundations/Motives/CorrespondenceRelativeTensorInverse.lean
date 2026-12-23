module

public import HodgeLean.Foundations.Motives.CorrespondenceRelativeProductAlexanderWhitney
public import HodgeLean.Foundations.Motives.CorrespondenceTensorHomotopyNaturality
public import HodgeLean.Foundations.Motives.CorrespondenceCokernelHomotopy

@[expose] public section

/-! # Original inverse tensor comparison on actual relative chain quotients
-/
noncomputable section
open CategoryTheory Limits AlgebraicTopology.Singular
open HodgeLean.Foundations.Singular
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The original tensor inverse homotopy vanishes on the actual subspace
chains after projection to the original relative tensor quotient.
Source: Hatcher, Algebraic Topology, §3.2, relative Eilenberg--Zilber. -/
theorem rightProductTensorInclusion_homotopy_zero (X : TopCat.{0}) (P : TopPair.{0})
    (i j : ℕ) :
    (rightProductTensorInclusion X P).f i ≫
      (tensorComparisonHomotopy X P.fst).hom i j ≫
        (cokernel.π (rightProductTensorInclusion X P)).f j = 0 := by
  have hn := tensorComparisonHomotopy_naturality (𝟙 X) P.map i j
  change (rightProductTensorInclusion X P).f i ≫
      (tensorComparisonHomotopy X P.fst).hom i j =
    (tensorComparisonHomotopy X P.snd).hom i j ≫
      (rightProductTensorInclusion X P).f j at hn
  rw [← Category.assoc, hn, Category.assoc]
  have hc : (rightProductTensorInclusion X P).f j ≫
      (cokernel.π (rightProductTensorInclusion X P)).f j = 0 := by
    simpa only [HomologicalComplex.comp_f, HomologicalComplex.zero_f] using
      congrArg (fun k => k.f j) (cokernel.condition (rightProductTensorInclusion X P))
  rw [hc, comp_zero]

/-- The actual relative tensor comparison composite retains the original
absolute comparison composite under its actual quotient projection.
Source: Hatcher, Algebraic Topology, §3.2, relative Eilenberg--Zilber. -/
theorem rightRelativeTensorComposite_quotient (X : TopCat.{0}) (P : TopPair.{0}) :
    cokernel.π (rightProductTensorInclusion X P) ≫
        (rightRelativeProductComparison X P ≫ rightRelativeAlexanderWhitney X P) =
      (tensorProductComparison X P.fst ≫ productAlexanderWhitney X P.fst) ≫
        cokernel.π (rightProductTensorInclusion X P) := by
  rw [← Category.assoc, rightRelativeProductComparison_quotient, Category.assoc,
    rightRelativeAlexanderWhitney_quotient, ← Category.assoc]

/-- The original relative cross and Alexander--Whitney comparisons compose
to the identity up to an actual homotopy on the original relative tensor complex.
Source: Hatcher, Algebraic Topology, §3.2, relative Eilenberg--Zilber. -/
def rightRelativeTensorComparisonHomotopy (X : TopCat.{0}) (P : TopPair.{0}) :
    Homotopy (rightRelativeProductComparison X P ≫ rightRelativeAlexanderWhitney X P)
      (𝟙 (rightRelativeTensorChains X P)) :=
  chainCokernelHomotopy (rightProductTensorInclusion X P)
    (tensorComparisonHomotopy X P.fst) (rightProductTensorInclusion_homotopy_zero X P)
    (rightRelativeProductComparison X P ≫ rightRelativeAlexanderWhitney X P) (𝟙 _)
    (rightRelativeTensorComposite_quotient X P) (by simp)

end HodgeLean.Foundations.Motives
