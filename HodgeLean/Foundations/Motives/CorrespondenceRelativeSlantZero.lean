module

public import HodgeLean.Foundations.Motives.CorrespondenceRelativeCrossHomologyZero

@[expose] public section

/-! # Actual relative slant with zero-dimensional output
-/
noncomputable section
open CategoryTheory AlgebraicTopology.Singular
open HodgeLean.Foundations.Singular
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Actual relative slant in output degree zero is dual to the original
zero-dimensional relative homology cross map. -/
def rightRelativeSlantZero (X : TopCat.{0}) (P : TopPair.{0})
    (p : ℕ) (hd : Even (p + 1)) (c : (rationalChains X).X (p + 1))
    (hc : ((rationalChains X).d (p + 1) p).hom c = 0) :
    RelativeCohomology ℚ (rightProductPair X P) ((p + 1) + 0) →ₗ[ℚ]
      RelativeCohomology ℚ P 0 :=
  (relativeCohomologyEquivDualHomology ℚ P 0).symm.toLinearMap.comp
    ((rightRelativeCrossHomologyZero X P p hd c hc).dualMap.comp
      (relativeCohomologyEquivDualHomology ℚ (rightProductPair X P)
        ((p + 1) + 0)).toLinearMap)

/-- Evaluating actual degree-zero relative slant is evaluation of the original
product class on the original relative zero-dimensional cross class. -/
theorem rightRelativeSlantZero_evaluation (X : TopCat.{0}) (P : TopPair.{0})
    (p : ℕ) (hd : Even (p + 1)) (c : (rationalChains X).X (p + 1))
    (hc : ((rationalChains X).d (p + 1) p).hom c = 0)
    (β : RelativeCohomology ℚ (rightProductPair X P) ((p + 1) + 0))
    (v : RelativeHomology ℚ P 0) :
    relativeCohomologyEquivDualHomology ℚ P 0
        (rightRelativeSlantZero X P p hd c hc β) v =
      relativeCohomologyEquivDualHomology ℚ (rightProductPair X P) ((p + 1) + 0) β
        (rightRelativeCrossHomologyZero X P p hd c hc v) := by
  simp [rightRelativeSlantZero]

end HodgeLean.Foundations.Motives
