module

public import HodgeLean.Foundations.Motives.CorrespondenceRelativeCrossHomology

@[expose] public section

/-! # Actual relative cohomology slant against original even cycles
-/
noncomputable section
open CategoryTheory AlgebraicTopology.Singular
open HodgeLean.Foundations.Singular
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The actual relative slant map is dual to the original relative homology
cross product under the original universal-coefficient equivalences.
Source: Hatcher, Algebraic Topology, §§3.1 and 3.2, slant products. -/
def rightRelativeSlantPositive (X : TopCat.{0}) (P : TopPair.{0})
    (d q : ℕ) (hd : Even d) (hpos : 0 < d) (c : (rationalChains X).X d)
    (hc : ((rationalChains X).d d (d - 1)).hom c = 0) :
    RelativeCohomology ℚ (rightProductPair X P) (d + (q + 1)) →ₗ[ℚ]
      RelativeCohomology ℚ P (q + 1) :=
  (relativeCohomologyEquivDualHomology ℚ P (q + 1)).symm.toLinearMap.comp
    ((rightRelativeCrossHomologyPositive X P d q hd hpos c hc).dualMap.comp
      (relativeCohomologyEquivDualHomology ℚ (rightProductPair X P)
        (d + (q + 1))).toLinearMap)

/-- Evaluation of the actual relative slant is the original evaluation on the
actual relative homology cross product.
Source: Hatcher, Algebraic Topology, §§3.1 and 3.2, slant products. -/
theorem rightRelativeSlantPositive_evaluation (X : TopCat.{0}) (P : TopPair.{0})
    (d q : ℕ) (hd : Even d) (hpos : 0 < d) (c : (rationalChains X).X d)
    (hc : ((rationalChains X).d d (d - 1)).hom c = 0)
    (β : RelativeCohomology ℚ (rightProductPair X P) (d + (q + 1)))
    (v : RelativeHomology ℚ P (q + 1)) :
    relativeCohomologyEquivDualHomology ℚ P (q + 1)
        (rightRelativeSlantPositive X P d q hd hpos c hc β) v =
      relativeCohomologyEquivDualHomology ℚ (rightProductPair X P) (d + (q + 1)) β
        (rightRelativeCrossHomologyPositive X P d q hd hpos c hc v) := by
  simp [rightRelativeSlantPositive]

end HodgeLean.Foundations.Motives
