module

public import HodgeLean.Foundations.Library.Families.WeilAnalyticGeneratorDefs
import HodgeLean.Foundations.Library.Families.WeilOrderInstallation
import HodgeLean.Foundations.Library.Analytic.GAGALineCompletionSteps

/-! # Algebraization of the retained quadratic order -/

public section

namespace HodgeLean.Foundations.Library.Families.WeilOrderInstallationAssembly

open WeilAnalyticGenerator

/-- Extend the algebraic generator to the retained quadratic order using the analytic
generator data and the signed Mumford-line comparison.
Source: G34 v1.5, Definition 2.1 (def:weiltype, checked against source);
`WeilOrderInstallation.exists_weilStructure_of_generatorRosati`. -/
theorem orderInstallation : OrderInstallation := by
  constructor
  intro g d n sig X j h a ha hR
  refine WeilOrderInstallation.exists_weilStructure_of_generatorRosati X a ?_ ?_
    h.lieAction ?_ h.trace_zero h.dim_eq h.symmetric hR
  · rw [ha]
    exact h.map_mul
  · rw [ha]
    exact h.square
  · rw [ha]
    exact h.exponential

/-- Realize the retained analytic generator by an algebraic Weil structure using line GAGA.
Source: `Algebraization.of_orderInstallation` and
`GAGALineCompletion.gagaLineGlobalSectionSurjectivity`. -/
theorem algebraization : Algebraization :=
  Algebraization.of_orderInstallation
    Analytic.GAGALineCompletion.gagaLineGlobalSectionSurjectivity orderInstallation

end HodgeLean.Foundations.Library.Families.WeilOrderInstallationAssembly

#print axioms HodgeLean.Foundations.Library.Families.WeilOrderInstallationAssembly.orderInstallation
#print axioms HodgeLean.Foundations.Library.Families.WeilOrderInstallationAssembly.algebraization
