module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedFullBaseLoopFactorization

import all HodgeLean.Foundations.Program.G34Native.MarkedFullBaseReferenceMonodromyDefs

public section

noncomputable section

open HodgeLean.Foundations.Program
open HodgeLean.Foundations.Program.G34Native.MarkedFullBaseGlobalSheet
open HodgeLean.Foundations.Program.G34Native.MarkedFullBaseDescent (Configuration infinitySection)

namespace HodgeLean.Foundations.Program.G34Native.MarkedFullBaseReferenceMonodromy

theorem referenceSectionQuotientMap_surjective_aux :
    Function.Surjective referenceSectionQuotientMap := by
  let sectionMap : FundamentalGroup (boundary_punctured 17) referenceParameter →*
      FundamentalGroup Configuration referenceConfiguration :=
    FundamentalGroup.map infinitySection referenceParameter
  let centreMap : FundamentalGroup (centreCover referenceParameter).puncturedBase
      (centreInfinity referenceParameter) →*
        FundamentalGroup Configuration referenceConfiguration :=
    FundamentalGroup.map (includeCentre referenceParameter) (centreInfinity referenceParameter)
  let N := Subgroup.normalClosure (sectionMap.range : Set
    (FundamentalGroup Configuration referenceConfiguration))
  let q := QuotientGroup.mk' N
  intro b
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N b
  obtain ⟨a, ha⟩ := referencePoweredLoops_factor g
  have hq : q (sectionMap (FundamentalGroup.map referenceParameterProjection
      referenceConfiguration g)) = 1 :=
    (QuotientGroup.eq_one_iff _).2 (Subgroup.subset_normalClosure ⟨_, rfl⟩)
  refine ⟨a, ?_⟩
  delta referenceSectionQuotientMap
  change q (centreMap a) = q g
  have hf : g = centreMap a * sectionMap
      (FundamentalGroup.map referenceParameterProjection referenceConfiguration g) := ha
  rw [hf, map_mul, hq, mul_one]

end HodgeLean.Foundations.Program.G34Native.MarkedFullBaseReferenceMonodromy
