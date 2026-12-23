module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedFullBaseReferenceMonodromyDefs

import all HodgeLean.Foundations.Program.G34Native.MarkedFullBaseReferenceMonodromyExactness
import HodgeLean.Foundations.Library.Hurwitz.SectionQuotient

public section

noncomputable section

open HodgeLean.Foundations.Program
open HodgeLean.Foundations.Program.G34Native.MarkedFullBaseGlobalSheet
open HodgeLean.Foundations.Program.G34Native.MarkedFullBaseDescent (Configuration infinitySection)

namespace HodgeLean.Foundations.Program.G34Native.MarkedFullBaseReferenceMonodromy

section

-- Elaborate both factors in the reference group before searching for multiplication.
local infixl:70 (priority := high) " * " =>
  @Mul.mul (FundamentalGroup Configuration referenceConfiguration) _

theorem referencePoweredLoops_factor_aux
    (g : FundamentalGroup Configuration referenceConfiguration) :
    ∃ a : FundamentalGroup (centreCover referenceParameter).puncturedBase
        (centreInfinity referenceParameter),
      g =
        FundamentalGroup.map (includeCentre referenceParameter)
          (centreInfinity referenceParameter) a *
        FundamentalGroup.map infinitySection referenceParameter
          (FundamentalGroup.map referenceParameterProjection
            referenceConfiguration g) := by
  exact HodgeLean.Foundations.Library.Hurwitz.factor_of_range_eq_ker
    (FundamentalGroup.map (includeCentre referenceParameter) (centreInfinity referenceParameter))
    (FundamentalGroup.map referenceParameterProjection referenceConfiguration)
    (FundamentalGroup.map infinitySection referenceParameter)
    parameterProjection_section referenceFibre_range_eq_ker g

#print axioms referencePoweredLoops_factor_aux

end

end HodgeLean.Foundations.Program.G34Native.MarkedFullBaseReferenceMonodromy
