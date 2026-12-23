module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedFullBaseReferenceMonodromyProofs

/-! Implication from reference-fibre generation and preservation of its marked monodromy
to the two descent equations on the global complement. -/

public section

namespace HodgeLean.Foundations.Program.G34Native.MarkedFullBaseReferenceMonodromy

/-- Modulo the infinity section, the reference fibre represents every loop class.
Source: `referencePoweredLoops_factor` and Mathlib `QuotientGroup.eq_one_iff`. -/
theorem referenceSectionQuotientMap_surjective :
    Function.Surjective referenceSectionQuotientMap :=
  referenceSectionQuotientMap_surjective_aux

example (b) : ∃ a, referenceSectionQuotientMap a = b :=
  referenceSectionQuotientMap_surjective b

end HodgeLean.Foundations.Program.G34Native.MarkedFullBaseReferenceMonodromy
