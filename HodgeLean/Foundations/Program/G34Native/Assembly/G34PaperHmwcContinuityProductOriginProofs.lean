module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperHmwcContinuityProduct

/-! # The A3 normalized product from the origin comparison

The A3 caller's pointwise multiplication hypothesis supplies the origin instance of
`exists_normalizedMarkedProduct_of_originMonHom`. The declaration keeps its name in the
`ProductOpenChecks` namespace, so its users there are unchanged.
-/

public section

open AlgebraicGeometry CategoryTheory
open HodgeLean.Papers (wtr_Domain wtr_zero_mem)
open scoped CategoryTheory.MonObj

namespace HodgeLean.Foundations.Program.G34Native.G34PaperHmwcContinuity.ProductOpenChecks

local notation "origin" => (Subtype.mk 0 (wtr_zero_mem 4) : wtr_Domain 4)

/-- The A3 caller's pointwise multiplication hypothesis supplies the origin instance.
Source: `NormalizedMarkedProducts` and `exists_normalizedMarkedProduct_of_originMonHom`. -/
theorem normalizedMarkedProducts_of_originMonHom : NormalizedMarkedProducts := by
  intro n hn C hsmooth hq hp
  let _ : IsMonHom (C.fibreIso origin).hom := hp origin
  exact exists_normalizedMarkedProduct_of_originMonHom C hq

#print axioms normalizedMarkedProducts_of_originMonHom

end HodgeLean.Foundations.Program.G34Native.G34PaperHmwcContinuity.ProductOpenChecks
