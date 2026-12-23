module

public import HodgeLean.Foundations.Library.Curves.Picard.LineBundles.Transport
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.FieldTheory.IsAlgClosed.Basic

@[expose] public section

/-! # Actual global functions over an algebraically closed field

Universal closedness makes the coefficient map integral and integrality makes it bijective.
-/

set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry
namespace HodgeLean.Foundations.Curves.Picard.LineBundles
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000

/-- Actual global functions on an integral universally closed scheme are constant over an algebraically closed field. -/
theorem universallyClosed_global_coefficients_bijective {K : Type*} [Field K] [IsAlgClosed K]
    {X : Scheme} (p : X ⟶ Spec ↧K) [IsIntegral X] [UniversallyClosed p] :
    Function.Bijective (((Scheme.ΓSpecIso ↧K).inv ≫ p.appTop).hom) := by
  let F := (Scheme.ΓSpecIso ↧K).inv ≫ p.appTop
  have hF : F.hom.IsIntegral := by
    apply RingHom.isIntegral_respectsIso.2
      (e := (Scheme.ΓSpecIso ↧K).symm.commRingCatIsoToRingEquiv)
    exact isIntegral_appTop_of_universallyClosed p
  exact IsAlgClosed.ringHom_bijective_of_isIntegral F.hom hF

end HodgeLean.Foundations.Curves.Picard.LineBundles
