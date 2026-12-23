module

public import HodgeLean.Foundations.Motives.CorrespondencePrincipalFamilies
public import HodgeLean.Foundations.SegreProjectiveDefs

@[expose] public section

/-! # The complex parameter of an integral projective-line family
-/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open HodgeLean.Foundations
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000

/-- A map to the integral projective line together with the complex structure
map gives the actual parameter map to the complex projective line. -/
def complexProjectiveLineParameter
    (X : Over (Spec ↧ℂ)) (f : X.left ⟶ g3c_P 1) :
    X.left ⟶ ProjectiveSpace (Fin 2) (Spec ↧ℂ) :=
  pullback.lift X.hom f (Subsingleton.elim _ _)

/-- The complex parameter has the original complex structure morphism. -/
theorem complexProjectiveLineParameter_toBase
    (X : Over (Spec ↧ℂ)) (f : X.left ⟶ g3c_P 1) :
    complexProjectiveLineParameter X f ≫ ProjectiveSpace.toBase (Fin 2) (Spec ↧ℂ) = X.hom := by
  exact pullback.lift_fst X.hom f (Subsingleton.elim _ _)

/-- The complex parameter projects back to the original integral-line map. -/
theorem complexProjectiveLineParameter_toIntegral
    (X : Over (Spec ↧ℂ)) (f : X.left ⟶ g3c_P 1) :
    complexProjectiveLineParameter X f ≫
      pullback.snd (terminal.from (Spec ↧ℂ)) (terminal.from (g3c_P 1)) = f := by
  exact pullback.lift_snd X.hom f (Subsingleton.elim _ _)

end HodgeLean.Foundations.Motives
