module

public import HodgeLean.Foundations.Library.BaseChange.NativeTwoAffine
public import HodgeLean.Foundations.Library.Curves.Picard.LineBundles.SheafFrames
public import Mathlib.AlgebraicGeometry.Morphisms.Flat

@[expose] public section

/-! # Flat sections on actual affine charts with geometric frames -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Modules

universe u
variable {R : Type u} [CommRing R] {X : Scheme.{u}}
  (f : X ⟶ Spec (.of R)) [Flat f]

/-- An affine chart of a flat family has flat section ring for the original
base action induced by the structural morphism. -/
theorem flat_chartRing (U : X.Opens) (hU : IsAffineOpen U) :
    letI := Scheme.TwoAffineOpenCover.algebraOfHom f U
    Module.Flat R Γ(X, U) := by
  letI := Scheme.TwoAffineOpenCover.algebraOfHom f U
  apply RingHom.flat_algebraMap_iff.mp
  change (((Scheme.ΓSpecIso (.of R)).inv ≫ f.appLE ⊤ U le_top).hom).Flat
  exact RingHom.Flat.comp
    (RingHom.Flat.of_bijective
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of R)).inv))
    (f.flat_appLE (isAffineOpen_top _) hU le_top)

/-- A section-coordinate frame on an affine chart transfers this actual
base flatness to the original module-sheaf sections. -/
theorem flat_framed_chartSections (M : X.Modules) (U : X.Opens) (hU : IsAffineOpen U)
    (e : Γ(M, U) ≃ₗ[Γ(X, U)] Γ(X, U)) :
    Module.Flat R (sectionModuleOverBase f M U) := by
  letI := Scheme.TwoAffineOpenCover.algebraOfHom f U
  letI : Module R Γ(M, U) := (toOModulePresheaf f M).module U
  letI : IsScalarTower R Γ(X, U) Γ(M, U) := (toOModulePresheaf f M).isScalarTower U
  letI := flat_chartRing f U hU
  exact Module.Flat.of_linearEquiv (e.restrictScalars R)

end AlgebraicGeometry.Scheme.Modules

namespace HodgeLean.Foundations.Curves.Picard.LineBundles

variable {R : Type} [CommRing R] {X : Scheme}
  (f : X ⟶ Spec (.of R)) [Flat f]

/-- A geometric trivialization makes the original sections on every
subordinate affine chart flat over the base. -/
theorem flat_sections_of_geometric_frame {M : X.Modules} {U : X.Opens}
    (e : M.restrict U.ι ≅ unit U.toScheme) (V : X.Opens)
    (hV : IsAffineOpen V) (hVU : V ≤ U) :
    Module.Flat R (Scheme.Modules.sectionModuleOverBase f M V) :=
  Scheme.Modules.flat_framed_chartSections f M V hV (frameCoordinate e V hVU)

end HodgeLean.Foundations.Curves.Picard.LineBundles
