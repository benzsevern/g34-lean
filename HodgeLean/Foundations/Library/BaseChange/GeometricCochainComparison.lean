module

public import HodgeLean.Foundations.Library.BaseChange.AffineGeometricSections
public import HodgeLean.Foundations.Library.BaseChange.GeometricNaturality
public import HodgeLean.Foundations.Library.BaseChange.BoundedFlatCech
public import Mathlib.LinearAlgebra.TensorProduct.Pi

@[expose] public section

/-! # Canonical scalar extension of original ordered Čech cochains

The target uses actual inverse-image intersections and the original adjunction
unit. It is indexed by the original cover, before transport to an inverse-image
cover or a different affine cover.
-/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct
namespace AlgebraicGeometry.Scheme.Modules
variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
  {X Y : Scheme.{u}} (f : X ⟶ Spec (.of R)) (g : Y ⟶ Spec (.of A))
  (p : Y ⟶ X) (h : p ≫ f = g ≫ Scheme.TwoAffineOpenCover.specMap R A)
  (M : X.Modules) (K : X.OrderedAffineCover)

/-- Scalar extension followed by the original adjunction unit on every
intersection; no comparison equivalence is chosen in this definition. -/
def geometricCochainComparison (q : ℕ) :
    A ⊗[R] (toOModulePresheaf f M).cochain K q →ₗ[A]
      ∀ s : K.Idx q, sectionModuleOverBase g ((pullback p).obj M) (p ⁻¹ᵁ K.inter s) :=
  LinearMap.pi fun s => (geometricSectionComparison f g p h M (K.inter s)).comp
    ((LinearMap.proj s).baseChange A)

/-- On pure tensors the map is exactly the original chartwise comparison. -/
theorem geometricCochainComparison_tmul (q : ℕ) (a : A)
    (z : (toOModulePresheaf f M).cochain K q) (s : K.Idx q) :
    geometricCochainComparison f g p h M K q (a ⊗ₜ[R] z) s =
      geometricSectionComparison f g p h M (K.inter s) (a ⊗ₜ[R] z s) := rfl

/-- Canonical scalar extension is bijective in every Čech degree for an
actual cartesian square, without flatness of the coefficient algebra.
Source: Hartshorne, Algebraic Geometry, III.12.1; affine tensor comparison II.5.2. -/
theorem geometricCochainComparison_bijective [IsSeparated f] [M.IsQuasicoherent]
    (hp : IsPullback p g f (Scheme.TwoAffineOpenCover.specMap R A)) (q : ℕ) :
    Function.Bijective (geometricCochainComparison f g p h M K q) := by
  classical
  letI : Module R (∀ s : K.Idx q,
      sectionModuleOverBase g ((pullback p).obj M) (p ⁻¹ᵁ K.inter s)) :=
    Module.compHom _ (algebraMap R A)
  letI : IsScalarTower R A (∀ s : K.Idx q,
      sectionModuleOverBase g ((pullback p).obj M) (p ⁻¹ᵁ K.inter s)) :=
    IsScalarTower.of_compHom R A _
  let e := TensorProduct.piRight R A A
    (fun s : K.Idx q => sectionModuleOverBase f M (K.inter s))
  let c := fun s : K.Idx q => geometricSectionComparison f g p h M (K.inter s)
  have hc (s : K.Idx q) : Function.Bijective (c s) :=
    HodgeLean.Foundations.Library.BaseChange.affine_geometricSectionComparison_bijective
      f g p hp M (K.inter s) (K.affineInter f s).property
  let E := LinearEquiv.piCongrRight (fun s => LinearEquiv.ofBijective (c s) (hc s))
  have he : geometricCochainComparison f g p h M K q = E.toLinearMap.comp e.toLinearMap := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro a z
    rfl
  rw [he]
  exact E.bijective.comp e.bijective

#print axioms geometricCochainComparison
#print axioms geometricCochainComparison_tmul
#print axioms geometricCochainComparison_bijective
end AlgebraicGeometry.Scheme.Modules
