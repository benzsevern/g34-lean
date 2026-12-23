module

public import HodgeLean.Foundations.Library.BaseChange.GeometricCochainComparison

@[expose] public section

/-! # The original scalar cochain comparison commutes with differentials -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
open CategoryTheory
open scoped TensorProduct
namespace AlgebraicGeometry.Scheme.Modules
variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
  {X Y : Scheme.{u}} (f : X ⟶ Spec (.of R)) (g : Y ⟶ Spec (.of A))
  (p : Y ⟶ X) (h : p ≫ f = g ≫ Scheme.TwoAffineOpenCover.specMap R A)
  (M : X.Modules) (K : X.OrderedAffineCover)

/-- The literal alternating restriction differential on inverse-image
intersections, with the original finite cover indices. -/
def inverseImageCechDifferential (q : ℕ) :
    (∀ s : K.Idx q, sectionModuleOverBase g ((pullback p).obj M) (p ⁻¹ᵁ K.inter s)) →ₗ[A]
      ∀ s : K.Idx (q + 1),
        sectionModuleOverBase g ((pullback p).obj M) (p ⁻¹ᵁ K.inter s) :=
  LinearMap.pi fun s => ∑ j : Fin (q + 2), ((-1 : ℤ) ^ (j : ℕ)) •
    ((sectionRestrictionOverBase g ((pullback p).obj M)
      (p.preimage_mono (K.inter_le_inter_face s j))).comp (LinearMap.proj (K.face s j)))

/-- The canonical chartwise scalar comparison is a chain map; this uses
naturality of the original adjunction unit, without a flatness hypothesis.
Source: Hartshorne, Algebraic Geometry, III.12.1, the base-changed Čech complex. -/
theorem geometricCochainComparison_d (q : ℕ) :
    (inverseImageCechDifferential g p M K q).comp
      (geometricCochainComparison f g p h M K q) =
    (geometricCochainComparison f g p h M K (q + 1)).comp
      (((toOModulePresheaf f M).d K q).baseChange A) := by
  letI : Module R (∀ s : K.Idx (q + 1),
      sectionModuleOverBase g ((pullback p).obj M) (p ⁻¹ᵁ K.inter s)) :=
    Module.compHom _ (algebraMap R A)
  letI : IsScalarTower R A (∀ s : K.Idx (q + 1),
      sectionModuleOverBase g ((pullback p).obj M) (p ⁻¹ᵁ K.inter s)) :=
    IsScalarTower.of_compHom R A _
  apply TensorProduct.AlgebraTensorModule.ext
  intro a z
  funext s
  simp only [LinearMap.comp_apply, LinearMap.baseChange_tmul,
    inverseImageCechDifferential, LinearMap.pi_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, LinearMap.proj_apply, geometricCochainComparison_tmul,
    OModulePresheaf.d_apply, TensorProduct.tmul_sum, TensorProduct.tmul_smul,
    map_sum, map_zsmul]
  apply Finset.sum_congr rfl
  intro j _
  apply congrArg (fun x => ((-1 : ℤ) ^ (j : ℕ)) • x)
  exact LinearMap.congr_fun
    (geometricSectionComparison_restrict f g p h M (K.inter_le_inter_face s j))
    (a ⊗ₜ[R] z (K.face s j))

#print axioms inverseImageCechDifferential
#print axioms geometricCochainComparison_d
end AlgebraicGeometry.Scheme.Modules
