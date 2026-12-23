module

public import HodgeLean.Foundations.Library.BaseChange.AffineOpenTensorEquiv
public import HodgeLean.Foundations.Library.BaseChange.AffineOpenPushout
public import Mathlib.RingTheory.IsTensorProduct

@[expose] public section

/-! # Canonical base change for sections on an affine open -/
noncomputable section
universe u
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped TensorProduct
namespace HodgeLean.Foundations.Library.BaseChange

/-- The original geometric section comparison is bijective on an affine
chart of an arbitrary cartesian base-change square. -/
theorem affine_geometricSectionComparison_bijective
    {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
    {X Y : Scheme.{u}} (f : X ⟶ Spec (.of R)) (g : Y ⟶ Spec (.of A))
    (p : Y ⟶ X)
    (h : IsPullback p g f (Scheme.TwoAffineOpenCover.specMap R A))
    (M : X.Modules) [M.IsQuasicoherent] (U : X.Opens) (hU : IsAffineOpen U) :
    Function.Bijective (Scheme.Modules.geometricSectionComparison f g p h.w M U) := by
  let B := Γ(X, U)
  let C := Γ(Y, p ⁻¹ᵁ U)
  letI : Algebra R B := f.nyllSectionsAlgebra U
  letI : Algebra A C := g.nyllSectionsAlgebra (p ⁻¹ᵁ U)
  letI : Algebra B C := (p.app U).hom.toAlgebra
  letI : Algebra R C := ((algebraMap A C).comp (algebraMap R A)).toAlgebra
  letI : IsScalarTower R A C := IsScalarTower.of_algebraMap_eq' rfl
  haveI : IsScalarTower R B C := IsScalarTower.of_algebraMap_eq' (by
    ext r
    exact (Scheme.Modules.baseChange_coefficient f g p h.w U r).symm)
  haveI : Algebra.IsPushout R A B C :=
    CommRingCat.isPushout_iff_isPushout.mp
      (affineOpen_sectionRing_isPushout f g p h U hU).flip
  let N : Type u := Γ(M, U)
  letI : Module R Γ(M, U) := Module.compHom Γ(M, U)
    (f.constToPresheaf.app (op U)).hom
  letI : IsScalarTower R B N := IsScalarTower.of_compHom R B Γ(M, U)
  have hV : IsAffineOpen (p ⁻¹ᵁ U) := by
    haveI : IsAffineHom p := MorphismProperty.of_isPullback h.flip inferInstance
    exact hU.preimage p
  let P : Type u := Γ((Scheme.Modules.pullback p).obj M, p ⁻¹ᵁ U)
  letI : Module A Γ((Scheme.Modules.pullback p).obj M, p ⁻¹ᵁ U) :=
    Module.compHom Γ((Scheme.Modules.pullback p).obj M, p ⁻¹ᵁ U)
      (g.constToPresheaf.app (op (p ⁻¹ᵁ U))).hom
  letI : IsScalarTower A C P := IsScalarTower.of_compHom A C P
  let e₁ := (Algebra.IsPushout.cancelBaseChange R A B C N).symm
  let e₂ := (affineOpenTensorEquiv p M U hU hV).restrictScalars A
  let e : A ⊗[R] N ≃ₗ[A] P := e₁.trans e₂
  have he : e.toLinearMap = Scheme.Modules.geometricSectionComparison f g p h.w M U := by
    apply LinearMap.ext
    intro x
    induction x using TensorProduct.induction_on with
    | zero => exact (map_zero _).trans (map_zero _).symm
    | add x y hx hy =>
      exact (map_add _ x y).trans ((congrArg₂ (· + ·) hx hy).trans (map_add _ x y).symm)
    | tmul a s =>
      change e₂ (e₁ (a ⊗ₜ[R] s)) = _
      rw [Algebra.IsPushout.cancelBaseChange_symm_tmul]
      change affineOpenTensorEquiv p M U hU hV ((algebraMap A C a) ⊗ₜ[B] s) = _
      have ht : (algebraMap A C a) ⊗ₜ[B] s =
          (algebraMap A C a) • (1 ⊗ₜ[B] s) := by
        simp only [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [ht, map_smul, affineOpenTensorEquiv_one_tmul]
      rfl
  rw [← he]
  exact e.bijective

#print axioms affine_geometricSectionComparison_bijective
end HodgeLean.Foundations.Library.BaseChange
