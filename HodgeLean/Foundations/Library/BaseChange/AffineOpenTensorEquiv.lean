module

public import HodgeLean.Foundations.Library.BaseChange.AffineOpenTensor

@[expose] public section

/-! # Tensor coordinates for actual quasicoherent sections on affine opens -/
noncomputable section
universe u
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory AlgebraicGeometry Opposite TensorProduct
open scoped TensorProduct
namespace HodgeLean.Foundations.Library.BaseChange

/-- Pullback to an affine spectrum chart retains quasicoherence. -/
theorem affineChartPullback_quasicoherent {X : Scheme.{u}} (M : X.Modules)
    [M.IsQuasicoherent] (U : X.Opens) (hU : IsAffineOpen U) :
    ((Scheme.Modules.pullback hU.fromSpec).obj M).IsQuasicoherent := by
  change (SheafOfModules.isQuasicoherent (Spec Γ(X, U)).ringCatSheaf) _
  exact (SheafOfModules.isQuasicoherent (Spec Γ(X, U)).ringCatSheaf).prop_of_iso
    ((Scheme.Modules.restrictFunctorIsoPullback hU.fromSpec).app M) inferInstance

/-- The original unit gives linear coordinates on an affine chart. -/
def affineChartSectionsEquiv {X : Scheme.{u}} (M : X.Modules)
    (U : X.Opens) (hU : IsAffineOpen U) :
    Γ(M, U) ≃ₗ[Γ(X, U)]
      (moduleSpecΓFunctor (R := Γ(X, U))).obj
        ((Scheme.Modules.pullback hU.fromSpec).obj M) :=
  LinearEquiv.ofBijective (affineChartSections M U hU)
    (affineChartSections_bijective M U hU)

/-- Tensor coordinates for the actual pulled-back module, using the original
spectrum-chart maps and the existing affine tensor-pullback comparison. -/
def affineOpenTensorEquiv {X Y : Scheme.{u}} (p : Y ⟶ X)
    (M : X.Modules) [M.IsQuasicoherent] (U : X.Opens) (hU : IsAffineOpen U)
    (hV : IsAffineOpen (p ⁻¹ᵁ U)) :
    letI : Algebra Γ(X, U) Γ(Y, p ⁻¹ᵁ U) := (p.app U).hom.toAlgebra
    Γ(Y, p ⁻¹ᵁ U) ⊗[Γ(X, U)] Γ(M, U) ≃ₗ[Γ(Y, p ⁻¹ᵁ U)]
      Γ((Scheme.Modules.pullback p).obj M, p ⁻¹ᵁ U) := by
  letI : Algebra Γ(X, U) Γ(Y, p ⁻¹ᵁ U) := (p.app U).hom.toAlgebra
  letI := affineChartPullback_quasicoherent M U hU
  let eB := affineChartSectionsEquiv M U hU
  let eV := affineChartSectionsEquiv ((Scheme.Modules.pullback p).obj M) (p ⁻¹ᵁ U) hV
  let eC := ((moduleSpecΓFunctor (R := Γ(Y, p ⁻¹ᵁ U))).mapIso
    (affineChartPullbackIso p M U hU hV)).toLinearEquiv
  exact (AlgebraTensorModule.congr (LinearEquiv.refl _ _) eB).trans
    ((affineModuleTensorEquiv Γ(X, U) Γ(Y, p ⁻¹ᵁ U) (p.app U)
      ((Scheme.Modules.pullback hU.fromSpec).obj M)).symm.trans
        (eC.symm.trans eV.symm))

/-- The tensor coordinate comparison sends one tensor a section to its
original pullback-unit section. -/
theorem affineOpenTensorEquiv_one_tmul {X Y : Scheme.{u}} (p : Y ⟶ X)
    (M : X.Modules) [M.IsQuasicoherent] (U : X.Opens) (hU : IsAffineOpen U)
    (hV : IsAffineOpen (p ⁻¹ᵁ U)) (s : Γ(M, U)) :
    letI : Algebra Γ(X, U) Γ(Y, p ⁻¹ᵁ U) := (p.app U).hom.toAlgebra
    affineOpenTensorEquiv p M U hU hV (1 ⊗ₜ[Γ(X, U)] s) =
      ((Scheme.Modules.pullbackPushforwardAdjunction p).unit.app M).app U s := by
  letI : Algebra Γ(X, U) Γ(Y, p ⁻¹ᵁ U) := (p.app U).hom.toAlgebra
  letI := affineChartPullback_quasicoherent M U hU
  let eB := affineChartSectionsEquiv M U hU
  let eV := affineChartSectionsEquiv ((Scheme.Modules.pullback p).obj M) (p ⁻¹ᵁ U) hV
  let eC := ((moduleSpecΓFunctor (R := Γ(Y, p ⁻¹ᵁ U))).mapIso
    (affineChartPullbackIso p M U hU hV)).toLinearEquiv
  let eT := affineModuleTensorEquiv Γ(X, U) Γ(Y, p ⁻¹ᵁ U) (p.app U)
    ((Scheme.Modules.pullback hU.fromSpec).obj M)
  change eV.symm (eC.symm (eT.symm
    ((AlgebraTensorModule.congr (LinearEquiv.refl _ _) eB)
      (1 ⊗ₜ[Γ(X, U)] s)))) = _
  apply eV.symm_apply_eq.mpr
  apply eC.symm_apply_eq.mpr
  rw [AlgebraTensorModule.congr_tmul]
  change (affineModuleTensorEquiv Γ(X, U) Γ(Y, p ⁻¹ᵁ U) (p.app U)
      ((Scheme.Modules.pullback hU.fromSpec).obj M)).symm
        (1 ⊗ₜ[Γ(X, U)] eB s) = _
  apply (affineModuleTensorEquiv Γ(X, U) Γ(Y, p ⁻¹ᵁ U) (p.app U)
    ((Scheme.Modules.pullback hU.fromSpec).obj M)).injective
  rw [LinearEquiv.apply_symm_apply]
  have hu := affineChartPullbackIso_unit p M U hU hV s
  change eC (eV
    (((Scheme.Modules.pullbackPushforwardAdjunction p).unit.app M).app U s)) = _ at hu
  rw [hu]
  exact (affineModuleTensorEquiv_unit Γ(X, U) Γ(Y, p ⁻¹ᵁ U) (p.app U)
    ((Scheme.Modules.pullback hU.fromSpec).obj M) (eB s)).symm

#print axioms affineOpenTensorEquiv
#print axioms affineOpenTensorEquiv_one_tmul
end HodgeLean.Foundations.Library.BaseChange
