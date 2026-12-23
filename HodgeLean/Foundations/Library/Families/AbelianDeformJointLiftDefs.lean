module

public import HodgeLean.Foundations.Library.Families.AbelianDeformMorphismDefs
public import HodgeLean.Foundations.Library.Families.AbelianDeformRosatiDefs
public import HodgeLean.Foundations.Library.Families.PolarisedAbelianSchemeOfGrpObjDefs
public import Mathlib.LinearAlgebra.ExteriorPower.WedgePairing

/-! The wedge correction for matching twists on a marked abelian deformation. -/

@[expose] public section

noncomputable section

open scoped TensorProduct

namespace HodgeLean.Foundations.Library.Families.AbelianDeformJointLift

/-- The signed change term of Unit 6 in the closed-fibre coordinates. On
`(w ⊗ v) ⊗ t` it is the wedge of `w` with `κ v`, tensored with `t`.
Source: G34 v1.5 §2.1 (moduli setting, checked against source). -/
def wedgeTwist {k W V I : Type*} [Field k] [AddCommGroup W] [Module k W]
    [AddCommGroup V] [Module k V] [AddCommGroup I] [Module k I]
    (κ : V →ₗ[k] W) : ((W ⊗[k] V) ⊗[k] I) →ₗ[k] (⋀[k]^2 W) ⊗[k] I :=
  let ofDegreeOne := (exteriorPower.oneEquiv k W).symm.toLinearMap
  let wedge := (exteriorPower.wedge k W 1 1).compl₂ (ofDegreeOne.comp κ)
  TensorProduct.map (TensorProduct.lift (wedge.comp ofDegreeOne)) LinearMap.id

#print axioms wedgeTwist

end HodgeLean.Foundations.Library.Families.AbelianDeformJointLift
