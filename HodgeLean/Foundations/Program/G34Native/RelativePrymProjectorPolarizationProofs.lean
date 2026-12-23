module

public import HodgeLean.Foundations.Program.G34Native.RelativePrymProjectorMarkDefs
public import HodgeLean.Foundations.Program.G34Native.SaturatedProjectorHodge

import HodgeLean.Foundations.Program.G34Native.RelativePrymProjectorMarkProofs

noncomputable section

namespace HodgeLean.Foundations.Program.G34Native

public theorem saturatedProjectorMarkOfAmbient_intersection_aux
    {M : Type*} [AddCommGroup M] {N : Type} [AddCommGroup N]
    [Module.IsTorsionFree ℤ N]
    (a : Module.End ℤ M) (p : N →+ N) (d : ℕ) (hd : d ≠ 0)
    (hp : ∀ y, p (p y) = d • p y)
    (ambient : M ≃ₗ[ℤ] N) (ha : ∀ x, ambient (a x) = p (ambient x))
    (source : LinearMap.BilinForm ℤ M) (target : LinearMap.BilinForm ℤ N)
    (hintersection : ∀ x y, target (ambient x) (ambient y) = source x y)
    {H : Type*} [AddCommGroup H]
    (sat : H ≃+ b63l_saturation (LinearMap.range a)) :
    let inclusion := (b63l_saturation (LinearMap.range a)).subtype ∘ₗ
      sat.toIntLinearEquiv.toLinearMap
    let mark := sat.trans (saturatedProjectorMarkOfAmbient a p d hd hp ambient ha).toAddEquiv
    source.compl₁₂ inclusion inclusion =
      (projectorQ p d target).compl₁₂
        mark.toIntLinearEquiv.toLinearMap mark.toIntLinearEquiv.toLinearMap := by
  apply LinearMap.ext
  intro x
  apply LinearMap.ext
  intro y
  change source (sat x : M) (sat y : M) =
    target (saturatedProjectorMarkOfAmbient a p d hd hp ambient ha (sat x) : N)
      (saturatedProjectorMarkOfAmbient a p d hd hp ambient ha (sat y) : N)
  rw [saturatedProjectorMarkOfAmbient_apply_coe_aux,
    saturatedProjectorMarkOfAmbient_apply_coe_aux]
  exact (hintersection (sat x : M) (sat y : M)).symm

#print axioms saturatedProjectorMarkOfAmbient_intersection_aux

end HodgeLean.Foundations.Program.G34Native
