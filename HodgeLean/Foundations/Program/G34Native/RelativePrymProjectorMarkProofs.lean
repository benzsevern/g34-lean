module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.RelativePrymProjectorMarkDefs

/-! Uniqueness and ambient values of the restricted integral marking. -/

namespace HodgeLean.Foundations.Program.G34Native

public theorem saturatedProjectorMarkOfAmbient_eq_aux
    {M : Type*} [AddCommGroup M] {N : Type} [AddCommGroup N] [Module.IsTorsionFree ℤ N]
    (a : Module.End ℤ M) (p : N →+ N) (d : ℕ) (hd : d ≠ 0)
    (hp : ∀ y, p (p y) = d • p y)
    (ambient : M ≃ₗ[ℤ] N) (ha : ∀ x, ambient (a x) = p (ambient x))
    (e : b63l_saturation (LinearMap.range a) ≃ₗ[ℤ] projectorLattice p d)
    (he : ∀ x, (e x : N) = ambient (x : M)) :
    saturatedProjectorMarkOfAmbient a p d hd hp ambient ha = e := by
  apply LinearEquiv.ext
  intro x
  apply Subtype.ext
  calc
    (saturatedProjectorMarkOfAmbient a p d hd hp ambient ha x : N) =
        ambient (x : M) := rfl
    _ = (e x : N) := (he x).symm

public theorem saturatedProjectorMarkOfAmbient_apply_coe_aux
    {M : Type*} [AddCommGroup M] {N : Type} [AddCommGroup N]
    [Module.IsTorsionFree ℤ N]
    (a : Module.End ℤ M) (p : N →+ N) (d : ℕ) (hd : d ≠ 0)
    (hp : ∀ y, p (p y) = d • p y)
    (ambient : M ≃ₗ[ℤ] N) (ha : ∀ x, ambient (a x) = p (ambient x))
    (x : b63l_saturation (LinearMap.range a)) :
    (saturatedProjectorMarkOfAmbient a p d hd hp ambient ha x : N) =
      ambient (x : M) := by
  rfl

#print axioms saturatedProjectorMarkOfAmbient_eq_aux
#print axioms saturatedProjectorMarkOfAmbient_apply_coe_aux

end HodgeLean.Foundations.Program.G34Native
