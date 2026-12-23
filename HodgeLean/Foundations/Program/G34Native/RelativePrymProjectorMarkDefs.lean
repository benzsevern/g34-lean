module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.RelativePrymPeriods

/-! The integral marking of the saturated projector factor. -/

@[expose] public section

noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- Restrict the ambient marking to the saturated image and identify the target submodule.
Source: `b65y_saturation_equiv` and `projectorLattice_eq_saturation`. -/
def saturatedProjectorMarkOfAmbient
    {M : Type*} [AddCommGroup M] {N : Type} [AddCommGroup N] [Module.IsTorsionFree ℤ N]
    (a : Module.End ℤ M) (p : N →+ N) (d : ℕ) (hd : d ≠ 0)
    (hp : ∀ y, p (p y) = d • p y)
    (ambient : M ≃ₗ[ℤ] N) (ha : ∀ x, ambient (a x) = p (ambient x)) : b63l_saturation (LinearMap.range a) ≃ₗ[ℤ] projectorLattice p d :=
  (b65y_saturation_equiv a p.toIntLinearMap ambient ha).trans
    (LinearEquiv.ofEq _ _ (projectorLattice_eq_saturation p d hd hp).symm)

example
    {M : Type*} [AddCommGroup M] {N : Type} [AddCommGroup N] [Module.IsTorsionFree ℤ N]
    (a : Module.End ℤ M) (p : N →+ N) (d : ℕ) (hd : d ≠ 0)
    (hp : ∀ y, p (p y) = d • p y)
    (ambient : M ≃ₗ[ℤ] N) (ha : ∀ x, ambient (a x) = p (ambient x)) :
    b63l_saturation (LinearMap.range a) ≃ₗ[ℤ] projectorLattice p d :=
  saturatedProjectorMarkOfAmbient a p d hd hp ambient ha

end HodgeLean.Foundations.Program.G34Native
