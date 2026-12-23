module

public import HodgeLean.Foundations.Program.G34Native.SaturatedProjector
public import HodgeLean.Foundations.Program.ComponentTransportGeometry

@[expose] public section

noncomputable section

namespace HodgeLean.Foundations.Program.G34Native

theorem saturatedImageEquivProjectorLattice_aux
    {M : Type*} [AddCommGroup M] {N : Type} [AddCommGroup N] [Module.IsTorsionFree ℤ N]
    (a : Module.End ℤ M) (p : N →+ N) (d : ℕ) (hd : d ≠ 0)
    (hp : ∀ y, p (p y) = d • p y)
    (ambient : M ≃ₗ[ℤ] N) (ha : ∀ x, ambient (a x) = p (ambient x)) :
    ∃ e : b63l_saturation (LinearMap.range a) ≃ₗ[ℤ] projectorLattice p d,
      ∀ x, (e x : N) = ambient (x : M) := by
  let restricted := b65y_saturation_equiv a p.toIntLinearMap ambient ha
  let identify := LinearEquiv.ofEq _ _ (projectorLattice_eq_saturation p d hd hp).symm
  exact ⟨restricted.trans identify, fun _ ↦ rfl⟩

end HodgeLean.Foundations.Program.G34Native
