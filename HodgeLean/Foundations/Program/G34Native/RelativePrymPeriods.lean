module

public import HodgeLean.Foundations.Program.G34Native.RelativePrymPeriodsProofs

/-! # Integral periods of a relative saturated image

Implication from an ambient integral comparison conjugating the scaled projector
to the projector of a marked fibre. The comparison restricts to the saturated
integral periods with its ambient inclusion fixed. Filtration, polarization and
pathwise comparisons require further inputs.
-/

@[expose] public section

noncomputable section

namespace HodgeLean.Foundations.Program.G34Native

/-- Restrict an ambient integral marking to the projected periods, retaining its values.
Source: `b65y_saturation_equiv` and `projectorLattice_eq_saturation`;
Birkenhake–Lange, Complex Abelian Varieties, 2nd ed., §§5.3, 12.1. -/
theorem saturatedImageEquivProjectorLattice
    {M : Type*} [AddCommGroup M] {N : Type} [AddCommGroup N] [Module.IsTorsionFree ℤ N]
    (a : Module.End ℤ M) (p : N →+ N) (d : ℕ) (hd : d ≠ 0)
    (hp : ∀ y, p (p y) = d • p y)
    (ambient : M ≃ₗ[ℤ] N) (ha : ∀ x, ambient (a x) = p (ambient x)) :
    ∃ e : b63l_saturation (LinearMap.range a) ≃ₗ[ℤ] projectorLattice p d,
      ∀ x, (e x : N) = ambient (x : M) :=
  saturatedImageEquivProjectorLattice_aux a p d hd hp ambient ha

example
    {M : Type*} [AddCommGroup M] {N : Type} [AddCommGroup N] [Module.IsTorsionFree ℤ N]
    (a : Module.End ℤ M) (p : N →+ N) (d : ℕ) (hd : d ≠ 0)
    (hp : ∀ y, p (p y) = d • p y)
    (ambient : M ≃ₗ[ℤ] N) (ha : ∀ x, ambient (a x) = p (ambient x)) :
    ∃ e : b63l_saturation (LinearMap.range a) ≃ₗ[ℤ] projectorLattice p d,
      ∀ x, (e x : N) = ambient (x : M) :=
  saturatedImageEquivProjectorLattice a p d hd hp ambient ha

end HodgeLean.Foundations.Program.G34Native
