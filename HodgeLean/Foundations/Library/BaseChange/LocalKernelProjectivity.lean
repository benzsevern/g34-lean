module

public import HodgeLean.Foundations.Library.BaseChange.GeneralizedInverseBaseChange
public import Mathlib.RingTheory.LocalProperties.Projective
public import Mathlib.RingTheory.Localization.BaseChange
public import Mathlib.RingTheory.Flat.Localization

@[expose] public section

/-! # Projectivity of a kernel from local generalized inverses -/

noncomputable section
open scoped TensorProduct
namespace HodgeLean.Foundations.Library.BaseChange
universe u v
variable {R : Type u} [CommRing R] [IsNoetherianRing R]
  {P Q : Type v} [AddCommGroup P] [Module R P]
  [AddCommGroup Q] [Module R Q]

/-- Local splittings of the original differential imply projectivity of its
original kernel, by the canonical flat tensor comparison and projective descent. -/
theorem finite_projective_kernel_of_local_generalizedInverse
    [Module.Finite R P] [Module.Projective R P]
    (d : P →ₗ[R] Q)
    (h : ∀ (p : Ideal R) [p.IsMaximal],
      ∃ a : (Localization.AtPrime p ⊗[R] Q) →ₗ[Localization.AtPrime p]
        (Localization.AtPrime p ⊗[R] P),
        ((d.baseChange (Localization.AtPrime p)).comp a).comp
          (d.baseChange (Localization.AtPrime p)) = d.baseChange (Localization.AtPrime p)) :
    Module.Finite R (LinearMap.ker d) ∧ Module.Projective R (LinearMap.ker d) := by
  refine ⟨inferInstance, ?_⟩
  letI := Module.finitePresentation_of_finite R (LinearMap.ker d)
  apply Module.projective_of_localization_maximal'
    (Rₚ := fun p _ => Localization.AtPrime p)
    (Mₚ := fun p _ => Localization.AtPrime p ⊗[R] LinearMap.ker d)
    (fun p _ => TensorProduct.mk R (Localization.AtPrime p) (LinearMap.ker d) 1)
  intro p hp
  letI := hp
  obtain ⟨a, ha⟩ := h p
  letI := projective_kernel_of_generalizedInverse (d.baseChange (Localization.AtPrime p)) a ha
  let e := LinearEquiv.ofBijective (TwoChartCech.kerBaseChangeHom d (Localization.AtPrime p))
    (TwoChartCech.kerBaseChangeHom_bijective_of_flat d (Localization.AtPrime p))
  exact Module.Projective.of_equiv e.symm

#print axioms finite_projective_kernel_of_local_generalizedInverse
end HodgeLean.Foundations.Library.BaseChange
