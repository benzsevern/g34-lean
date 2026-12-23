module

public import HodgeLean.Foundations.Library.BaseChange.ChartKernel
public import Mathlib.Algebra.Module.Projective
public import Mathlib.RingTheory.Noetherian.Basic

@[expose] public section

/-! # Kernels of maps with a generalized inverse

Checked: a generalized inverse supplies an explicit retraction onto the
original kernel. This applies to the first differential of a longer complex
without identifying its first cohomology with a cokernel.
-/

noncomputable section
open scoped TensorProduct

namespace HodgeLean.Foundations.Library.BaseChange

universe u v w
variable {R : Type u} [CommRing R]
  {P Q : Type v} [AddCommGroup P] [Module R P]
  [AddCommGroup Q] [Module R Q]

/-- The original kernel projection associated to a generalized inverse. -/
def generalizedInverseKernelRetraction (d : P →ₗ[R] Q) (a : Q →ₗ[R] P)
    (ha : (d.comp a).comp d = d) : P →ₗ[R] LinearMap.ker d :=
  (LinearMap.id - a.comp d).codRestrict _ fun x => by
    change d (x - a (d x)) = 0
    rw [map_sub]
    exact sub_eq_zero.mpr (congrArg (fun f : P →ₗ[R] Q => f x) ha).symm

/-- The projection fixes the original kernel pointwise. -/
theorem generalizedInverseKernelRetraction_subtype
    (d : P →ₗ[R] Q) (a : Q →ₗ[R] P) (ha : (d.comp a).comp d = d) :
    (generalizedInverseKernelRetraction d a ha).comp (LinearMap.ker d).subtype =
      LinearMap.id := by
  ext x
  change (x : P) - a (d x) = x
  rw [x.property, map_zero, sub_zero]

/-- A generalized inverse makes the original kernel projective. -/
theorem projective_kernel_of_generalizedInverse [Module.Projective R P]
    (d : P →ₗ[R] Q) (a : Q →ₗ[R] P) (ha : (d.comp a).comp d = d) :
    Module.Projective R (LinearMap.ker d) :=
  Module.Projective.of_split (LinearMap.ker d).subtype
    (generalizedInverseKernelRetraction d a ha)
    (generalizedInverseKernelRetraction_subtype d a ha)

/-- Over a Noetherian ring the kernel is finite, independently of H¹. -/
theorem finite_projective_kernel_of_generalizedInverse [IsNoetherianRing R]
    [Module.Finite R P] [Module.Projective R P]
    (d : P →ₗ[R] Q) (a : Q →ₗ[R] P) (ha : (d.comp a).comp d = d) :
    Module.Finite R (LinearMap.ker d) ∧ Module.Projective R (LinearMap.ker d) :=
  ⟨inferInstance, projective_kernel_of_generalizedInverse d a ha⟩

#print axioms generalizedInverseKernelRetraction
#print axioms generalizedInverseKernelRetraction_subtype
#print axioms projective_kernel_of_generalizedInverse
#print axioms finite_projective_kernel_of_generalizedInverse

end HodgeLean.Foundations.Library.BaseChange
