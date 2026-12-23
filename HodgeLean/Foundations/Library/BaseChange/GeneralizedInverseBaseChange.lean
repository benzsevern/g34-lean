module

public import HodgeLean.Foundations.Library.BaseChange.GeneralizedInverseKernel

@[expose] public section

/-! # The canonical tensor-to-kernel map for a split differential -/

noncomputable section
open scoped TensorProduct
namespace HodgeLean.Foundations.Library.BaseChange

universe u v w
variable {R : Type u} [CommRing R]
  {P Q : Type v} [AddCommGroup P] [Module R P]
  [AddCommGroup Q] [Module R Q]

/-- A generalized inverse makes the canonical tensor-to-kernel map bijective
for every coefficient algebra. The map is the original `kerBaseChangeHom`. -/
theorem kerBaseChangeHom_bijective_of_generalizedInverse
    (d : P →ₗ[R] Q) (a : Q →ₗ[R] P) (ha : (d.comp a).comp d = d)
    (A : Type w) [CommRing A] [Algebra R A] :
    Function.Bijective (TwoChartCech.kerBaseChangeHom d A) := by
  let r := generalizedInverseKernelRetraction d a ha
  have hr : r.comp (LinearMap.ker d).subtype = LinearMap.id :=
    generalizedInverseKernelRetraction_subtype d a ha
  have hs : (LinearMap.ker d).subtype.comp r = LinearMap.id - a.comp d := rfl
  have hri : (r.baseChange A).comp ((LinearMap.ker d).subtype.baseChange A) =
      LinearMap.id := by
    rw [← LinearMap.baseChange_comp, hr, LinearMap.baseChange_id]
  constructor
  · intro x y h
    have h' := congrArg (fun z : LinearMap.ker (d.baseChange A) =>
      r.baseChange A z.val) h
    exact (congrArg (fun f : _ →ₗ[A] _ => f x) hri).symm.trans
      (h'.trans (congrArg (fun f : _ →ₗ[A] _ => f y) hri))
  · intro y
    refine ⟨r.baseChange A y.val, ?_⟩
    apply Subtype.ext
    change ((LinearMap.ker d).subtype.baseChange A) (r.baseChange A y.val) = y.val
    rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, hs,
      LinearMap.baseChange_sub, LinearMap.baseChange_id, LinearMap.baseChange_comp]
    change y.val - a.baseChange A (d.baseChange A y.val) = y.val
    rw [y.property, map_zero, sub_zero]

#print axioms kerBaseChangeHom_bijective_of_generalizedInverse
end HodgeLean.Foundations.Library.BaseChange
