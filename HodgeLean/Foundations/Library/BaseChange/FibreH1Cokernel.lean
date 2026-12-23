module

public import HodgeLean.Foundations.Library.BaseChange.GeneralizedInverseKernel
public import Mathlib.LinearAlgebra.TensorProduct.RightExactness

@[expose] public section

/-! # H¹ vanishing detects the original cokernel's fibre injection -/
noncomputable section
open scoped TensorProduct
namespace HodgeLean.Foundations.Library.BaseChange

universe u v w
variable {R : Type u} [CommRing R]
  {P Q T : Type v} [AddCommGroup P] [Module R P]
  [AddCommGroup Q] [Module R Q] [AddCommGroup T] [Module R T]

/-- The next differential descends to the actual cokernel of the first. -/
def cokernelNextDifferential (d : P →ₗ[R] Q) (e : Q →ₗ[R] T)
    (hde : e.comp d = 0) : (Q ⧸ LinearMap.range d) →ₗ[R] T :=
  (LinearMap.range d).liftQ e (LinearMap.range_le_ker_iff.mpr hde)

/-- Vanishing of the original H¹ quotient implies injectivity on the
scalar-extended cokernel; this uses right exactness, without assuming flatness. -/
theorem cokernelNextDifferential_baseChange_injective
    (d : P →ₗ[R] Q) (e : Q →ₗ[R] T) (hde : e.comp d = 0)
    (A : Type w) [CommRing A] [Algebra R A]
    (hH1 : Subsingleton
      (LinearMap.ker (e.baseChange A) ⧸
        (LinearMap.range (d.baseChange A)).comap (LinearMap.ker (e.baseChange A)).subtype)) :
    Function.Injective ((cokernelNextDifferential d e hde).baseChange A) := by
  let q := (LinearMap.range d).mkQ
  have hc : (cokernelNextDifferential d e hde).comp q = e :=
    Submodule.liftQ_mkQ _ _ _
  have hex := lTensor_exact A d.exact_map_mkQ_range (Submodule.mkQ_surjective (LinearMap.range d))
  have htop : (LinearMap.range (d.baseChange A)).comap
      (LinearMap.ker (e.baseChange A)).subtype = ⊤ :=
    Submodule.Quotient.subsingleton_iff.mp hH1
  rw [injective_iff_map_eq_zero]
  intro y hy
  obtain ⟨z, rfl⟩ := q.lTensor_surjective A (Submodule.mkQ_surjective _) y
  have hz : e.baseChange A z = 0 := by
    rw [← hc, LinearMap.baseChange_comp]
    exact hy
  have hm : z ∈ LinearMap.range (d.baseChange A) := by
    change (⟨z, hz⟩ : LinearMap.ker (e.baseChange A)) ∈
      (LinearMap.range (d.baseChange A)).comap (LinearMap.ker (e.baseChange A)).subtype
    rw [htop]
    trivial
  exact (hex z).mpr hm

#print axioms cokernelNextDifferential
#print axioms cokernelNextDifferential_baseChange_injective
end HodgeLean.Foundations.Library.BaseChange
