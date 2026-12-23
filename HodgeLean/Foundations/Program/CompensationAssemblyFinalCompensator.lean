module

public import HodgeLean.Foundations.Program.CompensationAssemblyFinalSpan
public import HodgeLean.Foundations.Program.CompensationAssembly
public import HodgeLean.Foundations.Program.CompensationAssemblyFinalMembership
public import HodgeLean.Foundations.Program.CompensationAssemblyFinalCoordinates
public import HodgeLean.Foundations.Program.CompensationAssemblyFinalTensor

@[expose] public section

/-! The discriminant identity for the compensating product. -/
noncomputable section
set_option maxHeartbeats 400000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
attribute [local instance 100] LieRing.ofAssociativeRing
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj TensorProduct
open HodgeLean.RealDefs HodgeLean.Adapters HodgeLean.Foundations HodgeLean.Papers
open HodgeLean.Foundations.Symplectic ComplexConjugate
namespace HodgeLean.Foundations.Program

theorem cqa_compensating_class (t b : ℚ) (ht : t ≠ 0) (hb : b ≠ 0)
    (h : SameNormClass 3 (t * b) 1) : cq_ratClass t ht * cp_ratClass b hb = 1 := by
  have he := cq_norm_class_bridge (t * b) 1 (mul_ne_zero ht hb) one_ne_zero h
  have hm : cq_ratClass t ht * cp_ratClass b hb = cq_ratClass (t * b) (mul_ne_zero ht hb) := by
    unfold cq_ratClass cp_ratClass
    rw [← QuotientGroup.mk_mul]
    congr 1
    ext
    rfl
  rw [hm, he]
  simp [cq_ratClass]

end HodgeLean.Foundations.Program
