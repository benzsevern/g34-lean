module

public import HodgeLean.Foundations.Motives.CorrespondenceComplexLinePoint
public import HodgeLean.Foundations.ComplexPointGroup
public import Mathlib.Topology.Homotopy.Affine

@[expose] public section

/-! # Homotopies of sections of the actual product with the polynomial line
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.Adapters HodgeLean.Foundations
open CategoryTheory.MonoidalCategory
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

/-- The continuous constant-parameter section of the actual scheme product.
Source: upstream `Point.lift`; `complexPointProdHomeomorph`. -/
def complexLineProductSection (X : Over (Spec ↧ℂ)) (c : ℂ) :
    C(ComplexPoint X, ComplexPoint (X ⊗ Over.mk (a3b2_lineToBase ℂ))) :=
  ⟨fun x => (complexPointProdHomeomorph X (Over.mk (a3b2_lineToBase ℂ))).symm
    (x, complexLineEvaluationPoint c),
    (complexPointProdHomeomorph X (Over.mk (a3b2_lineToBase ℂ))).symm.continuous.comp
      (continuous_id.prodMk continuous_const)⟩

/-- Linear motion of the complex parameter gives a homotopy between the
actual constant-parameter sections, for every scheme over the complex base. -/
theorem complexLineProductSection_homotopy (X : Over (Spec ↧ℂ)) (a b : ℂ) :
    Nonempty (ContinuousMap.Homotopy (complexLineProductSection X a)
      (complexLineProductSection X b)) := by
  let P : C(ℂ, ComplexPoint (Over.mk (a3b2_lineToBase ℂ))) :=
    ⟨complexLineEvaluationPoint, continuous_complexLineEvaluationPoint⟩
  let E : C(ComplexPoint X × ComplexPoint (Over.mk (a3b2_lineToBase ℂ)),
      ComplexPoint (X ⊗ Over.mk (a3b2_lineToBase ℂ))) :=
    ⟨(complexPointProdHomeomorph X (Over.mk (a3b2_lineToBase ℂ))).symm,
      (complexPointProdHomeomorph X (Over.mk (a3b2_lineToBase ℂ))).symm.continuous⟩
  let H := (ContinuousMap.Homotopy.refl P).comp
    (ContinuousMap.Homotopy.affine (ContinuousMap.const (ComplexPoint X) a)
      (ContinuousMap.const (ComplexPoint X) b))
  let K := (ContinuousMap.Homotopy.refl E).comp
    ((ContinuousMap.Homotopy.refl (ContinuousMap.id (ComplexPoint X))).prodMk H)
  exact ⟨K.cast (by apply ContinuousMap.ext; intro x; rfl) (by apply ContinuousMap.ext; intro x; rfl)⟩

#print axioms complexLineProductSection_homotopy
end HodgeLean.Foundations.Motives
