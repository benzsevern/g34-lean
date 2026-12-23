module

public import HodgeLean.Foundations.LefschetzOneOne.AnalyticDefs
public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.LogarithmicSimplexValue

@[expose] public section

/-! Actual holomorphic units as continuous functions to the punctured complex line. -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo
variable (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]

/-- Actual holomorphic unit values are nonzero at every point of their open.
Source: Grauert–Remmert, Coherent Analytic Sheaves, §4.1. -/
theorem holomorphicUnitValue_ne_zero (U : Opens (TopCat.of (ComplexPoint X)))
    (a : ((Analytic.f4_analytification X).atlas.holSubring (U : Set (ComplexPoint X)))ˣ)
    (x : U) : a.val.val x ≠ 0 := by
  have hv := congrArg
    (fun f : (Analytic.f4_analytification X).atlas.holSubring (U : Set (ComplexPoint X)) =>
      f.val x) a.val_inv
  change a.val.val x * a.inv.val x = 1 at hv
  intro hz
  rw [hz, zero_mul] at hv
  exact zero_ne_one hv

/-- Retain the actual pointwise values of a holomorphic unit as a continuous punctured-plane map.
Source: Grauert–Remmert, Coherent Analytic Sheaves, §4.1; Voisin I, Theorem 11.30. -/
def holomorphicUnitContinuous (U : Opens (TopCat.of (ComplexPoint X)))
    (a : ((Analytic.f4_analytification X).atlas.holSubring (U : Set (ComplexPoint X)))ˣ) :
    C(U, {z : ℂ // z ≠ 0}) :=
  ⟨fun x => ⟨a.val.val x, holomorphicUnitValue_ne_zero X U a x⟩,
    Continuous.subtype_mk
      (Analytic.an_isHolFun_continuous (Analytic.f4_analytification X) a.val.property) _⟩

#print axioms holomorphicUnitValue_ne_zero
#print axioms holomorphicUnitContinuous
end HodgeLean.Foundations.LefschetzOneOne.StageTwo
