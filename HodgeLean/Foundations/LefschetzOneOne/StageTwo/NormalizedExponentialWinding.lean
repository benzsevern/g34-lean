module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.NormalizedExponentialCover
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Analysis.Convex.Contractible

@[expose] public section

/-! Winding in the punctured complex line for the literal normalized exponential covering. -/
noncomputable section
set_option maxHeartbeats 200000
open Topology
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo

/-- The winding isomorphism of the actual normalized complex exponential covering.
Source: Voisin, Hodge Theory and Complex Algebraic Geometry I, Theorem 11.30. -/
def normalizedExpWindingIso :
    FundamentalGroup {z : ℂ // z ≠ 0} (normalizedExpCover 0) ≃* Multiplicative ℤ :=
  (normalizedExpCover_isAddQuotient.fundamentalGroupEquiv ⟨0, rfl⟩).trans
    (MulOpposite.opMulEquiv.symm.trans
      (AddSubgroup.zmultiplesEquivInt (one_ne_zero : (1 : ℂ) ≠ 0)).toMultiplicative)

#print axioms normalizedExpWindingIso
end HodgeLean.Foundations.LefschetzOneOne.StageTwo
