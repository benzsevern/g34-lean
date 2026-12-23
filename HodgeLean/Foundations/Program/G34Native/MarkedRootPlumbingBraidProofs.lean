module

public import HodgeLean.Foundations.Program.G34Native.MarkedRootPlumbingBraidDefs

/-! Meridian formula in the first-return convention. -/

@[expose] public section

noncomputable section
open scoped UpperHalfPlane
open HodgeLean.Foundations.Program

namespace HodgeLean.Foundations.Program.G34Native

theorem marked_root_plumbing_braid_meridian_aux
    (z₀ : Fin 17 → ℍ) (rev : Bool) (j : Fin 17) :
    markedRootPlumbingBraid z₀ rev (FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk (boundary_loop z₀ j))) =
      ((if rev then (markedPhiPositiveBraid j)⁻¹ else markedPhiPositiveBraid j) ^
        markedRootPlumbingHurwitzPeriod j) ^
          (markedRootPlumbingCenterOrder * markedRootPlumbingSemisimplePeriod j) := by
  rw [markedRootPlumbingBraid, marked_phi_reference_torus_braid_meridian, ← pow_mul]
  congr 1
  unfold markedRootPlumbingExponent
  rw [Nat.mul_comm markedRootPlumbingCenterOrder, Nat.mul_assoc]

#print axioms marked_root_plumbing_braid_meridian_aux

end HodgeLean.Foundations.Program.G34Native
