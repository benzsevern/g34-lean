module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.BoundaryUniversalFamily
public import HodgeLean.Foundations.Program.LocalSystemExteriorPower
public import HodgeLean.Foundations.Program.CycleSpreadingDefs
public import HodgeLean.Foundations.Program.WeilPeriod.WeilMemberHodgeDimensions
public import HodgeLean.Adapters.TorusCohomology
public import HodgeLean.Foundations.Program.TorusCohomologyDescent
public import HodgeLean.Foundations.Program.RelativeTorusVHS

/-! # Cup–wedge comparison for the marked spread family -/

@[expose] public section

noncomputable section

open HodgeLean.Adapters HodgeLean.Foundations.Singular HodgeLean.Papers HodgeLean.RealDefs

namespace HodgeLean.Foundations.Program.G34Native

local notation "B" => wtr_Domain 4
local notation "F" => boundary_g34_universalFamily

set_option maxHeartbeats 400000 in
/-- Identify the cohomology in the Weil degree with the eighth exterior power.
Source: `MarkedSpreadBettiChecks.lean`, using `weil_member_hodge_dimensions`
and the cup–wedge comparison. -/
def markedSpreadCupWedge (m : B) :
    HQ ((F).univ m).X (2 * f1_weilDegree ((F).univ m)) ≃ₗ[ℚ]
      (⋀[ℚ]^8 (HQ ((F).univ m).X 1)) := by
  have hdegree : f1_weilDegree ((F).univ m) = 4 :=
    (weil_member_hodge_dimensions ((F).univ m) ((F).member m).polarized).2.1
  rw [hdegree]
  exact ((torusCohomology_cupProductOf ((F).univ m).X).cupWedgeEquiv 8).symm

example (m : B) :
    HQ ((F).univ m).X (2 * f1_weilDegree ((F).univ m)) ≃ₗ[ℚ]
      (⋀[ℚ]^8 (HQ ((F).univ m).X 1)) :=
  markedSpreadCupWedge m

set_option maxHeartbeats 400000 in
/-- The comparison on degree one from the integral homology and fibre periods.
Source: `RelativeH1ConsumerChecks.lean`, using `torus_integralCharacters_flat`. -/
def markedSpreadPeriodCompare
    (H : b2_LatticeLocalSystem B)
    (periods : ∀ m, H.fiber m ≃+ b2_abelianLattice ((F).univ m).X) :
    ∀ m, (b2b_dualLocalSystem H).fiber m ≃ₗ[ℚ] HQ ((F).univ m).X 1 :=
  (torus_integralCharacters_flat H id (fun m ↦ ((F).univ m).X) periods).choose

example
    (H : b2_LatticeLocalSystem B)
    (periods : ∀ m, H.fiber m ≃+ b2_abelianLattice ((F).univ m).X) :
    ∀ m, (b2b_dualLocalSystem H).fiber m ≃ₗ[ℚ] HQ ((F).univ m).X 1 :=
  markedSpreadPeriodCompare H periods

/-- The dependent pair supplying `L` and `mark` to the spread consumer.
Source: the first two existential binders of `RelativeH1ConsumerChecks.lean`. -/
abbrev MarkedSpreadBettiPair :=
  Σ L : d1_LocalSystem B,
    ∀ m, HQ ((F).univ m).X (2 * f1_weilDegree ((F).univ m)) ≃ₗ[ℚ] L.fiber m

example : MarkedSpreadBettiPair → d1_LocalSystem B := Sigma.fst

end HodgeLean.Foundations.Program.G34Native
