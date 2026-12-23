module

public import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryPolydiscCharts
public import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryPolydiscGeometry

@[expose] public section


/-! # Identification of units A and B's retained lifted filtrations -/
noncomputable section
open scoped UpperHalfPlane
namespace HodgeLean.Foundations.Program

/-- The two cover-coordinate presentations retain the same inverse-transport marking.
Source: Schmid, Invent. Math. 22 (1973), §4 before (4.12).
-/
theorem boundary_actual_lifted_eq {n : ℕ}
    (V : d1_PolarizedVHS (Fin n → ℂ) (boundary_punctured n))
    (z₀ z : boundary_upperChart n) (p : ℤ) :
    letI := boundary_upperChart_simplyConnected n
    boundary_liftedPeriod V (boundary_chartCover n) z₀ z p =
      boundary_lifted V (boundary_upperChart_homeomorph n z₀)
        (boundary_upperChart_homeomorph n z) p := by
  letI := boundary_upperChart_simplyConnected n
  letI := boundary_productCover_simplyConnected (Fin n)
  let γ := (PathConnectedSpace.somePath z z₀).map
    (boundary_upperChart_homeomorph n).continuous
  have hp := SimplyConnectedSpace.paths_homotopic γ
    (PathConnectedSpace.somePath (boundary_upperChart_homeomorph n z)
      (boundary_upperChart_homeomorph n z₀))
  have he : ((Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath z z₀)).map
      (boundary_chartCover n)) = Path.Homotopic.Quotient.mk
        ((PathConnectedSpace.somePath (boundary_upperChart_homeomorph n z)
          (boundary_upperChart_homeomorph n z₀)).map (boundary_cover n).continuous) :=
    Quotient.sound (hp.map (boundary_cover n))
  unfold boundary_liftedPeriod boundary_coverMarking boundary_lifted
  exact congrArg (fun f ↦ (V.F p ((boundary_chartCover n) z)).map f)
    (congrArg (fun γ ↦ (V.L.transport γ).toLinearMap.baseChange ℂ) he)

/-- B's actual lifted filtration is holomorphic in the simultaneous analytic cover chart.
Source: Griffiths, Periods of integrals III, §1; Schmid, §4 before (4.12).
-/
theorem boundary_actual_lifted_holomorphic {n : ℕ}
    (V : d1_PolarizedVHS (Fin n → ℂ) (boundary_punctured n))
    (z₀ : boundary_upperChart n) (p : ℤ) :
    d1_IsHolomorphicFamilyOn (Fin n → ℂ)
      (fun z ↦ boundary_lifted V (boundary_upperChart_homeomorph n z₀)
        (boundary_upperChart_homeomorph n z) p) Set.univ := by
  letI := boundary_upperChart_simplyConnected n
  have h := boundary_polydisc_liftedPeriod_holomorphic n V z₀ p
  have he : (fun z ↦ boundary_liftedPeriod V (boundary_chartCover n) z₀ z p) =
      (fun z ↦ boundary_lifted V (boundary_upperChart_homeomorph n z₀)
        (boundary_upperChart_homeomorph n z) p) :=
    funext fun z ↦ boundary_actual_lifted_eq V z₀ z p
  exact he ▸ h

end HodgeLean.Foundations.Program
