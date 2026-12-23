module
-- shake: keep-all

public import HodgeLean.Foundations.Program.BoundaryPeriod.BoundaryLocalPeriodAndEigenTransport

@[expose] public section

noncomputable section
namespace HodgeLean.Foundations.Program

/-- Choose one coefficient section at the center and reuse it throughout the chart.
Source: Griffiths–Harris, Principles of Algebraic Geometry, Ch. 1, §5, and
`LinearMap.exists_rightInverse_of_surjective`. -/
def boundary_reduceFrameAt {X C P Q : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup C] [NormedSpace ℂ C] [FiniteDimensional ℂ C]
    [NormedAddCommGroup P] [NormedSpace ℂ P] [FiniteDimensional ℂ P]
    [NormedAddCommGroup Q] [NormedSpace ℂ Q]
    (a : X) (F : X → C →L[ℂ] P × Q)
    (hs : Function.Surjective ((ContinuousLinearMap.fst ℂ P Q).comp (F a))) : X → P →L[ℂ] P × Q :=
  let head := ((ContinuousLinearMap.fst ℂ P Q).comp (F a)).toLinearMap
  let S := Classical.choose (head.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hs))
  fun t ↦ (F t).comp S.toContinuousLinearMap

example (F : ℂ → ℂ →L[ℂ] ℂ × ℂ)
    (hs : Function.Surjective ((ContinuousLinearMap.fst ℂ ℂ ℂ).comp (F 0))) :
    boundary_reduceFrameAt 0 F hs 1 0 = 0 :=
  map_zero _

end HodgeLean.Foundations.Program
