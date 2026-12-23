module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedFullSlitFrameDefs
public import HodgeLean.Foundations.Program.PeriodBoundary.BoundarySimultaneousLog

@[expose] public section

noncomputable section
open HodgeLean.Papers HodgeLean.RealDefs
open scoped BigOperators Matrix UpperHalfPlane TensorProduct

namespace HodgeLean.Foundations.Program.G34Native.MarkedFullSlitMarking

open MarkedFullSlitFrame (embed plane pullback)

local notation "Base" => (Fin 17 → ℂ)
local notation "Block" => (Fin 4 → ℂ)
local notation "root" => (hp_embed QuadraticAlgebra.omega)
local notation "fibreRoot" => (2 * hp_embed g34b_ω + 1)
local notation "chartL" => marked_root_limit_chart true

variable {W : TopologicalSpace.Opens Base} {s : marked_smoothing_domain W → PrintedCoverIndex}

/-- The chart representative of a rescaled point.
Source: `MarkedDiagonalIntegralDataOf.chart_mem`. -/
def chartPoint (D : MarkedDiagonalIntegralData W s) (b : boundary_punctured 17)
    (hb : ∀ j, 0 < (b.val j).re) : marked_smoothing_domain W :=
  ⟨_, D.chart_mem b hb⟩

example (D : MarkedDiagonalIntegralData W s) (b : boundary_punctured 17)
    (hb : ∀ j, 0 < (b.val j).re) (j : Fin 17) :
    (chartPoint D b hb).val j = (D.radius : ℂ) * b.val j := rfl

/-- Compare the untwisted reference fibre with the printed fibre via the principal lift.
Source: `boundary_untwisted`, `boundary_cover_principalLift`, and
`MarkedDiagonalIntegralDataOf.compare`. -/
def referenceComparison (D : MarkedDiagonalIntegralData W s) (b : boundary_punctured 17)
    (hb : ∀ j, 0 < (b.val j).re) :
    D.variation.L.cFiber (boundary_cover 17 (fun _ ↦ D.reference)) →ₗ[ℂ]
      (ℂ ⊗[ℚ] HQ (markedPrintedGeometricPrymFamily.toPrymFamily.fiber
        (s (chartPoint D b hb))).X 1) :=
  let z₀ : Fin 17 → ℍ := fun _ ↦ D.reference
  let z := boundary_principalLift b
  let γ := (((PathConnectedSpace.somePath z₀ z).map (boundary_cover 17).continuous).cast
    rfl (boundary_cover_principalLift b).symm)
  (D.compare b hb).toLinearMap.baseChange ℂ ∘ₗ
    (D.variation.L.transport (Path.Homotopic.Quotient.mk γ)).toLinearMap.baseChange ℂ ∘ₗ
    e1_expNil (-(∑ j, (z j : ℂ) •
      (e1_monodromyLog (boundary_monodromy D.variation z₀ j).toLinearMap).baseChange ℂ))

example (D : MarkedDiagonalIntegralData W s) (b : boundary_punctured 17)
    (hb : ∀ j, 0 < (b.val j).re) : referenceComparison D b hb 0 = 0 :=
  map_zero _

/-- The normalized positive marking used in A6.
Source: `marked_slit_common_rational_marking` and `marked_slit_normalized_graph_coordinates`. -/
abbrev positiveMark :=
  let h := marked_slit_common_rational_marking W s ⟨0, wtr_zero_mem 4⟩
  (marked_slit_normalized_graph_coordinates W s ⟨0, wtr_zero_mem 4⟩
    h.choose h.choose_spec.1 h.choose_spec.2).choose

example (t : marked_smoothing_domain W) : positiveMark (s := s) t 0 = 0 :=
  map_zero _

/-- Include the marked positive eigensummand in the printed cohomology.
Source: `marked_smoothing_plane`. -/
def printedInclusion (t : marked_smoothing_domain W) :=
  (Module.End.eigenspace
    ((markedPrintedGeometricPrymFamily.toPrymFamily.fiber (s t)).W.J.baseChange ℂ)
    fibreRoot).subtype ∘ₗ (positiveMark (s := s) t).toLinearMap

example (t : marked_smoothing_domain W) : printedInclusion (s := s) t 0 = 0 :=
  map_zero _

/-- The printed untwist expressed in the prescribed left chart.
Source: `marked_limit_untwist` and the inverse range in
`marked_smoothing_forward_of_inverse_range`. -/
def printedUntwist (ε : ℤ) (c : Fin 17 → ℕ) (t : Base) : (Block × Block) →ₗ[ℂ] (Block × Block) :=
  (chartL).toLinearMap ∘ₗ marked_limit_untwist hp_embed ε c t ∘ₗ
    (LinearEquiv.sumArrowLequivProdArrow (Fin 4) (Fin 4) ℂ ℂ).symm.toLinearMap

example (ε : ℤ) (c : Fin 17 → ℕ) (t : Base) : printedUntwist ε c t 0 = 0 :=
  map_zero _

/-- The printed plane after untwisting in the prescribed left chart.
Source: `marked_smoothing_plane` and `MarkedFullSlitFrameChecks`. -/
abbrev printedPlane (ε : ℤ) (c : Fin 17 → ℕ) (t : marked_smoothing_domain W) :=
  (marked_smoothing_plane (s t) fibreRoot (positiveMark (s := s) t)).map
    (printedUntwist ε c t.val)

example (ε : ℤ) (c : Fin 17 → ℕ) (t : marked_smoothing_domain W) :
    0 ∈ printedPlane (s := s) ε c t :=
  Submodule.zero_mem _

end HodgeLean.Foundations.Program.G34Native.MarkedFullSlitMarking
