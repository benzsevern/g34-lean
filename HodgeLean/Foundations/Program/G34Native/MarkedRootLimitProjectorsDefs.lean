module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedLeafMarkings
public import HodgeLean.Foundations.Program.G34Native.MarkedPhiNamed
public import HodgeLean.Foundations.Program.G34Native.BoundaryUniversalFamily
public import HodgeLean.Foundations.Program.LimitMixedHodgeDefs

@[expose] public section

noncomputable section
open HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Adapters
open scoped UpperHalfPlane TensorProduct

namespace HodgeLean.Foundations.Program.G34Native

local notation "Base" => (Fin 17 → ℂ)
local notation "Block" => (Fin 4 → ℂ)
local notation "Ambient" => (Fin 4 ⊕ Fin 4 → ℂ)
local notation "root" => (hp_embed QuadraticAlgebra.omega)
local notation "seedPeriod" => (Subtype.mk 0 (wtr_zero_mem 4) : wtr_Domain 4)

variable {W : TopologicalSpace.Opens Base} {s : marked_smoothing_domain W → PrintedCoverIndex}

/-- The positive-root coordinates from the normalized marked reference.
Source: `marked_diagonal_reference_eigenmarkings`, left model block. -/
def marked_root_limit_left_mark (D : MarkedDiagonalIntegralData W s) :
    Ambient ≃ₗ[ℂ] (marked_diagonal_operator D).eigenspace root :=
  let h := marked_slit_common_rational_marking W s seedPeriod
  (marked_diagonal_reference_eigenmarkings W s seedPeriod h.choose h.choose_spec.1 h.choose_spec.2 D).choose

example (D : MarkedDiagonalIntegralData W s) :
    marked_root_limit_left_mark D 0 = 0 :=
  map_zero _

/-- The negative-root coordinates in the same marking.
Source: `marked_diagonal_reference_eigenmarkings`, right model block. -/
def marked_root_limit_right_mark (D : MarkedDiagonalIntegralData W s) :
    Ambient ≃ₗ[ℂ] (marked_diagonal_operator D).eigenspace (-root) :=
  let h := marked_slit_common_rational_marking W s seedPeriod
  (marked_diagonal_reference_eigenmarkings W s seedPeriod h.choose h.choose_spec.1 h.choose_spec.2 D).choose_spec.choose

example (D : MarkedDiagonalIntegralData W s) :
    marked_root_limit_right_mark D 0 = 0 :=
  map_zero _

/-- The normalized period of the chosen marking at the VHS reference.
Source: `marked_normalized_positive_slit_period`. -/
def marked_root_reference_period (D : MarkedDiagonalIntegralData W s) : wtr_Domain 4 :=
  let h := marked_slit_common_rational_marking W s seedPeriod
  let p := marked_normalized_positive_slit_period W s seedPeriod h.choose h.choose_spec.1 h.choose_spec.2
  let t : marked_smoothing_domain W :=
    ⟨_, D.chart_mem (boundary_cover 17 (fun _ ↦ D.reference)) D.reference_pos⟩
  ⟨p.val t, p.property.1 t.property⟩

example (D : MarkedDiagonalIntegralData W s) :
    (marked_root_reference_period D).val ∈ wtr_Domain 4 :=
  (marked_root_reference_period D).property

set_option maxHeartbeats 400000 in
/-- Move from the literal universal period fibre into the integral VHS reference.
Source: `boundary_g34_universalFamily_fibres`, `weil_period_fibreMarking` and
`MarkedDiagonalIntegralData.compare`. -/
def marked_root_reference_period_mark (D : MarkedDiagonalIntegralData W s) :
    HQ (boundary_g34_universalFamily.univ (marked_root_reference_period D)).X 1 ≃ₗ[ℚ]
      D.variation.L.fiber (boundary_cover 17 (fun _ ↦ D.reference)) := by
  rw [boundary_g34_universalFamily_fibres]
  let h := marked_slit_common_rational_marking W s seedPeriod
  let t : marked_smoothing_domain W :=
    ⟨_, D.chart_mem (boundary_cover 17 (fun _ ↦ D.reference)) D.reference_pos⟩
  exact ((weil_period_fibreMarking 3 1 (by norm_num) (marked_root_reference_period D) seedPeriod).trans
    (h.choose t)).trans (D.compare _ D.reference_pos).symm

example (D : MarkedDiagonalIntegralData W s) :
    marked_root_reference_period_mark D 0 = 0 :=
  map_zero _

/-- The polynomial map in the VHS reference, a projector when `a` is either embedded root.
Source: `submodule_eq_sup_inf_eigenspaces_of_quadratic` and `marked_diagonal_operator`. -/
def marked_root_limit_projector (D : MarkedDiagonalIntegralData W s) (a : ℂ) :
    Module.End ℂ (D.variation.L.cFiber (boundary_cover 17 (fun _ ↦ D.reference))) :=
  let H := D.variation.L.cFiber (boundary_cover 17 (fun _ ↦ D.reference))
  let A : Module.End ℂ H := marked_diagonal_operator D
  let B : Module.End ℂ H := (-a) • LinearMap.id
  (a - (-a))⁻¹ • (A - B)

example (D : MarkedDiagonalIntegralData W s) (a : ℂ) :
    marked_root_limit_projector D a 0 = 0 :=
  map_zero _

/-- The two heads follow the source blocks of `weil_period_frame`.
Source: van Geemen, LNM 1594, §§5.7–5.10; `weil_period_frame`. -/
def marked_root_limit_chart (left : Bool) : Ambient ≃ₗ[ℂ] Block × Block :=
  let coords := LinearEquiv.sumArrowLequivProdArrow (Fin 4) (Fin 4) ℂ ℂ
  if left then coords else coords.trans (LinearEquiv.prodComm ℂ Block Block)

example (v : Ambient) : (marked_root_limit_chart false v).1 = fun j ↦ v (Sum.inr j) :=
  rfl

/-- The vertical space of each prescribed head in the reference fibre.
Source: `marked_diagonal_reference_eigenmarkings` and `weil_period_frame`. -/
def marked_root_limit_vertical (D : MarkedDiagonalIntegralData W s) (left : Bool) :
    Submodule ℂ (D.variation.L.cFiber (boundary_cover 17 (fun _ ↦ D.reference))) :=
  let vertical := (marked_root_limit_chart left).symm.toLinearMap ∘ₗ
    LinearMap.inr ℂ Block Block
  if left then
    LinearMap.range (((marked_diagonal_operator D).eigenspace root).subtype ∘ₗ
      (marked_root_limit_left_mark D).toLinearMap ∘ₗ vertical)
  else
    LinearMap.range (((marked_diagonal_operator D).eigenspace (-root)).subtype ∘ₗ
      (marked_root_limit_right_mark D).toLinearMap ∘ₗ vertical)

example (D : MarkedDiagonalIntegralData W s) (left : Bool) :
    0 ∈ marked_root_limit_vertical D left :=
  (marked_root_limit_vertical D left).zero_mem

end HodgeLean.Foundations.Program.G34Native
