module

public import HodgeLean.Foundations.Program.G34Native.MarkedUntwistedLimitDefs
public import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryDiagonalE1Adapter
public import HodgeLean.Foundations.Program.PrymFamilyPositivityDefs

@[expose] public section

noncomputable section
open HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Adapters
open scoped UpperHalfPlane
namespace HodgeLean.Foundations.Program.G34Native

/-- Relative integral first cohomology on the rescaled punctured smoothing polydisc,
with its comparison to the geometric Pryms selected by the marked chart.
Source: G34 v1.5, Proposition 3.1, Lemma 8.2 and proof of Proposition 8.5;
Schmid, Invent. Math. 22 (1973), §4. -/
structure MarkedDiagonalIntegralDataOf (F : g34h_PrymFamily)
    (W : TopologicalSpace.Opens (Fin 17 → ℂ))
    (s : marked_smoothing_domain W → F.S) where
  radius : ℝ
  radius_pos : 0 < radius
  chart_mem : ∀ b : boundary_punctured 17, (∀ j, 0 < (b.val j).re) →
    (fun j ↦ (radius : ℂ) * b.val j) ∈ (marked_smoothing_domain W : Set (Fin 17 → ℂ))
  variation : d1_PolarizedVHS (Fin 17 → ℂ) (boundary_punctured 17)
  weight_one : variation.weight = 1
  effective : ∀ b, variation.F 0 b = ⊤
  lattice : ∀ b, Submodule ℤ (variation.L.fiber b)
  lattice_fg : ∀ b, (lattice b).FG
  lattice_span : ∀ b, Submodule.span ℚ (lattice b : Set (variation.L.fiber b)) = ⊤
  lattice_flat : ∀ b b' (γ : Path.Homotopic.Quotient b b') x, x ∈ lattice b →
    variation.L.transport γ x ∈ lattice b'
  compare : ∀ b (hb : ∀ j, 0 < (b.val j).re), variation.L.fiber b ≃ₗ[ℚ]
    HQ (F.fiber
      (s ⟨_, chart_mem b hb⟩)).X 1
  compare_filtration : ∀ b hb, (variation.F 1 b).map ((compare b hb).toLinearMap.baseChange ℂ) =
    b60c_F (F.fiber (s ⟨_, chart_mem b hb⟩))
  compare_polarization : ∀ b hb x y,
    let P := F
    let k := s ⟨_, chart_mem b hb⟩
    variation.Q b x y =
      polarizationForm (torusCohomology_cupProductOf (P.fiber k).X) (P.nondegenerate k)
        (compare b hb x) (compare b hb y)
  compare_integral : ∀ b hb x, x ∈ lattice b ↔
    ∀ l, ∃ m : ℤ, b63g4_periodEval
      (F.fiber (s ⟨_, chart_mem b hb⟩)).X
      l (compare b hb x) = (m : ℚ)
  reference : ℍ
  reference_pos : ∀ j, 0 < ((boundary_cover 17 (fun _ ↦ reference)).val j).re

example {F : g34h_PrymFamily}
    {W : TopologicalSpace.Opens (Fin 17 → ℂ)}
    {s : marked_smoothing_domain W → F.S} (D : MarkedDiagonalIntegralDataOf F W s)
    (b : boundary_punctured 17) (hb : ∀ j, 0 < (b.val j).re) :
    D.variation.L.fiber b ≃ₗ[ℚ] HQ (F.fiber (s ⟨_, D.chart_mem b hb⟩)).X 1 :=
  D.compare b hb

/-- The diagonal comparison over the original marked printed Pryms.
Source: G34 v1.5, Proposition 3.1 and Lemma 8.2; `MarkedDiagonalIntegralDataOf`. -/
abbrev MarkedDiagonalIntegralData
    (W : TopologicalSpace.Opens (Fin 17 → ℂ))
    (s : marked_smoothing_domain W → PrintedCoverIndex) :=
  MarkedDiagonalIntegralDataOf markedPrintedGeometricPrymFamily.toPrymFamily W s

namespace MarkedDiagonalIntegralData

variable {W : TopologicalSpace.Opens (Fin 17 → ℂ)}
    {s : marked_smoothing_domain W → PrintedCoverIndex}

/-- The printed-family specialization of the `radius` projection.
Source: `MarkedDiagonalIntegralDataOf.radius`. -/
abbrev radius (D : MarkedDiagonalIntegralData W s) :=
  MarkedDiagonalIntegralDataOf.radius D

example (D : MarkedDiagonalIntegralData W s) :
    radius D = MarkedDiagonalIntegralDataOf.radius D :=
  rfl

/-- The printed-family specialization of the `radius_pos` projection.
Source: `MarkedDiagonalIntegralDataOf.radius_pos`. -/
abbrev radius_pos (D : MarkedDiagonalIntegralData W s) :=
  MarkedDiagonalIntegralDataOf.radius_pos D

example (D : MarkedDiagonalIntegralData W s) :
    radius_pos D = MarkedDiagonalIntegralDataOf.radius_pos D :=
  rfl

/-- The printed-family specialization of the `chart_mem` projection.
Source: `MarkedDiagonalIntegralDataOf.chart_mem`. -/
abbrev chart_mem (D : MarkedDiagonalIntegralData W s) :=
  MarkedDiagonalIntegralDataOf.chart_mem D

example (D : MarkedDiagonalIntegralData W s) :
    chart_mem D = MarkedDiagonalIntegralDataOf.chart_mem D :=
  rfl

/-- The printed-family specialization of the `variation` projection.
Source: `MarkedDiagonalIntegralDataOf.variation`. -/
abbrev variation (D : MarkedDiagonalIntegralData W s) :=
  MarkedDiagonalIntegralDataOf.variation D

example (D : MarkedDiagonalIntegralData W s) :
    variation D = MarkedDiagonalIntegralDataOf.variation D :=
  rfl

/-- The printed-family specialization of the `weight_one` projection.
Source: `MarkedDiagonalIntegralDataOf.weight_one`. -/
abbrev weight_one (D : MarkedDiagonalIntegralData W s) :=
  MarkedDiagonalIntegralDataOf.weight_one D

example (D : MarkedDiagonalIntegralData W s) :
    weight_one D = MarkedDiagonalIntegralDataOf.weight_one D :=
  rfl

/-- The printed-family specialization of the `effective` projection.
Source: `MarkedDiagonalIntegralDataOf.effective`. -/
abbrev effective (D : MarkedDiagonalIntegralData W s) :=
  MarkedDiagonalIntegralDataOf.effective D

example (D : MarkedDiagonalIntegralData W s) :
    effective D = MarkedDiagonalIntegralDataOf.effective D :=
  rfl

/-- The printed-family specialization of the `lattice` projection.
Source: `MarkedDiagonalIntegralDataOf.lattice`. -/
abbrev lattice (D : MarkedDiagonalIntegralData W s) :=
  MarkedDiagonalIntegralDataOf.lattice D

example (D : MarkedDiagonalIntegralData W s) :
    lattice D = MarkedDiagonalIntegralDataOf.lattice D :=
  rfl

/-- The printed-family specialization of the `lattice_fg` projection.
Source: `MarkedDiagonalIntegralDataOf.lattice_fg`. -/
abbrev lattice_fg (D : MarkedDiagonalIntegralData W s) :=
  MarkedDiagonalIntegralDataOf.lattice_fg D

example (D : MarkedDiagonalIntegralData W s) :
    lattice_fg D = MarkedDiagonalIntegralDataOf.lattice_fg D :=
  rfl

/-- The printed-family specialization of the `lattice_span` projection.
Source: `MarkedDiagonalIntegralDataOf.lattice_span`. -/
abbrev lattice_span (D : MarkedDiagonalIntegralData W s) :=
  MarkedDiagonalIntegralDataOf.lattice_span D

example (D : MarkedDiagonalIntegralData W s) :
    lattice_span D = MarkedDiagonalIntegralDataOf.lattice_span D :=
  rfl

/-- The printed-family specialization of the `lattice_flat` projection.
Source: `MarkedDiagonalIntegralDataOf.lattice_flat`. -/
abbrev lattice_flat (D : MarkedDiagonalIntegralData W s) :=
  MarkedDiagonalIntegralDataOf.lattice_flat D

example (D : MarkedDiagonalIntegralData W s) :
    lattice_flat D = MarkedDiagonalIntegralDataOf.lattice_flat D :=
  rfl

/-- The printed-family specialization of the `compare` projection.
Source: `MarkedDiagonalIntegralDataOf.compare`. -/
abbrev compare (D : MarkedDiagonalIntegralData W s) :=
  MarkedDiagonalIntegralDataOf.compare D

example (D : MarkedDiagonalIntegralData W s) :
    compare D = MarkedDiagonalIntegralDataOf.compare D :=
  rfl

/-- The printed-family specialization of the `compare_filtration` projection.
Source: `MarkedDiagonalIntegralDataOf.compare_filtration`. -/
abbrev compare_filtration (D : MarkedDiagonalIntegralData W s) :=
  MarkedDiagonalIntegralDataOf.compare_filtration D

example (D : MarkedDiagonalIntegralData W s) :
    compare_filtration D = MarkedDiagonalIntegralDataOf.compare_filtration D :=
  rfl

/-- The printed-family specialization of the `compare_polarization` projection.
Source: `MarkedDiagonalIntegralDataOf.compare_polarization`. -/
abbrev compare_polarization (D : MarkedDiagonalIntegralData W s) :=
  MarkedDiagonalIntegralDataOf.compare_polarization D

example (D : MarkedDiagonalIntegralData W s) :
    compare_polarization D = MarkedDiagonalIntegralDataOf.compare_polarization D :=
  rfl

/-- The printed-family specialization of the `compare_integral` projection.
Source: `MarkedDiagonalIntegralDataOf.compare_integral`. -/
abbrev compare_integral (D : MarkedDiagonalIntegralData W s) :=
  MarkedDiagonalIntegralDataOf.compare_integral D

example (D : MarkedDiagonalIntegralData W s) :
    compare_integral D = MarkedDiagonalIntegralDataOf.compare_integral D :=
  rfl

/-- The printed-family specialization of the `reference` projection.
Source: `MarkedDiagonalIntegralDataOf.reference`. -/
abbrev reference (D : MarkedDiagonalIntegralData W s) :=
  MarkedDiagonalIntegralDataOf.reference D

example (D : MarkedDiagonalIntegralData W s) :
    reference D = MarkedDiagonalIntegralDataOf.reference D :=
  rfl

/-- The printed-family specialization of the `reference_pos` projection.
Source: `MarkedDiagonalIntegralDataOf.reference_pos`. -/
abbrev reference_pos (D : MarkedDiagonalIntegralData W s) :=
  MarkedDiagonalIntegralDataOf.reference_pos D

example (D : MarkedDiagonalIntegralData W s) :
    reference_pos D = MarkedDiagonalIntegralDataOf.reference_pos D :=
  rfl

end MarkedDiagonalIntegralData

example (W : TopologicalSpace.Opens (Fin 17 → ℂ))
    (s : marked_smoothing_domain W → PrintedCoverIndex) (D : MarkedDiagonalIntegralData W s) :
    0 < D.radius :=
  D.radius_pos

variable {W : TopologicalSpace.Opens (Fin 17 → ℂ)} {s : marked_smoothing_domain W → PrintedCoverIndex}

/-- The literal pullback along the polydisc diagonal.
Source: Schmid, Invent. Math. 22 (1973), §4; `boundary_diagonalVHS`. -/
abbrev marked_diagonal_variation (D : MarkedDiagonalIntegralData W s) :
    d1_PolarizedVHS ℂ e1_punctured :=
  boundary_diagonalVHS D.variation D.weight_one D.effective

example (D : MarkedDiagonalIntegralData W s) : (marked_diagonal_variation D).weight = 1 :=
  D.weight_one

/-- The diagonal covering parameter in the original smoothing coordinates.
Source: G34 v1.5, Lemma 8.2; `boundary_diagonalDisc_cover`. -/
def marked_diagonal_parameter (D : MarkedDiagonalIntegralData W s) (z : ℍ) : Fin 17 → ℂ :=
  fun j ↦ (D.radius : ℂ) * (boundary_cover 17 (fun _ ↦ z)).val j

example (D : MarkedDiagonalIntegralData W s) (j : Fin 17) :
    0 < (marked_diagonal_parameter D D.reference j).re := by
  change 0 < ((D.radius : ℂ) * (boundary_cover 17 (fun _ ↦ D.reference)).val j).re
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  exact mul_pos D.radius_pos (D.reference_pos j)

/-- The marked Prym endomorphism transported to the diagonal reference fibre.
Source: G34 v1.5, §2.1 and Lemma 3.3; `b60c_J`. -/
def marked_diagonal_operator (D : MarkedDiagonalIntegralData W s) :
    Module.End ℂ ((marked_diagonal_variation D).L.cFiber (e1_cover D.reference)) :=
  let b := boundary_cover 17 (fun _ ↦ D.reference)
  let P := markedPrintedGeometricPrymFamily.toPrymFamily.fiber
    (s ⟨_, D.chart_mem b D.reference_pos⟩)
  let e := D.compare b D.reference_pos
  e.symm.toLinearMap.baseChange ℂ ∘ₗ P.W.J.baseChange ℂ ∘ₗ e.toLinearMap.baseChange ℂ

example (D : MarkedDiagonalIntegralData W s) : marked_diagonal_operator D 0 = 0 :=
  map_zero _

end HodgeLean.Foundations.Program.G34Native
