module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedRootLimitTransportProofs

/-! Implications from the chosen reference eigenmarkings and rational polarization
comparisons to the two reference transports. -/

@[expose] public section

noncomputable section
open HodgeBlocks HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Adapters
open scoped TensorProduct BigOperators

namespace HodgeLean.Foundations.Program.G34Native.MarkedRootLimitProjectorsProofs

local notation "Base" => (Fin 17 → ℂ)

/-- Carry the VHS Hermitian value to the printed Prym reference.
Source: `MarkedDiagonalIntegralData.compare_polarization` and `e1bor_baseChange_isometry`. -/
theorem referenceVhsHermitian
    {W : TopologicalSpace.Opens Base} {s : marked_smoothing_domain W → PrintedCoverIndex}
    (D : MarkedDiagonalIntegralData W s)
    (v : D.variation.L.cFiber (boundary_cover 17 (fun _ ↦ D.reference))) :
    let b := boundary_cover 17 (fun _ ↦ D.reference)
    let t : marked_smoothing_domain W := ⟨_, D.chart_mem b D.reference_pos⟩
    let c := (D.compare b D.reference_pos).toLinearMap
    let family := markedPrintedGeometricPrymFamily.toPrymFamily
    let P := family.fiber (s t)
    let QP := polarizationForm (torusCohomology_cupProductOf P.X) (family.nondegenerate (s t))
    let y := c.baseChange ℂ v
    Complex.I * (D.variation.Q b).baseChange ℂ v (sigmaQ _ v) =
      Complex.I * QP.baseChange ℂ y (sigmaQ _ y) :=
  referenceVhsHermitian_aux D v

example
    {W : TopologicalSpace.Opens Base} {s : marked_smoothing_domain W → PrintedCoverIndex}
    (D : MarkedDiagonalIntegralData W s)
    (v : D.variation.L.cFiber (boundary_cover 17 (fun _ ↦ D.reference))) :
    let b := boundary_cover 17 (fun _ ↦ D.reference)
    let t : marked_smoothing_domain W := ⟨_, D.chart_mem b D.reference_pos⟩
    let c := (D.compare b D.reference_pos).toLinearMap
    let family := markedPrintedGeometricPrymFamily.toPrymFamily
    let P := family.fiber (s t)
    let QP := polarizationForm (torusCohomology_cupProductOf P.X) (family.nondegenerate (s t))
    let y := c.baseChange ℂ v
    Complex.I * (D.variation.Q b).baseChange ℂ v (sigmaQ _ v) =
      Complex.I * QP.baseChange ℂ y (sigmaQ _ y) :=
  referenceVhsHermitian D v

/-- Carry the printed Prym Hermitian value to the normalized lattice.
Source: `weil_complex_polarization_isometry`, `weil_period_marking_form`, and `weil_period_marking_conj`. -/
theorem referenceModelHermitian
    {W : TopologicalSpace.Opens Base} {s : marked_smoothing_domain W → PrintedCoverIndex}
    (D : MarkedDiagonalIntegralData W s)
    (x : ℂ ⊗[ℤ] weil_period_Lattice (Fin 4 ⊕ Fin 4)) :
    let b := boundary_cover 17 (fun _ ↦ D.reference)
    let υ : wtr_Domain 4 := ⟨0, wtr_zero_mem 4⟩
    let h := marked_slit_common_rational_marking W s υ
    let t : marked_smoothing_domain W := ⟨_, D.chart_mem b D.reference_pos⟩
    let e := (h.choose t).toLinearMap
    let m := weil_period_homologyEquiv 3 1 (by norm_num) υ
    let family := markedPrintedGeometricPrymFamily.toPrymFamily
    let P := family.fiber (s t)
    let QP := polarizationForm (torusCohomology_cupProductOf P.X) (family.nondegenerate (s t))
    let y := e.baseChange ℂ (m x)
    Complex.I * QP.baseChange ℂ y (sigmaQ _ y) =
      Complex.I * (weil_period_E (weil_period_diag 3 1)).baseChange ℂ x (b2_conj _ x) :=
  referenceModelHermitian_aux D x

example
    {W : TopologicalSpace.Opens Base} {s : marked_smoothing_domain W → PrintedCoverIndex}
    (D : MarkedDiagonalIntegralData W s)
    (x : ℂ ⊗[ℤ] weil_period_Lattice (Fin 4 ⊕ Fin 4)) :
    let b := boundary_cover 17 (fun _ ↦ D.reference)
    let υ : wtr_Domain 4 := ⟨0, wtr_zero_mem 4⟩
    let h := marked_slit_common_rational_marking W s υ
    let t : marked_smoothing_domain W := ⟨_, D.chart_mem b D.reference_pos⟩
    let e := (h.choose t).toLinearMap
    let m := weil_period_homologyEquiv 3 1 (by norm_num) υ
    let family := markedPrintedGeometricPrymFamily.toPrymFamily
    let P := family.fiber (s t)
    let QP := polarizationForm (torusCohomology_cupProductOf P.X) (family.nondegenerate (s t))
    let y := e.baseChange ℂ (m x)
    Complex.I * QP.baseChange ℂ y (sigmaQ _ y) =
      Complex.I * (weil_period_E (weil_period_diag 3 1)).baseChange ℂ x (b2_conj _ x) :=
  referenceModelHermitian D x

end HodgeLean.Foundations.Program.G34Native.MarkedRootLimitProjectorsProofs
