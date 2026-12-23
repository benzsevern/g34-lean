module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedRootLimitProjectorsDefs
public import HodgeLean.Foundations.Program.G34Native.MarkedRootPeriodsDefs
public import HodgeLean.Foundations.Program.WeilPeriod.WeilRationalTransport
public import HodgeLean.Foundations.Program.WeilPeriod.WeilPeriodMarkings

@[expose] public section

noncomputable section
open HodgeBlocks HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Adapters
open scoped TensorProduct BigOperators

namespace HodgeLean.Foundations.Program.G34Native.MarkedRootLimitProjectorsProofs

local notation "Base" => (Fin 17 → ℂ)

/-- Carry the VHS Hermitian value to the printed Prym reference.
Source: `MarkedDiagonalIntegralData.compare_polarization` and `e1bor_baseChange_isometry`. -/
theorem referenceVhsHermitian_aux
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
      Complex.I * QP.baseChange ℂ y (sigmaQ _ y) := by
  intro b t c family P QP y
  have hQ (a z : D.variation.L.fiber b) : QP (c a) (c z) = D.variation.Q b a z :=
    (D.compare_polarization b D.reference_pos a z).symm
  have hform : QP.baseChange ℂ y (c.baseChange ℂ (sigmaQ _ v)) =
      (D.variation.Q b).baseChange ℂ v (sigmaQ _ v) :=
    e1bor_baseChange_isometry c hQ v (sigmaQ _ v)
  rw [e1bor_baseChange_sigma c v] at hform
  exact congrArg (Complex.I * ·) hform.symm

/-- Carry the printed Prym Hermitian value to the normalized lattice.
Source: `weil_complex_polarization_isometry`, `weil_period_marking_form`, and `weil_period_marking_conj`. -/
theorem referenceModelHermitian_aux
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
      Complex.I * (weil_period_E (weil_period_diag 3 1)).baseChange ℂ x (b2_conj _ x) := by
  intro b υ h t e m family P QP y
  let M := weil_period_fibre 3 1 (by norm_num) υ
  let QM := polarizationForm (torusCohomology_cupProductOf M.X)
    (weil_period_polarized 3 1 (by norm_num) υ).nondegenerate
  have hform : QP.baseChange ℂ y (e.baseChange ℂ (m (b2_conj _ x))) =
      QM.baseChange ℂ (m x) (m (b2_conj _ x)) :=
    weil_complex_polarization_isometry M P (weil_period_polarized 3 1 (by norm_num) υ)
      (g34h_fiber_polarized family (s t)) (h.choose t) (h.choose_spec.2 t) _ _
  have hm : m (b2_conj _ x) = sigmaQ _ (m x) :=
    weil_period_marking_conj 3 1 (by norm_num) υ x
  have hconj : e.baseChange ℂ (m (b2_conj _ x)) = sigmaQ _ y := by
    rw [hm, e1bor_baseChange_sigma]
  rw [hconj] at hform
  have hmodel : QM.baseChange ℂ (m x) (m (b2_conj _ x)) =
      (weil_period_E (weil_period_diag 3 1)).baseChange ℂ x (b2_conj _ x) :=
    weil_period_marking_form 3 1 (by norm_num) υ x (b2_conj _ x)
  exact congrArg (Complex.I * ·) (hform.trans hmodel)

#print axioms referenceVhsHermitian_aux
#print axioms referenceModelHermitian_aux

end HodgeLean.Foundations.Program.G34Native.MarkedRootLimitProjectorsProofs
