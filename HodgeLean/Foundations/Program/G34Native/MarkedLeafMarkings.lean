module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedLeafMarkingsProofs

/-! Implications from the marked Prym split class, the normalized common-reference marking, and the
comparison at the diagonal reference. The statements supply pointwise coordinates and their
reference comparison. Analyticity and the geometric comparison with printed monodromy are not proved
in this file. -/

@[expose] public section

noncomputable section
open Filter Topology Set
open scoped BigOperators Matrix TensorProduct UpperHalfPlane
open HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Adapters

namespace HodgeLean.Foundations.Program.G34Native

local notation "Base" => (Fin 17 → ℂ)
local notation "Block" => (Fin 4 → ℂ)
local notation "Ambient" => (Fin 4 ⊕ Fin 4 → ℂ)
local notation "Prym" => markedPrintedGeometricPrymFamily.toPrymFamily.fiber
local notation "Model" => (weil_period_fibre 3 1 (by norm_num))
local notation "root" => (2 * hp_embed g34b_ω + 1)

set_option maxHeartbeats 400000 in
/-- Choose a rational Weil marking from one reference period for every selected marked Prym.
Source: Landherr 1936, 245–248, via `weil_period_rational_marking` and the marked split class in `MarkedPeriodMarkingsChecks.lean`. -/
theorem marked_slit_common_rational_marking
    (W : TopologicalSpace.Opens Base) (s : marked_smoothing_domain W → PrintedCoverIndex)
    (υ : wtr_Domain 4) :
    ∃ e₀ : ∀ t, HQ (Model υ).X 1 ≃ₗ[ℚ] HQ (Prym (s t)).X 1,
      (∀ t x, e₀ t ((Model υ).W.J x) = (Prym (s t)).W.J (e₀ t x)) ∧
      (∀ t, exteriorPower.map 2 (e₀ t).toLinearMap
        (polarizationVec (torusCohomology_cupProductOf (Model υ).X) (Model υ).pol) =
        polarizationVec (torusCohomology_cupProductOf (Prym (s t)).X) (Prym (s t)).pol) :=
  marked_slit_common_rational_marking_aux W s υ

set_option maxHeartbeats 400000 in
example
    (W : TopologicalSpace.Opens Base) (s : marked_smoothing_domain W → PrintedCoverIndex)
    (υ : wtr_Domain 4) :
    ∃ e₀ : ∀ t, HQ (Model υ).X 1 ≃ₗ[ℚ] HQ (Prym (s t)).X 1,
      (∀ t x, e₀ t ((Model υ).W.J x) = (Prym (s t)).W.J (e₀ t x)) ∧
      (∀ t, exteriorPower.map 2 (e₀ t).toLinearMap
        (polarizationVec (torusCohomology_cupProductOf (Model υ).X) (Model υ).pol) =
        polarizationVec (torusCohomology_cupProductOf (Prym (s t)).X) (Prym (s t)).pol) :=
  marked_slit_common_rational_marking W s υ

set_option maxHeartbeats 400000 in
/-- Recover the left graph coordinates at the retained normalized period.
Source: van Geemen, LNM 1594, §§5.7–5.11, via `weil_normalized_eigenspace_graph_marking` and `marked_normalized_positive_slit_period`. -/
theorem marked_slit_normalized_graph_coordinates
    (W : TopologicalSpace.Opens Base) (s : marked_smoothing_domain W → PrintedCoverIndex)
    (υ : wtr_Domain 4)
    (e₀ : ∀ t, HQ (Model υ).X 1 ≃ₗ[ℚ] HQ (Prym (s t)).X 1)
    (hJ : ∀ t x, e₀ t ((Model υ).W.J x) = (Prym (s t)).W.J (e₀ t x))
    (hpol : ∀ t, exteriorPower.map 2 (e₀ t).toLinearMap
      (polarizationVec (torusCohomology_cupProductOf (Model υ).X) (Model υ).pol) =
      polarizationVec (torusCohomology_cupProductOf (Prym (s t)).X) (Prym (s t)).pol) :
    ∃ mark : ∀ t : marked_smoothing_domain W,
      (Block × Block) ≃ₗ[ℂ] Module.End.eigenspace ((Prym (s t)).W.J.baseChange ℂ) root,
      (∀ t v, (mark t v : ℂ ⊗[ℚ] HQ (Prym (s t)).X 1) =
        ((e₀ t).toLinearMap.baseChange ℂ ∘ₗ (weil_period_homologyEquiv 3 1 (by norm_num) υ).toLinearMap)
          ((∑ j, v.1 j • weil_period_eigen (weil_period_normalization 3 1) (-1) (Sum.inl j)) +
            ∑ j, v.2 j • weil_period_eigen (weil_period_normalization 3 1) (-1) (Sum.inr j))) ∧
      (∀ t, Module.finrank ℂ (marked_smoothing_plane (s t) root (mark t)) = 4) ∧
      (∀ t v, v ∈ marked_smoothing_plane (s t) root (mark t) → v ≠ 0 →
        ∑ j, Complex.normSq (v.2 j) < ∑ j, Complex.normSq (v.1 j)) ∧
      ∀ t : marked_smoothing_domain W, marked_smoothing_plane (s t) root (mark t) =
        (Matrix.toLin' (wtr_toMat 4
          ((marked_normalized_positive_slit_period W s υ e₀ hJ hpol).val t))).graph :=
  marked_slit_normalized_graph_coordinates_aux W s υ e₀ hJ hpol

set_option maxHeartbeats 400000 in
example
    (W : TopologicalSpace.Opens Base) (s : marked_smoothing_domain W → PrintedCoverIndex)
    (υ : wtr_Domain 4)
    (e₀ : ∀ t, HQ (Model υ).X 1 ≃ₗ[ℚ] HQ (Prym (s t)).X 1)
    (hJ : ∀ t x, e₀ t ((Model υ).W.J x) = (Prym (s t)).W.J (e₀ t x))
    (hpol : ∀ t, exteriorPower.map 2 (e₀ t).toLinearMap
      (polarizationVec (torusCohomology_cupProductOf (Model υ).X) (Model υ).pol) =
      polarizationVec (torusCohomology_cupProductOf (Prym (s t)).X) (Prym (s t)).pol) :
    ∃ mark : ∀ t : marked_smoothing_domain W,
      (Block × Block) ≃ₗ[ℂ] Module.End.eigenspace ((Prym (s t)).W.J.baseChange ℂ) root,
      (∀ t v, (mark t v : ℂ ⊗[ℚ] HQ (Prym (s t)).X 1) =
        ((e₀ t).toLinearMap.baseChange ℂ ∘ₗ (weil_period_homologyEquiv 3 1 (by norm_num) υ).toLinearMap)
          ((∑ j, v.1 j • weil_period_eigen (weil_period_normalization 3 1) (-1) (Sum.inl j)) +
            ∑ j, v.2 j • weil_period_eigen (weil_period_normalization 3 1) (-1) (Sum.inr j))) ∧
      (∀ t, Module.finrank ℂ (marked_smoothing_plane (s t) root (mark t)) = 4) ∧
      (∀ t v, v ∈ marked_smoothing_plane (s t) root (mark t) → v ≠ 0 →
        ∑ j, Complex.normSq (v.2 j) < ∑ j, Complex.normSq (v.1 j)) ∧
      ∀ t : marked_smoothing_domain W, marked_smoothing_plane (s t) root (mark t) =
        (Matrix.toLin' (wtr_toMat 4
          ((marked_normalized_positive_slit_period W s υ e₀ hJ hpol).val t))).graph :=
  marked_slit_normalized_graph_coordinates W s υ e₀ hJ hpol

set_option maxHeartbeats 400000 in
/-- Transport the two signed model eigenbases to the same diagonal VHS reference.
Source: G34 v1.5, §2.1 and Lemma 3.3, via `marked_diagonal_operator` and `weil_period_omegaC_eigen`. -/
theorem marked_diagonal_reference_eigenmarkings
    (W : TopologicalSpace.Opens Base) (s : marked_smoothing_domain W → PrintedCoverIndex)
    (υ : wtr_Domain 4)
    (e₀ : ∀ t, HQ (Model υ).X 1 ≃ₗ[ℚ] HQ (Prym (s t)).X 1)
    (hJ : ∀ t x, e₀ t ((Model υ).W.J x) = (Prym (s t)).W.J (e₀ t x))
    (hpol : ∀ t, exteriorPower.map 2 (e₀ t).toLinearMap
      (polarizationVec (torusCohomology_cupProductOf (Model υ).X) (Model υ).pol) =
      polarizationVec (torusCohomology_cupProductOf (Prym (s t)).X) (Prym (s t)).pol)
    (D : MarkedDiagonalIntegralData W s) :
    let b := boundary_cover 17 (fun _ ↦ D.reference)
    let t : marked_smoothing_domain W := ⟨_, D.chart_mem b D.reference_pos⟩
    let g := ((e₀ t).toLinearMap.baseChange ℂ ∘ₗ (weil_period_homologyEquiv 3 1 (by norm_num) υ).toLinearMap)
    ∃ (i : Ambient ≃ₗ[ℂ] (marked_diagonal_operator D).eigenspace
        (hp_embed QuadraticAlgebra.omega))
      (rightMark : Ambient ≃ₗ[ℂ] (marked_diagonal_operator D).eigenspace
        (-hp_embed QuadraticAlgebra.omega)),
      (∀ v, (D.compare b D.reference_pos).toLinearMap.baseChange ℂ (i v).val =
        g (∑ j, v j • weil_period_eigen (weil_period_normalization 3 1) (-1) j)) ∧
      (∀ v, (D.compare b D.reference_pos).toLinearMap.baseChange ℂ (rightMark v).val =
        g (∑ j, v j • weil_period_eigen (weil_period_normalization 3 1) 1 j)) :=
  marked_diagonal_reference_eigenmarkings_aux W s υ e₀ hJ hpol D

set_option maxHeartbeats 400000 in
example
    (W : TopologicalSpace.Opens Base) (s : marked_smoothing_domain W → PrintedCoverIndex)
    (υ : wtr_Domain 4)
    (e₀ : ∀ t, HQ (Model υ).X 1 ≃ₗ[ℚ] HQ (Prym (s t)).X 1)
    (hJ : ∀ t x, e₀ t ((Model υ).W.J x) = (Prym (s t)).W.J (e₀ t x))
    (hpol : ∀ t, exteriorPower.map 2 (e₀ t).toLinearMap
      (polarizationVec (torusCohomology_cupProductOf (Model υ).X) (Model υ).pol) =
      polarizationVec (torusCohomology_cupProductOf (Prym (s t)).X) (Prym (s t)).pol)
    (D : MarkedDiagonalIntegralData W s) :
    let b := boundary_cover 17 (fun _ ↦ D.reference)
    let t : marked_smoothing_domain W := ⟨_, D.chart_mem b D.reference_pos⟩
    let g := ((e₀ t).toLinearMap.baseChange ℂ ∘ₗ (weil_period_homologyEquiv 3 1 (by norm_num) υ).toLinearMap)
    ∃ (i : Ambient ≃ₗ[ℂ] (marked_diagonal_operator D).eigenspace
        (hp_embed QuadraticAlgebra.omega))
      (rightMark : Ambient ≃ₗ[ℂ] (marked_diagonal_operator D).eigenspace
        (-hp_embed QuadraticAlgebra.omega)),
      (∀ v, (D.compare b D.reference_pos).toLinearMap.baseChange ℂ (i v).val =
        g (∑ j, v j • weil_period_eigen (weil_period_normalization 3 1) (-1) j)) ∧
      (∀ v, (D.compare b D.reference_pos).toLinearMap.baseChange ℂ (rightMark v).val =
        g (∑ j, v j • weil_period_eigen (weil_period_normalization 3 1) 1 j)) :=
  marked_diagonal_reference_eigenmarkings W s υ e₀ hJ hpol D

end HodgeLean.Foundations.Program.G34Native
