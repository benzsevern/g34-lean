module

public import HodgeLean.Foundations.Program.G34Native.MarkedSlitFrameProofs

/-! Implication from an analytic normalized graph to slit and limit frame data,
and from the marked graph comparison to its inverse range formulation.
The full diagonal filter has a slit obstruction. -/

@[expose] public section

noncomputable section
open Filter
open scoped Matrix UpperHalfPlane
open HodgeLean.Papers

namespace HodgeLean.Foundations.Program.G34Native

/-- Construct the analytic block columns and continuous ambient frame in one fixed splitting.
Source: Griffiths–Harris, Principles of Algebraic Geometry, Ch. 1, §5; `boundary_periodSplit_frame`. -/
theorem boundary_normalized_period_frame_data
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {n : ℕ}
    (W : Set E) (Ψ : E → Fin (n ^ 2) → ℂ)
    (e : (Fin n ⊕ Fin n → ℂ) ≃L[ℂ] ((Fin n → ℂ) × (Fin n → ℂ)))
    (hΨ : AnalyticOnNhd ℂ Ψ W) :
    let t := fun u ↦ e.symm.toContinuousLinearMap.comp
      (boundary_graphInclusion (boundary_periodHomEquiv n (Ψ u)))
    (∀ j : Fin n, AnalyticOnNhd ℂ
      (fun u ↦ ((Matrix.toLin' (1 : Matrix (Fin n) (Fin n) ℂ)).prod
        (Matrix.toLin' (wtr_toMat n (Ψ u)))) (Pi.single j 1)) W) ∧
    ContinuousOn t W ∧
    (∀ u ∈ W, IsUnit (((ContinuousLinearMap.fst ℂ (Fin n → ℂ) (Fin n → ℂ)).comp
      e.toContinuousLinearMap).comp (t u))) ∧
    ∀ u ∈ W, LinearMap.range (t u).toLinearMap =
      (Matrix.toLin' (wtr_toMat n (Ψ u))).graph.comap e.toLinearEquiv.toLinearMap :=
  boundary_normalized_period_frame_data_aux W Ψ e hΨ

example
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {n : ℕ}
    (W : Set E) (Ψ : E → Fin (n ^ 2) → ℂ)
    (e : (Fin n ⊕ Fin n → ℂ) ≃L[ℂ] ((Fin n → ℂ) × (Fin n → ℂ)))
    (hΨ : AnalyticOnNhd ℂ Ψ W) :
    let t := fun u ↦ e.symm.toContinuousLinearMap.comp
      (boundary_graphInclusion (boundary_periodHomEquiv n (Ψ u)))
    (∀ j : Fin n, AnalyticOnNhd ℂ
      (fun u ↦ ((Matrix.toLin' (1 : Matrix (Fin n) (Fin n) ℂ)).prod
        (Matrix.toLin' (wtr_toMat n (Ψ u)))) (Pi.single j 1)) W) ∧
    ContinuousOn t W ∧
    (∀ u ∈ W, IsUnit (((ContinuousLinearMap.fst ℂ (Fin n → ℂ) (Fin n → ℂ)).comp
      e.toContinuousLinearMap).comp (t u))) ∧
    ∀ u ∈ W, LinearMap.range (t u).toLinearMap =
      (Matrix.toLin' (wtr_toMat n (Ψ u))).graph.comap e.toLinearEquiv.toLinearMap :=
  boundary_normalized_period_frame_data W Ψ e hΨ

/-- Express the normalized slit graph as the inverse comparison for the actual marked Prym plane.
Source: G34 v1.5, Lemmas 8.1–8.2 and proof of Proposition 8.5; `boundary_standardPeriodFrame_range`. -/
theorem marked_slit_inverse_range_of_graph
    (W : TopologicalSpace.Opens (Fin 17 → ℂ))
    (s : marked_smoothing_domain W → PrintedCoverIndex)
    (a : ℂ)
    (mark : ∀ t, ((Fin 4 → ℂ) × (Fin 4 → ℂ)) ≃ₗ[ℂ]
      (Module.End.eigenspace
        ((markedPrintedGeometricPrymFamily.toPrymFamily.fiber (s t)).W.J.baseChange ℂ) a))
    (period Ψ : (Fin 17 → ℂ) → Fin (4 ^ 2) → ℂ)
    (ι : QuadraticAlgebra ℚ (-3) 0 →+* ℂ) (ε : ℤ) (c : Fin 17 → ℕ)
    (e : (Fin 4 ⊕ Fin 4 → ℂ) ≃ₗ[ℂ] ((Fin 4 → ℂ) × (Fin 4 → ℂ)))
    (hperiod : ∀ t : marked_smoothing_domain W,
      marked_smoothing_plane (s t) a (mark t) =
        (Matrix.toLin' (wtr_toMat 4 (period t))).graph)
    (hgraph : ∀ t : marked_smoothing_domain W,
      (boundary_periodPlane (period t)).map (marked_limit_untwist ι ε c t) =
        (Matrix.toLin' (wtr_toMat 4 (Ψ t))).graph.comap e.toLinearMap) :
    ∀ t : marked_smoothing_domain W,
      (marked_smoothing_plane (s t) a (mark t)).map
        (e.toLinearMap ∘ₗ marked_limit_untwist ι ε c t ∘ₗ
          (LinearEquiv.sumArrowLequivProdArrow (Fin 4) (Fin 4) ℂ ℂ).symm.toLinearMap) =
        LinearMap.range ((Matrix.toLin' (1 : Matrix (Fin 4) (Fin 4) ℂ)).prod
          (Matrix.toLin' (wtr_toMat 4 (Ψ t)))) :=
  marked_slit_inverse_range_of_graph_aux W s a mark period Ψ ι ε c e hperiod hgraph

example
    (W : TopologicalSpace.Opens (Fin 17 → ℂ))
    (s : marked_smoothing_domain W → PrintedCoverIndex)
    (a : ℂ)
    (mark : ∀ t, ((Fin 4 → ℂ) × (Fin 4 → ℂ)) ≃ₗ[ℂ]
      (Module.End.eigenspace
        ((markedPrintedGeometricPrymFamily.toPrymFamily.fiber (s t)).W.J.baseChange ℂ) a))
    (period Ψ : (Fin 17 → ℂ) → Fin (4 ^ 2) → ℂ)
    (ι : QuadraticAlgebra ℚ (-3) 0 →+* ℂ) (ε : ℤ) (c : Fin 17 → ℕ)
    (e : (Fin 4 ⊕ Fin 4 → ℂ) ≃ₗ[ℂ] ((Fin 4 → ℂ) × (Fin 4 → ℂ)))
    (hperiod : ∀ t : marked_smoothing_domain W,
      marked_smoothing_plane (s t) a (mark t) =
        (Matrix.toLin' (wtr_toMat 4 (period t))).graph)
    (hgraph : ∀ t : marked_smoothing_domain W,
      (boundary_periodPlane (period t)).map (marked_limit_untwist ι ε c t) =
        (Matrix.toLin' (wtr_toMat 4 (Ψ t))).graph.comap e.toLinearMap) :
    ∀ t : marked_smoothing_domain W,
      (marked_smoothing_plane (s t) a (mark t)).map
        (e.toLinearMap ∘ₗ marked_limit_untwist ι ε c t ∘ₗ
          (LinearEquiv.sumArrowLequivProdArrow (Fin 4) (Fin 4) ℂ ℂ).symm.toLinearMap) =
        LinearMap.range ((Matrix.toLin' (1 : Matrix (Fin 4) (Fin 4) ℂ)).prod
          (Matrix.toLin' (wtr_toMat 4 (Ψ t)))) :=
  marked_slit_inverse_range_of_graph W s a mark period Ψ ι ε c e hperiod hgraph

/-- The half-integer real-part ray prevents eventual positive slit membership on the full filter.
Source: `marked_diagonal_parameter`, `boundary_cover`, and `boundary_positiveSlit`. -/
theorem marked_diagonal_not_eventually_positive_slit
    {W : TopologicalSpace.Opens (Fin 17 → ℂ)}
    {s : marked_smoothing_domain W → PrintedCoverIndex}
    (D : MarkedDiagonalIntegralData W s) :
    ¬ (∀ᶠ z in UpperHalfPlane.atImInfty,
      marked_diagonal_parameter D z ∈ (boundary_positiveSlit 17 : Set (Fin 17 → ℂ))) :=
  marked_diagonal_not_eventually_positive_slit_aux D

example
    {W : TopologicalSpace.Opens (Fin 17 → ℂ)}
    {s : marked_smoothing_domain W → PrintedCoverIndex}
    (D : MarkedDiagonalIntegralData W s) :
    ¬ (∀ᶠ z in UpperHalfPlane.atImInfty,
      marked_diagonal_parameter D z ∈ (boundary_positiveSlit 17 : Set (Fin 17 → ℂ))) :=
  marked_diagonal_not_eventually_positive_slit D


end HodgeLean.Foundations.Program.G34Native
