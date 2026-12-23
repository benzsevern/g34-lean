module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedLeftFrameRangeProofs

/-! Implication from column membership and an invertible head to the retained
slit comparison for the marked Prym plane. -/

@[expose] public section

noncomputable section
open scoped BigOperators Matrix
open HodgeLean.Papers

namespace HodgeLean.Foundations.Program.G34Native

/-- Compare the extending left frame with the untwisted geometric plane on the same slit.
Source: G34 v1.5, Lemmas 8.1–8.3 and proof of Proposition 8.5. -/
theorem marked_left_frame_range_of_columns
    (W : TopologicalSpace.Opens (Fin 17 → ℂ))
    (s : marked_smoothing_domain W → PrintedCoverIndex)
    (a : ℂ)
    (mark : ∀ t, ((Fin 4 → ℂ) × (Fin 4 → ℂ)) ≃ₗ[ℂ]
      (Module.End.eigenspace
        ((markedPrintedGeometricPrymFamily.toPrymFamily.fiber (s t)).W.J.baseChange ℂ) a))
    (period : (Fin 17 → ℂ) → Fin (4 ^ 2) → ℂ)
    (ι : QuadraticAlgebra ℚ (-3) 0 →+* ℂ) (ε : ℤ) (c : Fin 17 → ℕ)
    (e : (Fin 4 ⊕ Fin 4 → ℂ) ≃ₗ[ℂ] ((Fin 4 → ℂ) × (Fin 4 → ℂ)))
    (frame : (Fin 17 → ℂ) → (Fin 4 → ℂ) →L[ℂ] ((Fin 4 → ℂ) × (Fin 4 → ℂ)))
    (hperiod : ∀ t : marked_smoothing_domain W,
      marked_smoothing_plane (s t) a (mark t) =
        (Matrix.toLin' (wtr_toMat 4 (period t))).graph)
    (hhead : ∀ t : marked_smoothing_domain W,
      IsUnit ((ContinuousLinearMap.fst ℂ (Fin 4 → ℂ) (Fin 4 → ℂ)).comp (frame t)))
    (hcols : ∀ (t : marked_smoothing_domain W) (j : Fin 4),
      frame t (Pi.single j 1) ∈ (marked_smoothing_plane (s t) a (mark t)).map
        (e.toLinearMap ∘ₗ marked_limit_untwist ι ε c t ∘ₗ
          (LinearEquiv.sumArrowLequivProdArrow (Fin 4) (Fin 4) ℂ ℂ).symm.toLinearMap)) :
    ∀ t : marked_smoothing_domain W,
      (marked_smoothing_plane (s t) a (mark t)).map
        (e.toLinearMap ∘ₗ marked_limit_untwist ι ε c t ∘ₗ
          (LinearEquiv.sumArrowLequivProdArrow (Fin 4) (Fin 4) ℂ ℂ).symm.toLinearMap) =
        LinearMap.range (frame t).toLinearMap :=
  marked_left_frame_range_of_columns_aux W s a mark period ι ε c e frame hperiod hhead hcols

example
    (W : TopologicalSpace.Opens (Fin 17 → ℂ))
    (s : marked_smoothing_domain W → PrintedCoverIndex)
    (a : ℂ)
    (mark : ∀ t, ((Fin 4 → ℂ) × (Fin 4 → ℂ)) ≃ₗ[ℂ]
      (Module.End.eigenspace
        ((markedPrintedGeometricPrymFamily.toPrymFamily.fiber (s t)).W.J.baseChange ℂ) a))
    (period : (Fin 17 → ℂ) → Fin (4 ^ 2) → ℂ)
    (ι : QuadraticAlgebra ℚ (-3) 0 →+* ℂ) (ε : ℤ) (c : Fin 17 → ℕ)
    (e : (Fin 4 ⊕ Fin 4 → ℂ) ≃ₗ[ℂ] ((Fin 4 → ℂ) × (Fin 4 → ℂ)))
    (frame : (Fin 17 → ℂ) → (Fin 4 → ℂ) →L[ℂ] ((Fin 4 → ℂ) × (Fin 4 → ℂ)))
    (hperiod : ∀ t : marked_smoothing_domain W,
      marked_smoothing_plane (s t) a (mark t) =
        (Matrix.toLin' (wtr_toMat 4 (period t))).graph)
    (hhead : ∀ t : marked_smoothing_domain W,
      IsUnit ((ContinuousLinearMap.fst ℂ (Fin 4 → ℂ) (Fin 4 → ℂ)).comp (frame t)))
    (hcols : ∀ (t : marked_smoothing_domain W) (j : Fin 4),
      frame t (Pi.single j 1) ∈ (marked_smoothing_plane (s t) a (mark t)).map
        (e.toLinearMap ∘ₗ marked_limit_untwist ι ε c t ∘ₗ
          (LinearEquiv.sumArrowLequivProdArrow (Fin 4) (Fin 4) ℂ ℂ).symm.toLinearMap)) :
    ∀ t : marked_smoothing_domain W,
      (marked_smoothing_plane (s t) a (mark t)).map
        (e.toLinearMap ∘ₗ marked_limit_untwist ι ε c t ∘ₗ
          (LinearEquiv.sumArrowLequivProdArrow (Fin 4) (Fin 4) ℂ ℂ).symm.toLinearMap) =
        LinearMap.range (frame t).toLinearMap :=
  marked_left_frame_range_of_columns W s a mark period ι ε c e frame hperiod hhead hcols

end HodgeLean.Foundations.Program.G34Native
