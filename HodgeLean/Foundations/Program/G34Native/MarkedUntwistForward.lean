module

public import HodgeLean.Foundations.Program.G34Native.MarkedUntwistForwardProofs

/-! Implication from the inverse range comparison to the forward range comparison on the marked slit.
-/

@[expose] public section

noncomputable section
open scoped BigOperators Matrix
open HodgeLean.Papers

namespace HodgeLean.Foundations.Program.G34Native

/-- Invert the printed logarithmic comparison in the same smoothing marking and fixed charts.
Source: G34 v1.5, Lemmas 8.1–8.2 and proof of Proposition 8.5; `g34b_h1`. -/
theorem marked_smoothing_forward_of_inverse_range
    (W : TopologicalSpace.Opens (Fin 17 → ℂ))
    (s : marked_smoothing_domain W → PrintedCoverIndex)
    (eigenvalue : ℂ)
    (mark : ∀ t, ((Fin 4 → ℂ) × (Fin 4 → ℂ)) ≃ₗ[ℂ]
      (Module.End.eigenspace
        ((markedPrintedGeometricPrymFamily.toPrymFamily.fiber (s t)).W.J.baseChange ℂ) eigenvalue))
    (ι : QuadraticAlgebra ℚ (-3) 0 →+* ℂ) (ε : ℤ) (c : Fin 17 → ℕ)
    (chartCoords : (Fin 4 ⊕ Fin 4 → ℂ) ≃ₗ[ℂ] ((Fin 4 → ℂ) × (Fin 4 → ℂ)))
    (head tail : (Fin 17 → ℂ) → Matrix (Fin 4) (Fin 4) ℂ)
    (hback : ∀ t : marked_smoothing_domain W,
      (marked_smoothing_plane (s t) eigenvalue (mark t)).map
        (chartCoords.toLinearMap ∘ₗ marked_limit_untwist ι ε c t ∘ₗ
          (LinearEquiv.sumArrowLequivProdArrow (Fin 4) (Fin 4) ℂ ℂ).symm.toLinearMap) =
        LinearMap.range ((Matrix.toLin' (head t)).prod (Matrix.toLin' (tail t)))) :
    ∀ t : marked_smoothing_domain W,
      (LinearMap.range ((Matrix.toLin' (head t)).prod (Matrix.toLin' (tail t)))).map
        ((LinearEquiv.sumArrowLequivProdArrow (Fin 4) (Fin 4) ℂ ℂ).toLinearMap ∘ₗ
          (LinearMap.id + Matrix.toLin'
            (∑ j, (Complex.log (t.val j) / (2 * Real.pi * Complex.I)) • g34b_Mlog ι ε c j)) ∘ₗ
          chartCoords.symm.toLinearMap) =
        marked_smoothing_plane (s t) eigenvalue (mark t) :=
  marked_smoothing_forward_of_inverse_range_aux W s eigenvalue mark ι ε c chartCoords head tail hback

example
    (W : TopologicalSpace.Opens (Fin 17 → ℂ))
    (s : marked_smoothing_domain W → PrintedCoverIndex)
    (eigenvalue : ℂ)
    (mark : ∀ t, ((Fin 4 → ℂ) × (Fin 4 → ℂ)) ≃ₗ[ℂ]
      (Module.End.eigenspace
        ((markedPrintedGeometricPrymFamily.toPrymFamily.fiber (s t)).W.J.baseChange ℂ) eigenvalue))
    (ι : QuadraticAlgebra ℚ (-3) 0 →+* ℂ) (ε : ℤ) (c : Fin 17 → ℕ)
    (chartCoords : (Fin 4 ⊕ Fin 4 → ℂ) ≃ₗ[ℂ] ((Fin 4 → ℂ) × (Fin 4 → ℂ)))
    (head tail : (Fin 17 → ℂ) → Matrix (Fin 4) (Fin 4) ℂ)
    (hback : ∀ t : marked_smoothing_domain W,
      (marked_smoothing_plane (s t) eigenvalue (mark t)).map
        (chartCoords.toLinearMap ∘ₗ marked_limit_untwist ι ε c t ∘ₗ
          (LinearEquiv.sumArrowLequivProdArrow (Fin 4) (Fin 4) ℂ ℂ).symm.toLinearMap) =
        LinearMap.range ((Matrix.toLin' (head t)).prod (Matrix.toLin' (tail t)))) :
    ∀ t : marked_smoothing_domain W,
      (LinearMap.range ((Matrix.toLin' (head t)).prod (Matrix.toLin' (tail t)))).map
        ((LinearEquiv.sumArrowLequivProdArrow (Fin 4) (Fin 4) ℂ ℂ).toLinearMap ∘ₗ
          (LinearMap.id + Matrix.toLin'
            (∑ j, (Complex.log (t.val j) / (2 * Real.pi * Complex.I)) • g34b_Mlog ι ε c j)) ∘ₗ
          chartCoords.symm.toLinearMap) =
        marked_smoothing_plane (s t) eigenvalue (mark t) :=
  marked_smoothing_forward_of_inverse_range W s eigenvalue mark ι ε c chartCoords head tail hback

end HodgeLean.Foundations.Program.G34Native
