module

public import HodgeLean.Foundations.Program.BoundaryPeriod.BoundaryLocalPeriodAndEigenTransportProofs

/-! Implications from a transverse analytic frame to local bounded period
coordinates, and from flatness to eigenspace transport.
The matching geometric frames are inputs of the marked application. -/

@[expose] public section

noncomputable section
open HodgeLean.Papers
open scoped BigOperators Matrix UpperHalfPlane TensorProduct
namespace HodgeLean.Foundations.Program

/-- A frame with invertible head at the center gives a bounded analytic
period coordinate on a smaller open neighborhood, retaining the literal range.
Source: Griffiths–Harris, Principles of Algebraic Geometry, Ch. 1, §5;
`boundary_frameGraph_analytic` and `boundary_frame_normalization_range`. -/
theorem boundary_local_bounded_period_of_frame
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {n : ℕ}
    (a : E) (W : TopologicalSpace.Opens E) (ha : a ∈ W)
    (frame : E → (Fin n → ℂ) →L[ℂ] ((Fin n → ℂ) × (Fin n → ℂ)))
    (hframe : AnalyticOnNhd ℂ frame W)
    (hunit : IsUnit ((ContinuousLinearMap.fst ℂ (Fin n → ℂ) (Fin n → ℂ)).comp (frame a))) :
    ∃ U : TopologicalSpace.Opens E, a ∈ U ∧ U ≤ W ∧
      ∃ (ψ : E → Fin (n ^ 2) → ℂ) (C : ℝ),
        AnalyticOnNhd ℂ ψ U ∧ (∀ t ∈ U, ‖ψ t‖ ≤ C) ∧
        ∀ t ∈ U, LinearMap.range (frame t).toLinearMap =
          (Matrix.toLin' (wtr_toMat n (ψ t))).graph :=
  boundary_local_bounded_period_of_frame_aux a W ha frame hframe hunit

example
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {n : ℕ}
    (a : E) (W : TopologicalSpace.Opens E) (ha : a ∈ W)
    (frame : E → (Fin n → ℂ) →L[ℂ] ((Fin n → ℂ) × (Fin n → ℂ)))
    (hframe : AnalyticOnNhd ℂ frame W)
    (hunit : IsUnit ((ContinuousLinearMap.fst ℂ (Fin n → ℂ) (Fin n → ℂ)).comp (frame a))) :
    ∃ U : TopologicalSpace.Opens E, a ∈ U ∧ U ≤ W ∧
      ∃ (ψ : E → Fin (n ^ 2) → ℂ) (C : ℝ),
        AnalyticOnNhd ℂ ψ U ∧ (∀ t ∈ U, ‖ψ t‖ ≤ C) ∧
        ∀ t ∈ U, LinearMap.range (frame t).toLinearMap =
          (Matrix.toLin' (wtr_toMat n (ψ t))).graph :=
  boundary_local_bounded_period_of_frame a W ha frame hframe hunit

/-- The simultaneous untwist sends each lifted eigenspace intersection
to the corresponding intersection in the untwisted filtration.
Source: Schmid, Invent. Math. 22 (1973), equations (4.9)–(4.12);
`boundary_untwisted_stable_of_flat`, `boundary_actual_monodromy_commute`,
and `e1_monodromyLog_isNilpotent`. -/
theorem boundary_untwisted_inf_eigenspace_of_flat
    {n : ℕ} (V : d1_PolarizedVHS (Fin n → ℂ) (boundary_punctured n))
    (J : ∀ b, Module.End ℚ (V.L.fiber b))
    (hJ : ∀ {b d} (γ : Path.Homotopic.Quotient b d) (x : V.L.fiber b),
      V.L.transport γ (J b x) = J d (V.L.transport γ x))
    (p : ℤ) (z₀ z : Fin n → ℍ) (a : ℂ) :
    boundary_untwisted V z₀ z p ⊓ Module.End.eigenspace ((J (boundary_cover n z₀)).baseChange ℂ) a =
      (boundary_lifted V z₀ z p ⊓ Module.End.eigenspace ((J (boundary_cover n z₀)).baseChange ℂ) a).map
        (e1_expNil (∑ j, (z j : ℂ) •
          (e1_monodromyLog (boundary_monodromy V z₀ j).toLinearMap).baseChange ℂ)) :=
  boundary_untwisted_inf_eigenspace_of_flat_aux V J hJ p z₀ z a

example
    {n : ℕ} (V : d1_PolarizedVHS (Fin n → ℂ) (boundary_punctured n))
    (J : ∀ b, Module.End ℚ (V.L.fiber b))
    (hJ : ∀ {b d} (γ : Path.Homotopic.Quotient b d) (x : V.L.fiber b),
      V.L.transport γ (J b x) = J d (V.L.transport γ x))
    (p : ℤ) (z₀ z : Fin n → ℍ) (a : ℂ) :
    boundary_untwisted V z₀ z p ⊓ Module.End.eigenspace ((J (boundary_cover n z₀)).baseChange ℂ) a =
      (boundary_lifted V z₀ z p ⊓ Module.End.eigenspace ((J (boundary_cover n z₀)).baseChange ℂ) a).map
        (e1_expNil (∑ j, (z j : ℂ) •
          (e1_monodromyLog (boundary_monodromy V z₀ j).toLinearMap).baseChange ℂ)) :=
  boundary_untwisted_inf_eigenspace_of_flat V J hJ p z₀ z a

end HodgeLean.Foundations.Program
