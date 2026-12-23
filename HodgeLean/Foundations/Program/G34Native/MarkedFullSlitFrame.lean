module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedFullSlitFrameProofs

/-! Implication from full-slit spanning analytic columns, stability, and retained heads
to the split equality on the marked smoothing domain. -/

@[expose] public section

noncomputable section
open HodgeLean.Papers
open scoped UpperHalfPlane TensorProduct

namespace HodgeLean.Foundations.Program.G34Native.MarkedFullSlitFrame

/-- The two projected reductions span the common plane at every slit point.
Source: `boundary_common_extension_aux`, `boundary_cover_principalLift`,
`submodule_eq_sup_inf_eigenspaces_of_quadratic`, and `boundary_reduceFrameAt`. -/
theorem split_of_common_columns
    {W : TopologicalSpace.Opens (Fin 17 → ℂ)}
    {s : marked_smoothing_domain W → PrintedCoverIndex}
    (D : MarkedDiagonalIntegralData W s) (hcols : HasColumns D)
    (hscale : ∀ t : marked_smoothing_domain W, pullback D t.val ∈ boundary_punctured 17)
    (hne : hp_embed QuadraticAlgebra.omega ≠ -hp_embed QuadraticAlgebra.omega)
    (hstable : ∀ (t : marked_smoothing_domain W) x, x ∈ plane D t.val (hscale t) →
      marked_diagonal_operator D x ∈ plane D t.val (hscale t))
    (hs : ∀ left, Function.Surjective (head (projected D hcols left 0)))
    (hrank : ∀ (t : marked_smoothing_domain W) left,
      Module.finrank ℂ (LinearMap.range (projected D hcols left t.val).toLinearMap) ≤ 4)
    (hunit : ∀ (t : marked_smoothing_domain W) left,
      IsUnit (head (boundary_reduceFrameAt 0 (projected D hcols left) (hs left) t.val))) :
    let frame := fun left ↦ boundary_reduceFrameAt 0 (projected D hcols left) (hs left)
    ∀ t : marked_smoothing_domain W, plane D t.val (hscale t) =
      (LinearMap.range (frame true t.val).toLinearMap).map (embed D true) ⊔
      (LinearMap.range (frame false t.val).toLinearMap).map (embed D false) :=
  split_of_common_columns_aux D hcols hscale hne hstable hs hrank hunit

example
    {W : TopologicalSpace.Opens (Fin 17 → ℂ)}
    {s : marked_smoothing_domain W → PrintedCoverIndex}
    (D : MarkedDiagonalIntegralData W s) (hcols : HasColumns D)
    (hscale : ∀ t : marked_smoothing_domain W, pullback D t.val ∈ boundary_punctured 17)
    (hne : hp_embed QuadraticAlgebra.omega ≠ -hp_embed QuadraticAlgebra.omega)
    (hstable : ∀ (t : marked_smoothing_domain W) x, x ∈ plane D t.val (hscale t) →
      marked_diagonal_operator D x ∈ plane D t.val (hscale t))
    (hs : ∀ left, Function.Surjective (head (projected D hcols left 0)))
    (hrank : ∀ (t : marked_smoothing_domain W) left,
      Module.finrank ℂ (LinearMap.range (projected D hcols left t.val).toLinearMap) ≤ 4)
    (hunit : ∀ (t : marked_smoothing_domain W) left,
      IsUnit (head (boundary_reduceFrameAt 0 (projected D hcols left) (hs left) t.val))) :
    let frame := fun left ↦ boundary_reduceFrameAt 0 (projected D hcols left) (hs left)
    ∀ t : marked_smoothing_domain W, plane D t.val (hscale t) =
      (LinearMap.range (frame true t.val).toLinearMap).map (embed D true) ⊔
      (LinearMap.range (frame false t.val).toLinearMap).map (embed D false) :=
  split_of_common_columns D hcols hscale hne hstable hs hrank hunit

end HodgeLean.Foundations.Program.G34Native.MarkedFullSlitFrame
