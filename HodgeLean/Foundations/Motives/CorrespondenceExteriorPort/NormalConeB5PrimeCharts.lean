module

public import HodgeLean.Foundations.Motives.CorrespondenceExteriorPort.NormalConeB5SourceOpenCharts
public import HodgeLean.Foundations.Motives.CorrespondenceExteriorPort.NormalConeB5ComponentSmoothDimension
public import HodgeLean.Foundations.Motives.CorrespondenceExteriorPort.NormalConeB5ImageDensity

@[expose] public section

/-! # Exterior product normalization helpers
-/


noncomputable section
namespace HodgeLean.Adapters
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace

set_option backward.isDefEq.respectTransparency false in

theorem a3b5_prime_smooth_holChart (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [IsNoetherian X.left] [Smooth X.hom] [IsSeparated X.hom]
    (x : X.left) (p : ℕ) (hx : Order.coheight x = p) :
    let Y := Over.mk (cycleComponentι X.left x ≫ X.hom)
    let A := (cycleComponentι X.left x ≫ X.hom).smoothLocus
    let i : Y ⟶ X := Over.homMk (cycleComponentι X.left x) rfl
    ∀ z : ComplexPoint (openScheme Y A),
    ∃ e : OpenPartialHomeomorph (ComplexPoint X)
        ((Fin (dim X.left - p) → ℂ) × (Fin p → ℂ)),
      Point.map i (Point.map (openInclusion Y A) z) ∈ e.source ∧
      (∀ y ∈ e.source, y ∈ a3b4_cycleSupport X.hom
        (a3b3_imageCycle (ccm3_primeIdeal X.left x).subschemeι inferInstance) ↔ (e y).2 = 0) ∧
      a3b4_IsHolChart X.hom e := by
  intro Y A i z
  haveI : SmoothOfRelativeDimension (dim X.left - p) (A.ι ≫ Y.hom) :=
    a3b5_component_smoothLocus_dimension X x hx
  haveI : IsClosedImmersion i.left := inferInstanceAs (IsClosedImmersion (cycleComponentι X.left x))
  have hp : p ≤ dim X.left := by
    have h := SmoothOfRelativeDimension.coheight_le_complex (f := X.hom) (d := dim X.left) x
    rw [hx] at h
    exact_mod_cast h
  have hs := a3b5_imageCycle_support_eq_range i
  change a3b4_cycleSupport X.hom
    (a3b3_imageCycle (ccm3_primeIdeal X.left x).subschemeι inferInstance) =
      Set.range (Point.map i) at hs
  rw [hs]
  have hd : dim X.left - (dim X.left - p) = p := by omega
  have hr := a3b5_sourceOpen_holChart X Y i A (dim X.left - p) (dim X.left) z
  change ∃ e : OpenPartialHomeomorph (ComplexPoint X)
      ((Fin (dim X.left - p) → ℂ) × (Fin (dim X.left - (dim X.left - p)) → ℂ)),
    Point.map i (Point.map (openInclusion Y A) z) ∈ e.source ∧
    (∀ y ∈ e.source, y ∈ Set.range (Point.map i) ↔ (e y).2 = 0) ∧
    a3b4_IsHolChart X.hom e at hr
  rw [hd] at hr
  exact hr

#print axioms a3b5_prime_smooth_holChart
end HodgeLean.Adapters
