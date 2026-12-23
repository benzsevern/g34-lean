module

public import HodgeLean.Foundations.Motives.CorrespondenceRelativeSlantDegreeZero
public import HodgeLean.Foundations.Motives.CorrespondenceCanonicalSlantTraceZeroComparison
public import HodgeLean.Foundations.Motives.CorrespondenceProductSupportEnlargement

@[expose] public section

/-! # Canonical supported product trace in output degree zero
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open AlgebraicTopology.Singular HodgeLean.RealDefs HodgeLean.Adapters
open HodgeLean.Foundations.Singular
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Trace an actual relative product class into its specified support in degree zero.
Source: Hatcher, Algebraic Topology, §3.2, relative slant products. -/
def canonicalSupportedProductTraceZero (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (n : ℕ) (hX : TopologicalSpace.dim X.left = n) (hn : 0 < n)
    (Y : TopCat.{0}) (T : Set (ComplexPoint X × Y)) (S : Set Y)
    (hTS : ∀ a ∈ T, a.2 ∈ S) :
    RelativeCohomology ℚ (TopPair.ofSubset (X := TopCat.of (ComplexPoint X × Y)) Tᶜ)
      (2 * n + 0) →ₗ[ℚ] RelativeCohomology ℚ (TopPair.ofSubset (X := Y) Sᶜ) 0 :=
  (rightRelativeSlantDegreeZero (TopCat.of (ComplexPoint X))
    (TopPair.ofSubset (X := Y) Sᶜ) (2 * n) ⟨n, by omega⟩ (by omega)
    (canonicalTopCycleChain X n hX) (canonicalTopCycleChain_boundary X n hX)).comp
    (relativeCohomologyMap ℚ (2 * n + 0)
      (productSupportEnlargement (TopCat.of (ComplexPoint X)) Y T S hTS))

/-- The specified supported trace retains canonical absolute slant in degree zero.
Source: Hatcher, Algebraic Topology, §3.2, relative slant products. -/
theorem canonicalSupportedProductTraceZero_toAbsolute (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (n : ℕ) (hX : TopologicalSpace.dim X.left = n) (hn : 0 < n)
    (Y : TopCat.{0}) (T : Set (ComplexPoint X × Y)) (S : Set Y)
    (hTS : ∀ a ∈ T, a.2 ∈ S)
    (β : RelativeCohomology ℚ
      (TopPair.ofSubset (X := TopCat.of (ComplexPoint X × Y)) Tᶜ) (2 * n + 0)) :
    relativeCohomologyToAbsolute ℚ (TopPair.ofSubset (X := Y) Sᶜ) 0
        (canonicalSupportedProductTraceZero X n hX hn Y T S hTS β) =
      canonicalAbsoluteProductSlantZero X n hX hn Y
        (relativeCohomologyToAbsolute ℚ
          (TopPair.ofSubset (X := TopCat.of (ComplexPoint X × Y)) Tᶜ) (2 * n + 0) β) := by
  let f := productSupportEnlargement (TopCat.of (ComplexPoint X)) Y T S hTS
  have h := rightRelativeSlantDegreeZero_toAbsolute (TopCat.of (ComplexPoint X))
    (TopPair.ofSubset (X := Y) Sᶜ) (2 * n) ⟨n, by omega⟩ (by omega)
    (canonicalTopCycleChain X n hX) (canonicalTopCycleChain_boundary X n hX)
    (relativeCohomologyMap ℚ (2 * n + 0) f β)
  have hf := relativeCohomologyToAbsolute_map ℚ f (2 * n + 0) β
  change _ = cohomologyMap ℚ (2 * n + 0) (𝟙 (TopCat.of (ComplexPoint X × Y)))
    (relativeCohomologyToAbsolute ℚ
      (TopPair.ofSubset (X := TopCat.of (ComplexPoint X × Y)) Tᶜ) (2 * n + 0) β) at hf
  rw [cohomologyMap_id, LinearMap.id_apply] at hf
  exact h.trans (congrArg (canonicalAbsoluteProductSlantZero X n hX hn Y) hf)

/-- The actual canonical supported slant retains the original singular
product trace, rather than only an unspecified absolute slant. -/
theorem canonicalSupportedProductTraceZero_toSingularProductTrace
    (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (n : ℕ) (hX : TopologicalSpace.dim X.left = n) (hn : 0 < n)
    (Y : TopCat.{0}) (T : Set (ComplexPoint X × Y)) (S : Set Y)
    (hTS : ∀ a ∈ T, a.2 ∈ S)
    (hfinite : ∀ i : ℕ, Module.Finite ℚ
      (Cohomology ℚ (TopCat.of (ComplexPoint X)) i))
    (β : RelativeCohomology ℚ
      (TopPair.ofSubset (X := TopCat.of (ComplexPoint X × Y)) Tᶜ) (2 * n + 0)) :
    relativeCohomologyToAbsolute ℚ (TopPair.ofSubset (X := Y) Sᶜ) 0
        (canonicalSupportedProductTraceZero X n hX hn Y T S hTS β) =
      singularProductTrace (TopCat.of (ComplexPoint X)) Y hfinite (2 * n) 0
        ((trace X n).comp (cupComparison X (2 * n)).symm.toLinearMap)
        (relativeCohomologyToAbsolute ℚ
          (TopPair.ofSubset (X := TopCat.of (ComplexPoint X × Y)) Tᶜ)
          (2 * n + 0) β) := by
  rw [canonicalSupportedProductTraceZero_toAbsolute]
  exact canonicalAbsoluteProductSlantZero_eq_singularProductTrace X n hX hn Y hfinite _

end HodgeLean.Foundations.Motives
