module

public import HodgeLean.Foundations.Motives.CorrespondenceNormalIntersectionPair
public import HodgeLean.Adapters.NormalConeB4aClassHolomorphicCharts

@[expose] public section

/-! # The actual normal-coordinate pair isomorphism on a chart neighbourhood
-/
noncomputable section
open CategoryTheory AlgebraicTopology.Singular TopologicalSpace HodgeLean.Adapters HodgeLean.RealDefs
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The original normal coordinates as an actual continuous map on the chosen
chart neighbourhood.
Source: Bott--Tu, Differential Forms in Algebraic Topology, §6. -/
def chartNormalCoordinateMap {M : Type} [TopologicalSpace M] {r p : ℕ}
    (e : OpenPartialHomeomorph M ((Fin r → ℂ) × (Fin p → ℂ)))
    (U : Set M) (hUe : U ⊆ e.source) : C(U, Fin p → ℂ) :=
  ⟨fun y => (e y.val).2, ((e.continuousOn.mono hUe).domRestrict).snd⟩

example {M : Type} [TopologicalSpace M] {r p : ℕ}
    (e : OpenPartialHomeomorph M ((Fin r → ℂ) × (Fin p → ℂ)))
    (U : Set M) (hUe : U ⊆ e.source) (y : U) :
    chartNormalCoordinateMap e U hUe y = (e y.val).2 := rfl

/-- Identity on the actual neighbourhood identifies its original support
complement with the literal normal-coordinate zero complement.
Source: Hatcher, Algebraic Topology, §2.1; Bott--Tu, §6. -/
def chartNormalSupportPairIso {M : Type} [TopologicalSpace M] {r p : ℕ}
    (e : OpenPartialHomeomorph M ((Fin r → ℂ) × (Fin p → ℂ)))
    (S : Set M) (hS : ∀ y ∈ e.source, y ∈ S ↔ (e y).2 = 0)
    (U : Set M) (hUe : U ⊆ e.source) :
    neighborhoodSupportComplementPair U S ≅
      TopPair.ofSubset (X := TopCat.of U)
        (ccm17_zeroSupport (TopCat.of U) p (chartNormalCoordinateMap e U hUe) : Set U)ᶜ where
  hom := TopPair.ofSubsetHom (𝟙 (TopCat.of U)) (by
    intro y hy hz
    exact hy ((hS y.val (hUe y.property)).mpr hz))
  inv := TopPair.ofSubsetHom (𝟙 (TopCat.of U)) (by
    intro y hy hz
    exact hy ((hS y.val (hUe y.property)).mp hz))
  hom_inv_id := by
    apply MorphismProperty.Arrow.Hom.ext <;> ext y <;> rfl
  inv_hom_id := by
    apply MorphismProperty.Arrow.Hom.ext <;> ext y <;> rfl

/-- The original chart normal coclass is exactly the pullback of the original
normal-coordinate coclass along that literal pair isomorphism.
Source: Bott--Tu, §6; the fixed normalized complex point coclass. -/
theorem chartNormalSupportPairIso_coclass {M : Type} [TopologicalSpace M] {r p : ℕ}
    (e : OpenPartialHomeomorph M ((Fin r → ℂ) × (Fin p → ℂ)))
    (S : Set M) (hS : ∀ y ∈ e.source, y ∈ S ↔ (e y).2 = 0)
    (U : Set M) (hUe : U ⊆ e.source) :
    relativeCohomologyMap ℚ (2 * p) (chartNormalSupportPairIso e S hS U hUe).hom
      (ccm17_normalClass (TopCat.of U) p (chartNormalCoordinateMap e U hUe)) =
        chartNormalProjectionCoclass (Fin r → ℂ) p e S hS U hUe := by
  have hcomp : (chartNormalSupportPairIso e S hS U hUe).hom ≫
      ccm17_normalPair (TopCat.of U) p (chartNormalCoordinateMap e U hUe) =
        chartNormalProjectionPair (Fin r → ℂ) p e S hS U hUe := by
    apply MorphismProperty.Arrow.Hom.ext <;> ext y <;> rfl
  change relativeCohomologyMap ℚ (2 * p) _
    (relativeCohomologyMap ℚ (2 * p) _ (normalizedPointCoclass p)) =
      relativeCohomologyMap ℚ (2 * p) _ (normalizedPointCoclass p)
  rw [← LinearMap.comp_apply, ← relativeCohomologyMap_comp, hcomp]

end HodgeLean.Foundations.Motives
