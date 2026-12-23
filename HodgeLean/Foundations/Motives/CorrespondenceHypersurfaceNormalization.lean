module

public import HodgeLean.Adapters.NormalConeB4aGysinIntersection
public import HodgeLean.Adapters.NormalConeB4aGysinNormalization

@[expose] public section

/-! # Normalized restriction to every fibre of a flat closed family
-/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicTopology.Singular
open HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Restriction of a normalized supported class retains the exact generic
lengths on every fibre of a flat closed family in a smooth family over the line. -/
theorem hypersurface_fibre_cycle_normalized
    {Z K : Scheme.{0}} {q : Z ⟶ Spec (CommRingCat.of ℂ)} [IsNoetherian Z]
    [LocallyOfFiniteType q] [QuasiCompact q] [IsSeparated q]
    (h : Z ⟶ a3b2_line ℂ) [Smooth h] (hq : h ≫ a3b2_lineToBase ℂ = q)
    (i : K ⟶ Z) (hi : IsClosedImmersion i) (hK : K ⟶ a3b2_line ℂ) (hiK : i ≫ h = hK)
    (hflat : Flat hK) (c : ℕ)
    (hc : ∀ ξ ∈ (a3b3_imageCycle i inferInstance).support, (c : ℕ∞) ≤ Order.coheight ξ)
    (β : RelativeCohomology ℚ (TopPair.ofSubset (X := a3b4_an q)
      (a3b4_cycleSupport q (a3b3_imageCycle i inferInstance))ᶜ) (2 * c))
    (hβ : a3b4_IsCycleClass q (a3b3_imageCycle i inferInstance) c β) (s : ℂ) :
    a3b4_IsCycleClass (pullback.fst h (a3b2_point ℂ s) ≫ q)
      (a3b3_imageCycle (a3b4a_fibreMap i h hK hiK s) (a3b4a_fibre_isNoetherian h s)) c
      (relativeCohomologyMap ℚ (2 * c)
        (a3b4_supportPairMap
          (a3b4_anMap (q' := q) (pullback.fst h (a3b2_point ℂ s)) rfl)
          _ _ (fun y hy => (a3b4a_gysin_fibre_support q i h hK hiK s y).mp hy)) β) := by
  letI : Smooth q := a3b4a_gysin_ambient_smooth h hq
  rw [a3b4a_gysin_eq_fundamentalClass q i c hc β hβ]
  apply a3b4a_gysin_cycleClass_of_normal_evaluation
  intro r e hS x hx hxS he
  exact a3b4a_gysin_normal_evaluation h hq i hi hK hiK hflat c hc s r e hS x hx hxS he

end HodgeLean.Foundations.Motives
