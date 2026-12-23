module

public import HodgeLean.Foundations.Motives.CorrespondenceFamilyClasses
public import HodgeLean.Foundations.Motives.CorrespondenceNormalizedCycleClass

@[expose] public section

/-! # Realization of normalized classes restricted to flat fibres
-/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicTopology.Singular
open HodgeLean.Adapters HodgeLean.RealDefs
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false

/-- On a projective integral fibre, the restriction of a normalized ambient
class realizes the actual fibre cycle with its generic-length coefficients. -/
theorem family_normalized_class_realization
    {Z K : Scheme.{0}} {q : Z ⟶ Spec (CommRingCat.of ℂ)} [IsNoetherian Z]
    [Smooth q] [QuasiCompact q] [IsSeparated q]
    (h : Z ⟶ a3b2_line ℂ) [Smooth h] (hq : h ≫ a3b2_lineToBase ℂ = q)
    (i : K ⟶ Z) (hi : IsClosedImmersion i) (hK : K ⟶ a3b2_line ℂ) (hiK : i ≫ h = hK)
    (hflat : Flat hK) (c : ℕ)
    (hc : ∀ ξ ∈ (a3b3_imageCycle i inferInstance).support, (c : ℕ∞) ≤ Order.coheight ξ)
    (β : RelativeCohomology ℚ (TopPair.ofSubset (X := a3b4_an q)
      (a3b4_cycleSupport q (a3b3_imageCycle i inferInstance))ᶜ) (2 * c))
    (hβ : a3b4_IsCycleClass q (a3b3_imageCycle i inferInstance) c β) (s : ℂ)
    [IsIntegral (pullback h (a3b2_point ℂ s) : Scheme.{0})]
    [IsProjective (pullback.fst h (a3b2_point ℂ s) ≫ q)]
    (hcs : ∀ ξ ∈ (a3b3_imageCycle (a3b4a_fibreMap i h hK hiK s)
      (a3b4a_fibre_isNoetherian h s)).support, (c : ℕ∞) ≤ Order.coheight ξ) :
    let qs := pullback.fst h (a3b2_point ℂ s) ≫ q
    letI : Smooth qs := by
      change Smooth (pullback.fst h (a3b2_point ℂ s) ≫ q)
      rw [← a3b4a_fibre_snd h hq s]
      infer_instance
    let Xs := Over.mk qs
    letI : IsIntegral Xs.left :=
      inferInstanceAs (IsIntegral (pullback h (a3b2_point ℂ s) : Scheme.{0}))
    letI : Smooth Xs.hom := inferInstanceAs (Smooth qs)
    letI : IsProjective Xs.hom := inferInstanceAs (IsProjective qs)
    let γs := a3b3_imageCycle (a3b4a_fibreMap i h hK hiK s) (a3b4a_fibre_isNoetherian h s)
    supportedRelativeToField Xs (rationalCycleClosedSupport Xs γs) (2 * c)
      (relativeCohomologyMap ℚ (2 * c)
        (a3b4_neighborhoodPairMap Set.univ (a3b4_cycleSupport qs γs))
        (relativeCohomologyMap ℚ (2 * c)
          (a3b4_supportPairMap
            (a3b4_anMap (q' := q) (pullback.fst h (a3b2_point ℂ s)) rfl)
            (a3b4_cycleSupport qs γs) (a3b4_cycleSupport q (a3b3_imageCycle i inferInstance))
            (fun y hy => (a3b4a_gysin_fibre_support q i h hK hiK s y).mp hy)) β)) =
      ccm3_cycleClass Xs c γs := by
  dsimp only
  letI : Smooth (pullback.fst h (a3b2_point ℂ s) ≫ q) := by
    rw [← a3b4a_fibre_snd h hq s]
    infer_instance
  letI : IsIntegral (Over.mk (pullback.fst h (a3b2_point ℂ s) ≫ q)).left :=
    inferInstanceAs (IsIntegral (pullback h (a3b2_point ℂ s) : Scheme.{0}))
  letI : Smooth (Over.mk (pullback.fst h (a3b2_point ℂ s) ≫ q)).hom :=
    inferInstanceAs (Smooth (pullback.fst h (a3b2_point ℂ s) ≫ q))
  letI : IsProjective (Over.mk (pullback.fst h (a3b2_point ℂ s) ≫ q)).hom :=
    inferInstanceAs (IsProjective (pullback.fst h (a3b2_point ℂ s) ≫ q))
  apply normalized_cycle_field_comparison _ _ c hcs
  exact family_normalized_class_restriction h hq i hi hK hiK hflat c hc β hβ s

/-- Ordinary pullback of one normalized ambient class realizes each actual
flat fibre cycle, after the singular-to-field comparison. -/
theorem family_normalized_class_ordinary_realization
    {Z K : Scheme.{0}} {q : Z ⟶ Spec (CommRingCat.of ℂ)} [IsNoetherian Z]
    [Smooth q] [QuasiCompact q] [IsSeparated q]
    (h : Z ⟶ a3b2_line ℂ) [Smooth h] (hq : h ≫ a3b2_lineToBase ℂ = q)
    (i : K ⟶ Z) (hi : IsClosedImmersion i) (hK : K ⟶ a3b2_line ℂ) (hiK : i ≫ h = hK)
    (hflat : Flat hK) (c : ℕ)
    (hc : ∀ ξ ∈ (a3b3_imageCycle i inferInstance).support, (c : ℕ∞) ≤ Order.coheight ξ)
    (β : RelativeCohomology ℚ (TopPair.ofSubset (X := a3b4_an q)
      (a3b4_cycleSupport q (a3b3_imageCycle i inferInstance))ᶜ) (2 * c))
    (hβ : a3b4_IsCycleClass q (a3b3_imageCycle i inferInstance) c β) (s : ℂ)
    [IsIntegral (pullback h (a3b2_point ℂ s) : Scheme.{0})]
    [IsProjective (pullback.fst h (a3b2_point ℂ s) ≫ q)]
    (hcs : ∀ ξ ∈ (a3b3_imageCycle (a3b4a_fibreMap i h hK hiK s)
      (a3b4a_fibre_isNoetherian h s)).support, (c : ℕ∞) ≤ Order.coheight ξ) :
    let qs := pullback.fst h (a3b2_point ℂ s) ≫ q
    letI : Smooth qs := by
      change Smooth (pullback.fst h (a3b2_point ℂ s) ≫ q)
      rw [← a3b4a_fibre_snd h hq s]
      infer_instance
    let Xs := Over.mk qs
    letI : IsIntegral Xs.left :=
      inferInstanceAs (IsIntegral (pullback h (a3b2_point ℂ s) : Scheme.{0}))
    letI : Smooth Xs.hom := inferInstanceAs (Smooth qs)
    letI : IsProjective Xs.hom := inferInstanceAs (IsProjective qs)
    singularToFieldCohomology ℚ Xs (2 * c)
      (cohomologyMap ℚ (2 * c)
        (a3b4_anMap (q' := q) (pullback.fst h (a3b2_point ℂ s)) rfl)
        (relativeCohomologyToAbsolute ℚ
          (TopPair.ofSubset (X := a3b4_an q)
            (a3b4_cycleSupport q (a3b3_imageCycle i inferInstance))ᶜ) (2 * c) β)) =
      ccm3_cycleClass Xs c (a3b3_imageCycle (a3b4a_fibreMap i h hK hiK s)
        (a3b4a_fibre_isNoetherian h s)) := by
  dsimp only
  letI : Smooth (pullback.fst h (a3b2_point ℂ s) ≫ q) := by
    rw [← a3b4a_fibre_snd h hq s]
    infer_instance
  let Xs := Over.mk (pullback.fst h (a3b2_point ℂ s) ≫ q)
  letI : IsIntegral Xs.left :=
    inferInstanceAs (IsIntegral (pullback h (a3b2_point ℂ s) : Scheme.{0}))
  letI : Smooth Xs.hom := inferInstanceAs (Smooth (pullback.fst h (a3b2_point ℂ s) ≫ q))
  letI : IsProjective Xs.hom :=
    inferInstanceAs (IsProjective (pullback.fst h (a3b2_point ℂ s) ≫ q))
  have hn := family_normalized_class_restriction h hq i hi hK hiK hflat c hc β hβ s
  have hr := normalized_cycle_absolute_comparison Xs _ c hcs _ hn
  have he := relativeCohomologyToAbsolute_map ℚ
    (a3b4_supportPairMap
      (a3b4_anMap (q' := q) (pullback.fst h (a3b2_point ℂ s)) rfl)
      (a3b4_cycleSupport (pullback.fst h (a3b2_point ℂ s) ≫ q)
        (a3b3_imageCycle (a3b4a_fibreMap i h hK hiK s) (a3b4a_fibre_isNoetherian h s)))
      (a3b4_cycleSupport q (a3b3_imageCycle i inferInstance))
      (fun y hy => (a3b4a_gysin_fibre_support q i h hK hiK s y).mp hy)) (2 * c) β
  exact (congrArg (singularToFieldCohomology ℚ Xs (2 * c)) he).symm.trans hr

end HodgeLean.Foundations.Motives
