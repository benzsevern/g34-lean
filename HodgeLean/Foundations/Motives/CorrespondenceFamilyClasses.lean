module

public import HodgeLean.Adapters.NormalConeB4aGysinBridge2

@[expose] public section

/-! # Supported cycle classes in flat families
-/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicTopology.Singular
open HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false

/-- The restriction of the normalized ambient class is normalized on each flat fibre. -/
theorem family_class_restriction_normalized
    {Z K : Scheme.{0}} {q : Z ⟶ Spec (CommRingCat.of ℂ)} [IsNoetherian Z]
    [LocallyOfFiniteType q] [QuasiCompact q] [IsSeparated q]
    (h : Z ⟶ a3b2_line ℂ) [Smooth h] (hq : h ≫ a3b2_lineToBase ℂ = q)
    (i : K ⟶ Z) (hi : IsClosedImmersion i) (hK : K ⟶ a3b2_line ℂ) (hiK : i ≫ h = hK)
    (hflat : Flat hK) (c : ℕ)
    (hc : ∀ ξ ∈ (a3b3_imageCycle i inferInstance).support, (c : ℕ∞) ≤ Order.coheight ξ)
    (s : ℂ) :
    letI := a3b4a_gysin_ambient_smooth h hq
    let qs := pullback.fst h (a3b2_point ℂ s) ≫ q
    let γs := a3b3_imageCycle (a3b4a_fibreMap i h hK hiK s) (a3b4a_fibre_isNoetherian h s)
    a3b4_IsCycleClass qs γs c
      (relativeCohomologyMap ℚ (2 * c)
        (a3b4_supportPairMap
          (a3b4_anMap (q' := q) (pullback.fst h (a3b2_point ℂ s)) rfl)
          (a3b4_cycleSupport qs γs) (a3b4_cycleSupport q (a3b3_imageCycle i inferInstance))
          (fun y hy => (a3b4a_gysin_fibre_support q i h hK hiK s y).mp hy))
        (a3b4a_gysin_fundamentalClass q i c hc)) := by
  dsimp only
  apply a3b4a_gysin_cycleClass_of_normal_evaluation
  intro r e hS x hx hxS he
  exact a3b4g_normal_evaluation_of_bridge2 h hq i hi hK hiK hflat c hc s r e hS he x hx hxS

/-- Fibre restriction preserves normalization for every normalized ambient input. -/
theorem family_normalized_class_restriction
    {Z K : Scheme.{0}} {q : Z ⟶ Spec (CommRingCat.of ℂ)} [IsNoetherian Z]
    [Smooth q] [QuasiCompact q] [IsSeparated q]
    (h : Z ⟶ a3b2_line ℂ) [Smooth h] (hq : h ≫ a3b2_lineToBase ℂ = q)
    (i : K ⟶ Z) (hi : IsClosedImmersion i) (hK : K ⟶ a3b2_line ℂ) (hiK : i ≫ h = hK)
    (hflat : Flat hK) (c : ℕ)
    (hc : ∀ ξ ∈ (a3b3_imageCycle i inferInstance).support, (c : ℕ∞) ≤ Order.coheight ξ)
    (β : RelativeCohomology ℚ (TopPair.ofSubset (X := a3b4_an q)
      (a3b4_cycleSupport q (a3b3_imageCycle i inferInstance))ᶜ) (2 * c))
    (hβ : a3b4_IsCycleClass q (a3b3_imageCycle i inferInstance) c β) (s : ℂ) :
    let qs := pullback.fst h (a3b2_point ℂ s) ≫ q
    let γs := a3b3_imageCycle (a3b4a_fibreMap i h hK hiK s) (a3b4a_fibre_isNoetherian h s)
    a3b4_IsCycleClass qs γs c
      (relativeCohomologyMap ℚ (2 * c)
        (a3b4_supportPairMap
          (a3b4_anMap (q' := q) (pullback.fst h (a3b2_point ℂ s)) rfl)
          (a3b4_cycleSupport qs γs) (a3b4_cycleSupport q (a3b3_imageCycle i inferInstance))
          (fun y hy => (a3b4a_gysin_fibre_support q i h hK hiK s y).mp hy)) β) := by
  rw [a3b4a_gysin_eq_fundamentalClass q i c hc β hβ]
  exact family_class_restriction_normalized h hq i hi hK hiK hflat c hc s

/-- The normalized fibre class equals restriction of a normalized ambient class. -/
theorem family_class_restriction_eq
    {Z K : Scheme.{0}} {q : Z ⟶ Spec (CommRingCat.of ℂ)} [IsNoetherian Z]
    [Smooth q] [QuasiCompact q] [IsSeparated q]
    (h : Z ⟶ a3b2_line ℂ) [Smooth h] (hq : h ≫ a3b2_lineToBase ℂ = q)
    (i : K ⟶ Z) (hi : IsClosedImmersion i) (hK : K ⟶ a3b2_line ℂ) (hiK : i ≫ h = hK)
    (hflat : Flat hK) (c : ℕ)
    (hc : ∀ ξ ∈ (a3b3_imageCycle i inferInstance).support, (c : ℕ∞) ≤ Order.coheight ξ)
    (β : RelativeCohomology ℚ (TopPair.ofSubset (X := a3b4_an q)
      (a3b4_cycleSupport q (a3b3_imageCycle i inferInstance))ᶜ) (2 * c))
    (hβ : a3b4_IsCycleClass q (a3b3_imageCycle i inferInstance) c β) (s : ℂ)
    [Smooth (pullback.fst h (a3b2_point ℂ s) ≫ q)]
    [QuasiCompact (pullback.fst h (a3b2_point ℂ s) ≫ q)]
    [IsSeparated (pullback.fst h (a3b2_point ℂ s) ≫ q)]
    (hcs : ∀ ξ ∈ (a3b3_imageCycle (a3b4a_fibreMap i h hK hiK s)
      (a3b4a_fibre_isNoetherian h s)).support, (c : ℕ∞) ≤ Order.coheight ξ) :
    let qs := pullback.fst h (a3b2_point ℂ s) ≫ q
    let γs := a3b3_imageCycle (a3b4a_fibreMap i h hK hiK s) (a3b4a_fibre_isNoetherian h s)
    ∀ βs : RelativeCohomology ℚ
        (TopPair.ofSubset (X := a3b4_an qs) (a3b4_cycleSupport qs γs)ᶜ) (2 * c),
      a3b4_IsCycleClass qs γs c βs →
      relativeCohomologyMap ℚ (2 * c)
        (a3b4_supportPairMap
          (a3b4_anMap (q' := q) (pullback.fst h (a3b2_point ℂ s)) rfl)
          (a3b4_cycleSupport qs γs) (a3b4_cycleSupport q (a3b3_imageCycle i inferInstance))
          (fun y hy => (a3b4a_gysin_fibre_support q i h hK hiK s y).mp hy)) β = βs := by
  dsimp only
  intro βs hβs
  let qs := pullback.fst h (a3b2_point ℂ s) ≫ q
  let γs := a3b3_imageCycle (a3b4a_fibreMap i h hK hiK s) (a3b4a_fibre_isNoetherian h s)
  exact a3b4a_cycleClass_unique_of_regularBoundary qs γs c hcs
    (a3b4a_classRegularBoundary qs γs c) (a3b4a_classRegularBoundary_le qs γs c)
    (a3b4a_classRegularBoundary_coheight qs γs c hcs)
    (a3b4a_classRegularBoundary_charts qs γs c hcs) _ βs
    (family_normalized_class_restriction h hq i hi hK hiK hflat c hc β hβ s) hβs

end HodgeLean.Foundations.Motives
