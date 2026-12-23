module

public import HodgeLean.Adapters.NormalConeB4aGysinBridge2

@[expose] public section

/-! # Local intersection evaluation for a flat family

The support identity constructs the map of pairs. The local calculation, comparing the selected
total fundamental class on a normal disk in the fibre with the fibre cycle's generic-length
multiplicity, including nonreduced fibres, is the chain of the reformulated bridge
`a3b4g_normal_evaluation_of_bridge2` (`NormalConeB4aGysinBridge2.lean`).
-/

noncomputable section
namespace HodgeLean.Adapters
open CategoryTheory Limits AlgebraicGeometry AlgebraicTopology.Singular

/-- Evaluation of the restricted fundamental class on a fibre normal generator.
Source: Fulton, *Intersection Theory*, second edition, Lemma 1.7.2 and Example 19.2.1. -/
theorem a3b4a_gysin_normal_evaluation
    {Z K : Scheme.{0}} {q : Z ⟶ Spec (CommRingCat.of ℂ)} [IsNoetherian Z]
    [LocallyOfFiniteType q] [QuasiCompact q] [IsSeparated q]
    (h : Z ⟶ a3b2_line ℂ) [Smooth h] (hq : h ≫ a3b2_lineToBase ℂ = q)
    (i : K ⟶ Z) (hi : IsClosedImmersion i) (hK : K ⟶ a3b2_line ℂ) (hiK : i ≫ h = hK)
    (hflat : Flat hK) (c : ℕ)
    (hc : ∀ ξ ∈ (a3b3_imageCycle i inferInstance).support, (c : ℕ∞) ≤ Order.coheight ξ)
    (s : ℂ) (r : ℕ)
    (e : OpenPartialHomeomorph
      (ComplexPoint (Over.mk (pullback.fst h (a3b2_point ℂ s) ≫ q)))
      ((Fin r → ℂ) × (Fin c → ℂ)))
    (hS : ∀ y ∈ e.source, y ∈ a3b4_cycleSupport (pullback.fst h (a3b2_point ℂ s) ≫ q)
      (a3b3_imageCycle (a3b4a_fibreMap i h hK hiK s) (a3b4a_fibre_isNoetherian h s)) ↔
        (e y).2 = 0)
    (x : ComplexPoint (Over.mk (pullback.fst h (a3b2_point ℂ s) ≫ q)))
    (hx : x ∈ e.source)
    (hxS : x ∈ a3b4_cycleSupport (pullback.fst h (a3b2_point ℂ s) ≫ q)
      (a3b3_imageCycle (a3b4a_fibreMap i h hK hiK s) (a3b4a_fibre_isNoetherian h s)))
    (he : a3b4_IsHolChart (pullback.fst h (a3b2_point ℂ s) ≫ q) e) :
    letI := a3b4a_gysin_ambient_smooth h hq
    let γs := a3b3_imageCycle (a3b4a_fibreMap i h hK hiK s) (a3b4a_fibre_isNoetherian h s)
    let qs := pullback.fst h (a3b2_point ℂ s) ≫ q
    let S := a3b4_cycleSupport qs γs
    relativeCohomologyEquivDualHomology ℚ _ (2 * c)
      (relativeCohomologyMap ℚ (2 * c)
        (a3b4_neighborhoodPairMap (flattenedSupportNeighborhood (Fin r → ℂ) c e x hx) S)
        (relativeCohomologyMap ℚ (2 * c)
          (a3b4_supportPairMap
            (a3b4_anMap (q' := q) (pullback.fst h (a3b2_point ℂ s)) rfl)
            S (a3b4_cycleSupport q (a3b3_imageCycle i inferInstance))
            (fun y hy => (a3b4a_gysin_fibre_support q i h hK hiK s y).mp hy))
          (a3b4a_gysin_fundamentalClass q i c hc)))
      (flattenedSupportNormalClass (Fin r → ℂ) c e x hx S hS ((hS x hx).mp hxS)) =
        a3b4_multiplicity qs γs x :=
  a3b4g_normal_evaluation_of_bridge2 h hq i hi hK hiK hflat c hc s r e hS he x hx hxS

end HodgeLean.Adapters
