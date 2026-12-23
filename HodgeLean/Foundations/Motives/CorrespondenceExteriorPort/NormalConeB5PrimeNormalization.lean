module

public import HodgeLean.Foundations.Motives.CorrespondenceExteriorPort.NormalConeB5PrimeSupport
public import HodgeLean.Foundations.Motives.CorrespondenceExteriorPort.NormalConeB5Comparison

@[expose] public section

/-! # Exterior product normalization helpers
-/


noncomputable section
namespace HodgeLean.Adapters
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
open AlgebraicTopology.Singular HodgeLean.RealDefs

set_option backward.isDefEq.respectTransparency false in

theorem a3b5_prime_smooth_normalization (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [IsNoetherian X.left] [Smooth X.hom] [IsSeparated X.hom]
    (x : X.left) (p : ℕ) (hx : Order.coheight x = p) (T : Closeds (ComplexPoint X))
    (hT : (T : Set (ComplexPoint X)) ⊆ a3b4_cycleSupport X.hom
      (a3b3_imageCycle (ccm3_primeIdeal X.left x).subschemeι inferInstance))
    (β : RelativeCohomology ℚ (TopPair.ofSubset (T : Set (ComplexPoint X))ᶜ) (2 * p))
    (hβ : a3b4_IsCycleClass X.hom
      (a3b3_imageCycle (ccm3_primeIdeal X.left x).subschemeι inferInstance) p
      (a3b5_enlarge hT (2 * p) β)) :
    let Y := Over.mk (cycleComponentι X.left x ≫ X.hom)
    let A := (cycleComponentι X.left x ≫ X.hom).smoothLocus
    let i : Y ⟶ X := Over.homMk (cycleComponentι X.left x) rfl
    ∀ z : ComplexPoint (openScheme Y A),
    ∃ (e : OpenPartialHomeomorph (ComplexPoint X)
        ((Fin (dim X.left - p) → ℂ) × (Fin p → ℂ)))
      (he : ∀ y ∈ e.source, y ∈ (T : Set (ComplexPoint X)) ↔ (e y).2 = 0),
      a3b4_IsHolChart X.hom e ∧ ∃ (U : Set (ComplexPoint X)) (hU : U ⊆ e.source),
        IsOpen U ∧ Point.map i (Point.map (openInclusion Y A) z) ∈ U ∧
          relativeCohomologyMap ℚ (2 * p) (a3b4_neighborhoodPairMap U T) β =
          chartNormalProjectionCoclass (Fin (dim X.left - p) → ℂ) p e T he U hU := by
  intro Y A i z
  have heq := a3b5_prime_normalized_support_eq X x p hx T hT β hβ
  obtain ⟨e, hez, he, hehol⟩ := a3b5_prime_smooth_holChart X x p hx z
  haveI : IsClosedImmersion i.left := inferInstanceAs (IsClosedImmersion (cycleComponentι X.left x))
  have hs := a3b5_imageCycle_support_eq_range i
  change a3b4_cycleSupport X.hom
    (a3b3_imageCycle (ccm3_primeIdeal X.left x).subschemeι inferInstance) =
      Set.range (Point.map i) at hs
  have hzS : Point.map i (Point.map (openInclusion Y A) z) ∈
      a3b4_cycleSupport X.hom
        (a3b3_imageCycle (ccm3_primeIdeal X.left x).subschemeι inferInstance) := by
    rw [hs]
    exact ⟨_, rfl⟩
  obtain ⟨U, hU, hUo, hzU, hn⟩ := hβ (dim X.left - p) e he _ hez hzS hehol
  have hm := a3b5_prime_imageCycle_multiplicity X.hom x _
    (by rwa [a3b5_prime_imageCycle_support] at hzS)
  rw [hm, one_smul] at hn
  clear hβ
  generalize a3b4_cycleSupport X.hom
    (a3b3_imageCycle (ccm3_primeIdeal X.left x).subschemeι inferInstance) = S at heq hT he hn
  cases heq
  rw [a3b5_enlarge_self] at hn
  exact ⟨e, he, hehol, U, hU, hUo, hzU, hn⟩

#print axioms a3b5_prime_smooth_normalization
end HodgeLean.Adapters
