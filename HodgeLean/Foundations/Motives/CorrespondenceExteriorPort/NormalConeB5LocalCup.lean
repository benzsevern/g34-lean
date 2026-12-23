module

public import HodgeLean.Foundations.Motives.CorrespondenceExteriorPort.NormalConeB5NormalCup
public import HodgeLean.Foundations.Motives.CorrespondenceExteriorPort.NormalConeB5NormalRestriction
public import HodgeLean.Foundations.Motives.CorrespondenceExteriorPort.NormalConeB5DegreeTransport

@[expose] public section

/-! # Exterior product normalization helpers
-/


noncomputable section
namespace HodgeLean.Adapters
open CategoryTheory TopologicalSpace AlgebraicTopology.Singular HodgeLean.RealDefs

set_option maxHeartbeats 400000 in
set_option backward.isDefEq.respectTransparency false in

theorem a3b5_exteriorCup_local_chart (M N P : TopCat.{0}) (S : Closeds M) (T : Closeds N)
    (a : C(P, M)) (b : C(P, N)) (r s t c d : ℕ)
    (e : OpenPartialHomeomorph M ((Fin r → ℂ) × (Fin c → ℂ)))
    (f : OpenPartialHomeomorph N ((Fin s → ℂ) × (Fin d → ℂ)))
    (hS : ∀ y ∈ e.source, y ∈ (S : Set M) ↔ (e y).2 = 0)
    (hT : ∀ y ∈ f.source, y ∈ (T : Set N) ↔ (f y).2 = 0)
    (U : Set M) (hU : U ⊆ e.source) (V : Set N) (hV : V ⊆ f.source)
    (α : RelativeCohomology ℚ (TopPair.ofSubset (S : Set M)ᶜ) (2 * c))
    (β : RelativeCohomology ℚ (TopPair.ofSubset (T : Set N)ᶜ) (2 * d))
    (hα : relativeCohomologyMap ℚ (2 * c) (a3b4_neighborhoodPairMap U S) α =
      chartNormalProjectionCoclass (Fin r → ℂ) c e S hS U hU)
    (hβ : relativeCohomologyMap ℚ (2 * d) (a3b4_neighborhoodPairMap V T) β =
      chartNormalProjectionCoclass (Fin s → ℂ) d f T hT V hV)
    (E : OpenPartialHomeomorph P ((Fin t → ℂ) × (Fin (c + d) → ℂ)))
    (hE : ∀ z ∈ E.source,
      z ∈ ((S.preimage a.continuous ⊓ T.preimage b.continuous : Closeds P) : Set P) ↔ (E z).2 = 0)
    (W : Set P) (hW : W ⊆ E.source)
    (ha : ∀ z ∈ W, a z ∈ U) (hb : ∀ z ∈ W, b z ∈ V)
    (F : C(W, Fin c → ℂ)) (G : C(W, Fin d → ℂ))
    (hF : ∀ z : W, F z = (e (a z)).2) (hG : ∀ z : W, G z = (f (b z)).2)
    (hFG : ∀ z : W, (E z).2 = hc9k_appendCoordinates F G z)
    (h : 2 * c + 2 * d = 2 * (c + d)) :
    relativeCohomologyMap ℚ (2 * (c + d))
      (a3b4_neighborhoodPairMap W ((S.preimage a.continuous ⊓ T.preimage b.continuous : Closeds P) : Set P))
      (h ▸ ccm15_relativeCup P (S.preimage a.continuous) (T.preimage b.continuous) (2 * c) (2 * d)
        (relativeCohomologyMap ℚ (2 * c) (ccm17_preimagePair P M a S) α)
        (relativeCohomologyMap ℚ (2 * d) (ccm17_preimagePair P N b T) β)) =
      chartNormalProjectionCoclass (Fin t → ℂ) (c + d) E
        ((S.preimage a.continuous ⊓ T.preimage b.continuous : Closeds P) : Set P) hE W hW := by
  let ι : C(W, P) := ⟨Subtype.val, continuous_subtype_val⟩
  let A := S.preimage (a.comp ι).continuous
  let B := T.preimage (b.comp ι).continuous
  have hA : ccm17_zeroSupport (TopCat.of W) c F = A := by
    ext z
    change F z = 0 ↔ a z ∈ S
    rw [hF]
    exact (hS (a z) (hU (ha z z.2))).symm
  have hB : ccm17_zeroSupport (TopCat.of W) d G = B := by
    ext z
    change G z = 0 ↔ b z ∈ T
    rw [hG]
    exact (hT (b z) (hV (hb z z.2))).symm
  have hF0 : ∀ z, F z = 0 → z ∈ A := fun z hz => (hS _ (hU (ha z z.2))).mpr ((hF z).symm.trans hz)
  have hG0 : ∀ z, G z = 0 → z ∈ B := fun z hz => (hT _ (hV (hb z z.2))).mpr ((hG z).symm.trans hz)
  have hFG0 : ∀ z, hc9k_appendCoordinates F G z = 0 → z ∈ (A ⊓ B : Closeds (TopCat.of W)) := by
    intro z hz
    rw [← hA, ← hB, ← hc9kc_zeroSupport_append (Y := TopCat.of W) F G]
    exact hz
  have hα' := a3b5_pullback_of_normalized_restriction M (TopCat.of W) S r c e hS U hU α hα
    (a.comp ι) (fun z => ha z z.2) F hF
  have hβ' := a3b5_pullback_of_normalized_restriction N (TopCat.of W) T s d f hT V hV β hβ
    (b.comp ι) (fun z => hb z z.2) G hG
  have hmapA : ccm17_preimagePair (TopCat.of W) P ι (S.preimage a.continuous) ≫
      ccm17_preimagePair P M a S = ccm17_preimagePair (TopCat.of W) M (a.comp ι) S := rfl
  have hmapB : ccm17_preimagePair (TopCat.of W) P ι (T.preimage b.continuous) ≫
      ccm17_preimagePair P N b T = ccm17_preimagePair (TopCat.of W) N (b.comp ι) T := rfl
  rw [← hmapA, relativeCohomologyMap_comp, LinearMap.comp_apply] at hα'
  rw [← hmapB, relativeCohomologyMap_comp, LinearMap.comp_apply] at hβ'
  have hcup := ccm17_relativeCup_pullback_aux (TopCat.of W) P ι
    (S.preimage a.continuous) (T.preimage b.continuous) (2 * c) (2 * d)
    (relativeCohomologyMap ℚ (2 * c) (ccm17_preimagePair P M a S) α)
    (relativeCohomologyMap ℚ (2 * d) (ccm17_preimagePair P N b T) β)
  erw [hα', hβ'] at hcup
  rw [a3b5_relativeMap_cast]
  change (h ▸ relativeCohomologyMap ℚ (2 * c + 2 * d)
    (ccm17_preimagePair (TopCat.of W) P ι (S.preimage a.continuous ⊓ T.preimage b.continuous)) _) = _
  rw [hcup]
  change (h ▸ ccm15_relativeCup (TopCat.of W) A B (2 * c) (2 * d) _ _) = _
  rw [a3b5_relativeCup_normalPairs_cast (TopCat.of W) c d F G A B hA hB hF0 hG0 hFG0 h]
  have hj : (TopPair.ofSubsetHom (B := ({0} : Set (Fin (c + d) → ℂ))ᶜ)
      (TopCat.ofHom (hc9k_appendCoordinates F G))
      (fun z (hz : z ∈ (((A ⊓ B : Closeds (TopCat.of W)) : Set W)ᶜ)) h0 => hz (hFG0 z h0))) =
      chartNormalProjectionPair (Fin t → ℂ) (c + d) E
        ((S.preimage a.continuous ⊓ T.preimage b.continuous : Closeds P) : Set P) hE W hW := by
    apply MorphismProperty.Arrow.Hom.ext
    · ext z
      exact Subtype.ext (hFG z.1).symm
    · ext z
      exact (hFG z).symm
  rw [hj]
  rfl

#print axioms a3b5_exteriorCup_local_chart
end HodgeLean.Adapters
