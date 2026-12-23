module

public import HodgeLean.Foundations.Motives.CorrespondenceExteriorPort.NormalConeB5LocalCup
public import HodgeLean.Foundations.Motives.CorrespondenceExteriorPort.NormalConeB5ProductCharts

@[expose] public section

/-! # Exterior product normalization helpers
-/


noncomputable section
namespace HodgeLean.Adapters
open CategoryTheory TopologicalSpace AlgebraicTopology.Singular HodgeLean.RealDefs

set_option maxHeartbeats 400000 in
set_option backward.isDefEq.respectTransparency false in

theorem a3b5_productCup_chart (M N P : TopCat.{0}) (S : Closeds M) (T : Closeds N)
    (a : C(P, M)) (b : C(P, N)) (H : P ≃ₜ M × N) (hH : ∀ z, H z = (a z, b z))
    (r s c d : ℕ)
    (e : OpenPartialHomeomorph M ((Fin r → ℂ) × (Fin c → ℂ)))
    (f : OpenPartialHomeomorph N ((Fin s → ℂ) × (Fin d → ℂ)))
    (hS : ∀ y ∈ e.source, y ∈ (S : Set M) ↔ (e y).2 = 0)
    (hT : ∀ y ∈ f.source, y ∈ (T : Set N) ↔ (f y).2 = 0)
    (α : RelativeCohomology ℚ (TopPair.ofSubset (S : Set M)ᶜ) (2 * c))
    (β : RelativeCohomology ℚ (TopPair.ofSubset (T : Set N)ᶜ) (2 * d))
    (x : P)
    (U : Set M) (hU : U ⊆ e.source) (hUo : IsOpen U) (hxU : a x ∈ U)
    (V : Set N) (hV : V ⊆ f.source) (hVo : IsOpen V) (hxV : b x ∈ V)
    (hα : relativeCohomologyMap ℚ (2 * c) (a3b4_neighborhoodPairMap U S) α =
      chartNormalProjectionCoclass (Fin r → ℂ) c e S hS U hU)
    (hβ : relativeCohomologyMap ℚ (2 * d) (a3b4_neighborhoodPairMap V T) β =
      chartNormalProjectionCoclass (Fin s → ℂ) d f T hT V hV)
    (h : 2 * c + 2 * d = 2 * (c + d)) :
    let E := H.toOpenPartialHomeomorph.trans (a3b5_productChart e f)
    let R := S.preimage a.continuous ⊓ T.preimage b.continuous
    ∃ (hR : ∀ z ∈ E.source, z ∈ (R : Set P) ↔ (E z).2 = 0)
      (W : Set P) (hW : W ⊆ E.source), IsOpen W ∧ x ∈ W ∧
      relativeCohomologyMap ℚ (2 * (c + d)) (a3b4_neighborhoodPairMap W (R : Set P))
        (h ▸ ccm15_relativeCup P (S.preimage a.continuous) (T.preimage b.continuous) (2 * c) (2 * d)
          (relativeCohomologyMap ℚ (2 * c) (ccm17_preimagePair P M a S) α)
          (relativeCohomologyMap ℚ (2 * d) (ccm17_preimagePair P N b T) β)) =
        chartNormalProjectionCoclass (Fin (r + s) → ℂ) (c + d) E (R : Set P) hR W hW := by
  dsimp only
  let E := H.toOpenPartialHomeomorph.trans (a3b5_productChart e f)
  let R := S.preimage a.continuous ⊓ T.preimage b.continuous
  have hR : ∀ z ∈ E.source, z ∈ (R : Set P) ↔ (E z).2 = 0 := by
    intro z hz
    have hh := a3b5_productChart_flatten e f S T hS hT (H z) hz.2
    change (a z ∈ (S : Set M) ∧ b z ∈ (T : Set N)) ↔ (a3b5_productChart e f (H z)).2 = 0
    simpa only [hH, Set.mem_prod] using hh
  let W : Set P := a ⁻¹' U ∩ b ⁻¹' V
  have hW : W ⊆ E.source := by
    intro z hz
    refine ⟨Set.mem_univ _, ?_⟩
    change H z ∈ (a3b5_productChart e f).source
    rw [hH]
    exact ⟨⟨hU hz.1, hV hz.2⟩, Set.mem_univ _⟩
  let F : C(W, Fin c → ℂ) := ⟨fun z => (e (a z)).2,
    (e.continuousOn.comp_continuous (a.continuous.comp continuous_subtype_val)
      (fun z => hU z.2.1)).snd⟩
  let G : C(W, Fin d → ℂ) := ⟨fun z => (f (b z)).2,
    (f.continuousOn.comp_continuous (b.continuous.comp continuous_subtype_val)
      (fun z => hV z.2.2)).snd⟩
  refine ⟨hR, W, hW, (hUo.preimage a.continuous).inter (hVo.preimage b.continuous),
    ⟨hxU, hxV⟩, ?_⟩
  apply a3b5_exteriorCup_local_chart M N P S T a b r s (r + s) c d e f hS hT
    U hU V hV α β hα hβ E hR W hW (fun _ hz => hz.1) (fun _ hz => hz.2)
    F G (fun _ => rfl) (fun _ => rfl) _ h
  intro z
  change Fin.append (e (H z).1).2 (f (H z).2).2 = _
  rw [hH]
  rfl

#print axioms a3b5_productCup_chart
end HodgeLean.Adapters
