module

public import HodgeLean.Foundations.Motives.CorrespondenceExteriorPort.NormalConeB5NormalPairs
public import HodgeLean.Foundations.Motives.CorrespondenceExteriorPort.NormalConeB5Defs

@[expose] public section

/-! # Exterior product normalization helpers
-/


noncomputable section
namespace HodgeLean.Adapters
open CategoryTheory TopologicalSpace AlgebraicTopology.Singular HodgeLean.RealDefs

set_option maxHeartbeats 400000 in
set_option backward.isDefEq.respectTransparency false in

theorem a3b5_pullback_of_normalized_restriction (M N : TopCat.{0}) (S : Closeds M)
    (r c : ℕ) (e : OpenPartialHomeomorph M ((Fin r → ℂ) × (Fin c → ℂ)))
    (hS : ∀ y ∈ e.source, y ∈ (S : Set M) ↔ (e y).2 = 0)
    (W : Set M) (hW : W ⊆ e.source)
    (α : RelativeCohomology ℚ (TopPair.ofSubset (S : Set M)ᶜ) (2 * c))
    (hα : relativeCohomologyMap ℚ (2 * c) (a3b4_neighborhoodPairMap W S) α =
      chartNormalProjectionCoclass (Fin r → ℂ) c e S hS W hW)
    (f : C(N, M)) (hf : ∀ z, f z ∈ W) (F : C(N, Fin c → ℂ))
    (hF : ∀ z, F z = (e (f z)).2) :
    relativeCohomologyMap ℚ (2 * c) (ccm17_preimagePair N M f S) α =
      relativeCohomologyMap ℚ (2 * c)
        (TopPair.ofSubsetHom (B := ({0} : Set (Fin c → ℂ))ᶜ) (TopCat.ofHom F)
          (fun z (hz : z ∈ ((S.preimage f.continuous : Closeds N) : Set N)ᶜ) h0 =>
            hz ((hS (f z) (hW (hf z))).mpr ((hF z).symm.trans h0))))
        (normalizedPointCoclass c) := by
  let k : TopPair.ofSubset (((S.preimage f.continuous : Closeds N) : Set N)ᶜ) ⟶
      neighborhoodSupportComplementPair W S :=
    TopPair.ofSubsetHom
      (TopCat.ofHom ⟨fun z => (⟨f z, hf z⟩ : W), f.continuous.subtype_mk _⟩)
      (fun _ hz => hz)
  have hk : k ≫ a3b4_neighborhoodPairMap W S = ccm17_preimagePair N M f S := rfl
  rw [← hk, relativeCohomologyMap_comp, LinearMap.comp_apply, hα,
    chartNormalProjectionCoclass, ← LinearMap.comp_apply, ← relativeCohomologyMap_comp]
  change relativeCohomologyMap ℚ (2 * c) _ (normalizedPointCoclass c) = _
  apply congrArg (fun j : TopPair.ofSubset (((S.preimage f.continuous : Closeds N) : Set N)ᶜ) ⟶
      puncturedPair ℂ c => relativeCohomologyMap ℚ (2 * c) j (normalizedPointCoclass c))
  apply MorphismProperty.Arrow.Hom.ext
  · ext z
    exact Subtype.ext (hF z.1).symm
  · ext z
    exact (hF z).symm

#print axioms a3b5_pullback_of_normalized_restriction
end HodgeLean.Adapters
