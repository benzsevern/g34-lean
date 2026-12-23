module

public import HodgeLean.Foundations.Motives.CorrespondenceProductSupportEnlargement

@[expose] public section

/-! # Actual singular product trace with its original target support
-/
noncomputable section
open CategoryTheory AlgebraicTopology.Singular
open HodgeLean.Foundations.Singular
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- An actual product class supported above the specified target support has
an actual supported trace on that target, including arbitrary complements.
Source: Hatcher, Algebraic Topology, §§3.1 and 3.2. -/
theorem singularProductTrace_supported (X Y : TopCat.{0})
    (hX : ∀ i : ℕ, Module.Finite ℚ (Cohomology ℚ X i)) (d k : ℕ)
    (τ : Cohomology ℚ X d →ₗ[ℚ] ℚ) (T : Set (X × Y)) (S : Set Y)
    (h : ∀ x ∈ T, x.2 ∈ S)
    (β : RelativeCohomology ℚ (TopPair.ofSubset (X := TopCat.of (X × Y)) Tᶜ) (d + k)) :
    ∃ γ : RelativeCohomology ℚ (TopPair.ofSubset (X := Y) Sᶜ) k,
      relativeCohomologyToAbsolute ℚ (TopPair.ofSubset (X := Y) Sᶜ) k γ = singularProductTrace X Y hX d k τ
        (relativeCohomologyToAbsolute ℚ (TopPair.ofSubset (X := TopCat.of (X × Y)) Tᶜ) (d + k) β) := by
  let F := productSupportEnlargement X Y T S h
  obtain ⟨γ, hγ⟩ := singularProductTrace_relative_lift X
    (TopPair.ofSubset (X := Y) Sᶜ) hX d k τ (relativeCohomologyMap ℚ (d + k) F β)
  refine ⟨γ, hγ.trans ?_⟩
  congr 1
  rw [relativeCohomologyToAbsolute_map]
  exact congrArg (fun L => L (relativeCohomologyToAbsolute ℚ (TopPair.ofSubset (X := TopCat.of (X × Y)) Tᶜ) (d + k) β))
    (cohomologyMap_id ℚ (TopCat.of (X × Y)) (d + k))

end HodgeLean.Foundations.Motives
