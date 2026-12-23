module

public import HodgeLean.Foundations.Library.ChernWhitney.ZeroSection
public import HodgeConjecture.Definitions.AlgebraicTopology.Singular.RelativeCochainCone

@[expose] public section

/-! # Restriction of supported classes away from their support -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory AlgebraicTopology.Singular
namespace HodgeLean.Foundations.Library.ChernWhitney

/-- A relative class restricts to zero on the subspace of the pair.
Source: Hatcher, Algebraic Topology, §3.1, cohomology of pairs. -/
theorem relative_restriction_zero (P : TopPair) (n : ℕ)
    (u : RelativeCohomology ℚ P n) :
    cohomologyMap ℚ n P.map (relativeCohomologyToAbsolute ℚ P n u) = 0 := by
  have h := congrArg (fun f => HomologicalComplex.homologyMap f n)
    (relativeDualCochainShortComplexNat ℚ P).zero
  rw [HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_zero] at h
  exact ConcreteCategory.congr_hom h u

/-- Pullback along a continuous map missing the support is zero.
Source: Milnor–Stasheff, Characteristic Classes, §9, Euler class. -/
theorem forgetSupport_pullback_zero {X Y : TopCat} (Z : Set Y)
    (f : X ⟶ Y) (hf : ∀ x, f x ∉ Z) (n : ℕ)
    (u : CohomologyWithSupport ℚ Y Z n) :
    cohomologyMap ℚ n f (forgetSupport ℚ Y Z n u) = 0 := by
  let g : X ⟶ TopCat.of (Zᶜ : Set Y) := TopCat.ofHom
    ⟨fun x => ⟨f x, hf x⟩, f.hom.continuous.subtype_mk _⟩
  have hfg : g ≫ (TopPair.ofSubset Zᶜ).map = f := rfl
  have h := LinearMap.congr_fun
    (cohomologyMap_comp ℚ n g (TopPair.ofSubset Zᶜ).map)
    (forgetSupport ℚ Y Z n u)
  have hz := relative_restriction_zero (TopPair.ofSubset Zᶜ) n u
  change cohomologyMap ℚ n (TopPair.ofSubset Zᶜ).map
    (forgetSupport ℚ Y Z n u) = 0 at hz
  change cohomologyMap ℚ n (g ≫ (TopPair.ofSubset Zᶜ).map)
    (forgetSupport ℚ Y Z n u) =
      cohomologyMap ℚ n g (cohomologyMap ℚ n (TopPair.ofSubset Zᶜ).map
        (forgetSupport ℚ Y Z n u)) at h
  rw [hz, map_zero, hfg] at h
  exact h


end HodgeLean.Foundations.Library.ChernWhitney
