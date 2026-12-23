module

public import HodgeLean.Foundations.Library.Singular.ProductNaturalHomotopy
public import HodgeLean.Foundations.Library.Singular.ProductInverseProduct

@[expose] public section

/-! # Original naturality of the actual product comparison homotopy
-/
noncomputable section
open CategoryTheory Limits
open HodgeLean.Foundations.Singular
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Each degree component of the original product acyclic-models homotopy is
natural in the original continuous maps on both factors.
Source: Hatcher, Algebraic Topology, §3.2, acyclic-models uniqueness. -/
theorem productNaturalChainHomotopy_naturality
    (F G : ∀ X Y : TopCat.{0}, rationalProductChains X Y ⟶ rationalProductChains X Y)
    (hF : ∀ {X X' Y Y' : TopCat.{0}} (f : X ⟶ X') (g : Y ⟶ Y'),
      rationalProductChainMap f g ≫ F X' Y' = F X Y ≫ rationalProductChainMap f g)
    (hG : ∀ {X X' Y Y' : TopCat.{0}} (f : X ⟶ X') (g : Y ⟶ Y'),
      rationalProductChainMap f g ≫ G X' Y' = G X Y ≫ rationalProductChainMap f g)
    (h₀ : ∀ X Y : TopCat.{0}, (F X Y).f 0 = (G X Y).f 0)
    {X X' Y Y' : TopCat.{0}} (f : X ⟶ X') (g : Y ⟶ Y') (i j : ℕ) :
    (rationalProductChainMap f g).f i ≫
        (productNaturalChainHomotopy F G hF hG h₀ X' Y').hom i j =
      (productNaturalChainHomotopy F G hF hG h₀ X Y).hom i j ≫
        (rationalProductChainMap f g).f j := by
  by_cases hij : i + 1 = j
  · subst j
    simp only [productNaturalChainHomotopy, dif_pos rfl]
    apply ModuleCat.hom_ext
    exact (productHomotopyStages F G hF hG h₀ i).naturality f g
  · simp only [productNaturalChainHomotopy, dif_neg hij, comp_zero, zero_comp]

/-- The actual product comparison inverse homotopy retains the original
naturality square for continuous maps of both factors.
Source: Hatcher, Algebraic Topology, §3.2, Eilenberg--Zilber comparison. -/
theorem productComparisonHomotopy_naturality
    {X X' Y Y' : TopCat.{0}} (f : X ⟶ X') (g : Y ⟶ Y') (i j : ℕ) :
    (rationalProductChainMap f g).f i ≫ (productComparisonHomotopy X' Y').hom i j =
      (productComparisonHomotopy X Y).hom i j ≫ (rationalProductChainMap f g).f j := by
  unfold productComparisonHomotopy
  apply productNaturalChainHomotopy_naturality

end HodgeLean.Foundations.Motives
