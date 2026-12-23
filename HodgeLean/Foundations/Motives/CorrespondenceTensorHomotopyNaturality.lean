module

public import HodgeLean.Foundations.Library.Singular.TensorNaturalHomotopy
public import HodgeLean.Foundations.Library.Singular.ProductInverseTensor

@[expose] public section

/-! # Original naturality of the actual tensor comparison homotopy
-/
noncomputable section
open CategoryTheory Limits
open HodgeLean.Foundations.Singular
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Each degree component of the original tensor acyclic-models homotopy is
natural in the original continuous maps on both factors.
Source: Hatcher, Algebraic Topology, §3.2, acyclic-models uniqueness. -/
theorem tensorNaturalChainHomotopy_naturality
    (F G : ∀ X Y : TopCat.{0}, rationalTensorChains X Y ⟶ rationalTensorChains X Y)
    (hF : ∀ {X X' Y Y' : TopCat.{0}} (f : X ⟶ X') (g : Y ⟶ Y'),
      rationalTensorChainMap f g ≫ F X' Y' = F X Y ≫ rationalTensorChainMap f g)
    (hG : ∀ {X X' Y Y' : TopCat.{0}} (f : X ⟶ X') (g : Y ⟶ Y'),
      rationalTensorChainMap f g ≫ G X' Y' = G X Y ≫ rationalTensorChainMap f g)
    (h₀ : ∀ X Y : TopCat.{0}, (F X Y).f 0 = (G X Y).f 0)
    {X X' Y Y' : TopCat.{0}} (f : X ⟶ X') (g : Y ⟶ Y') (i j : ℕ) :
    (rationalTensorChainMap f g).f i ≫
        (tensorNaturalChainHomotopy F G hF hG h₀ X' Y').hom i j =
      (tensorNaturalChainHomotopy F G hF hG h₀ X Y).hom i j ≫
        (rationalTensorChainMap f g).f j := by
  by_cases hij : i + 1 = j
  · subst j
    simp only [tensorNaturalChainHomotopy, dif_pos rfl]
    apply ModuleCat.hom_ext
    exact (tensorHomotopyStages F G hF hG h₀ i).naturality f g
  · simp only [tensorNaturalChainHomotopy, dif_neg hij, comp_zero, zero_comp]

/-- The actual tensor comparison inverse homotopy preserves the original
subspace tensor chains by its original naturality square.
Source: Hatcher, Algebraic Topology, §3.2, Eilenberg--Zilber comparison. -/
theorem tensorComparisonHomotopy_naturality
    {X X' Y Y' : TopCat.{0}} (f : X ⟶ X') (g : Y ⟶ Y') (i j : ℕ) :
    (rationalTensorChainMap f g).f i ≫ (tensorComparisonHomotopy X' Y').hom i j =
      (tensorComparisonHomotopy X Y).hom i j ≫ (rationalTensorChainMap f g).f j := by
  unfold tensorComparisonHomotopy
  apply tensorNaturalChainHomotopy_naturality

end HodgeLean.Foundations.Motives
