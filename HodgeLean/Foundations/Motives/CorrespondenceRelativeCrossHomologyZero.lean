module

public import HodgeLean.Foundations.Motives.CorrespondenceRelativeCrossBoundaryZero
public import HodgeLean.Foundations.Motives.CorrespondenceRelativeCrossEvenBoundary

@[expose] public section

/-! # Relative homology cross products in input degree zero
-/
noncomputable section
open CategoryTheory Limits AlgebraicTopology.Singular
open HodgeLean.Foundations.Singular
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The original cross chains form a morphism of actual short complexes in
input degree zero, including the terminal zero differential. -/
def rightRelativeCrossShortComplexZero (X : TopCat.{0}) (P : TopPair.{0})
    (p : ℕ) (hd : Even (p + 1)) (c : (rationalChains X).X (p + 1))
    (hc : ((rationalChains X).d (p + 1) p).hom c = 0) :
    ((relativeChainFunctor ℚ).obj P).sc 0 ⟶
      ((relativeChainFunctor ℚ).obj (rightProductPair X P)).sc ((p + 1) + 0) :=
  let K := (relativeChainFunctor ℚ).obj P
  let L := (relativeChainFunctor ℚ).obj (rightProductPair X P)
  let F : K.sc' 1 0 0 ⟶ L.sc' ((p + 1) + 1) ((p + 1) + 0) p :=
    { τ₁ := rightRelativeCrossChain X P (p + 1) 1 c
      τ₂ := rightRelativeCrossChain X P (p + 1) 0 c
      τ₃ := 0
      comm₁₂ := by
        apply ModuleCat.hom_ext
        convert rightRelativeCrossChain_boundary_even X P (p + 1) 0 hd (by omega) c
          (by simpa using hc) using 1 <;>
          simp only [relativeBoundary, Nat.add_zero, Nat.zero_add]
        all_goals rfl
      comm₂₃ := by
        rw [comp_zero]
        apply ModuleCat.hom_ext
        convert rightRelativeCrossChain_boundary_zero X P p c hc using 1 <;>
          simp only [relativeBoundary, Nat.add_zero, Nat.zero_add, ModuleCat.hom_zero]
        all_goals rfl }
  (K.isoSc' 1 0 0 (by simp only [ChainComplex.prev, Nat.zero_add]) ChainComplex.next_nat_zero).hom ≫ F ≫
    (L.isoSc' ((p + 1) + 1) ((p + 1) + 0) p
      (by rw [ChainComplex.prev, Nat.add_zero])
      (by rw [Nat.add_zero, ChainComplex.next_nat_succ])).inv

/-- The actual middle cross map is retained at the original terminal degree. -/
theorem rightRelativeCrossShortComplexZero_τ₂ (X : TopCat.{0}) (P : TopPair.{0})
    (p : ℕ) (hd : Even (p + 1)) (c : (rationalChains X).X (p + 1))
    (hc : ((rationalChains X).d (p + 1) p).hom c = 0) :
    (rightRelativeCrossShortComplexZero X P p hd c hc).τ₂ =
      rightRelativeCrossChain X P (p + 1) 0 c := by
  simp [rightRelativeCrossShortComplexZero] <;> cat_disch

/-- Cross actual relative zero-dimensional homology with an original positive
even-degree cycle, in the original product pair. -/
def rightRelativeCrossHomologyZero (X : TopCat.{0}) (P : TopPair.{0})
    (p : ℕ) (hd : Even (p + 1)) (c : (rationalChains X).X (p + 1))
    (hc : ((rationalChains X).d (p + 1) p).hom c = 0) :
    RelativeHomology ℚ P 0 →ₗ[ℚ] RelativeHomology ℚ (rightProductPair X P) ((p + 1) + 0) :=
  (ShortComplex.homologyMap (rightRelativeCrossShortComplexZero X P p hd c hc)).hom

end HodgeLean.Foundations.Motives
