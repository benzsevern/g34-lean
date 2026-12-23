module

public import HodgeConjecture.Definitions.AlgebraicTopology.LocalHomology.FundamentalClass

@[expose] public section

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicTopology.Singular
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo

/-- The retained alternating face chain of the standard real normal simplex, inside the punctured space.
Source: HodgeConjecture standardSubspaceFaceChain and standardAmbientSimplexChain_boundary. -/
def standardNormalBoundaryChain (R : Type) [CommRing R] (n : ℕ) :
    ModuleCat.of R R ⟶ ((chainPairFunctor R).obj (puncturedPair ℝ (n + 1))).left.X n :=
  ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • standardSubspaceFaceChain R n i

/-- Inclusion carries the actual normal boundary chain to the boundary of the specified ambient simplex.
Source: HodgeConjecture standardFaceChain_inclusion and standardAmbientSimplexChain_boundary. -/
theorem standardNormalBoundaryChain_inclusion (R : Type) [CommRing R] (n : ℕ) :
    standardNormalBoundaryChain R n ≫
      ((chainPairFunctor R).obj (puncturedPair ℝ (n + 1))).hom.f n =
      standardAmbientSimplexChain R (n + 1) ≫
        ((chainPairFunctor R).obj (puncturedPair ℝ (n + 1))).right.d (n + 1) n := by
  simp only [standardNormalBoundaryChain, Preadditive.sum_comp, Preadditive.zsmul_comp,
    standardFaceChain_inclusion, standardAmbientSimplexChain_boundary]

/-- The retained normal boundary is an actual cycle in the punctured space, in every positive degree.
Source: Bredon, Sheaf Theory, III.1; the singular chain differential squares to zero. -/
theorem standardNormalBoundaryChain_boundary (R : Type) [CommRing R] (n : ℕ) :
    standardNormalBoundaryChain R (n + 1) ≫
      ((chainPairFunctor R).obj (puncturedPair ℝ (n + 2))).left.d (n + 1) n = 0 := by
  let f := ((chainPairFunctor R).obj (puncturedPair ℝ (n + 2))).hom
  haveI : IsSplitMono (f.f n) := relativeChainMap_isSplitMono R _ n
  apply (cancel_mono (f.f n)).mp
  rw [Category.assoc, ← f.comm (n + 1) n, ← Category.assoc,
    standardNormalBoundaryChain_inclusion, Category.assoc,
    HomologicalComplex.d_comp_d, comp_zero, zero_comp]

#print axioms standardNormalBoundaryChain_boundary
#print axioms standardNormalBoundaryChain_inclusion
end HodgeLean.Foundations.LefschetzOneOne.StageTwo
