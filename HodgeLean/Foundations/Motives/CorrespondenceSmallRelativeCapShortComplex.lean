module

public import HodgeLean.Foundations.Motives.CorrespondenceSmallRelativeCapBoundary

@[expose] public section

/-! # Actual small-relative cap as a morphism of short complexes
-/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicTopology.Singular HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The actual three-degree cap morphism on the original complement-small
quotient, with target degree zero and the original adjacent sign.
Source: Hatcher, Algebraic Topology, §3.3, cap boundary formula. -/
def smallRelativeCapShortComplexHomZero (X : TopCat.{0}) (S T : Set X) (p : ℕ)
    (u : RelativeCochain ℚ (TopPair.ofSubset (X := X) Sᶜ) p)
    (hu : relativeCoboundary ℚ (TopPair.ofSubset (X := X) Sᶜ) p u = 0) :
    (ccm14_smallRelativeComplex X S T).sc' (p + 1) p ((ComplexShape.down ℕ).next p) ⟶
      ((relativeChainFunctor ℚ).obj (TopPair.ofSubset (X := X) Tᶜ)).sc' 1 0 0 := by
  let s : ℚ := (-1 : ℚ) ^ p
  have hs : s * s = 1 := by
    dsimp only [s]
    rw [← pow_add, (Even.add_self p).neg_one_pow]
  refine { τ₁ := ModuleCat.ofHom (s • smallRelativeCap X S T p 1 u)
           τ₂ := ModuleCat.ofHom (smallRelativeCap X S T p 0 u)
           τ₃ := 0
           comm₁₂ := ?_
           comm₂₃ := ?_ }
  · ext c
    change relativeBoundary ℚ (TopPair.ofSubset (X := X) Tᶜ) 0
      (s • smallRelativeCap X S T p 1 u c) =
      smallRelativeCap X S T p 0 u ((ccm14_smallRelativeComplex X S T).d (p + 1) p c)
    rw [map_smul]
    have h := smallRelativeCap_boundary X S T p 0 u hu c
    simpa [s, hs, smul_smul] using congrArg (fun z => s • z) h
  · change ModuleCat.ofHom (smallRelativeCap X S T p 0 u) ≫
      ((relativeChainFunctor ℚ).obj (TopPair.ofSubset (X := X) Tᶜ)).d 0 0 = _ ≫ 0
    rw [((relativeChainFunctor ℚ).obj (TopPair.ofSubset (X := X) Tᶜ)).shape 0 0 (by simp),
      comp_zero, comp_zero]

#print axioms smallRelativeCapShortComplexHomZero
end HodgeLean.Foundations.Motives
