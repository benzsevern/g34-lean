module

public import HodgeLean.Foundations.Motives.CorrespondenceSmallRelativeCapShortComplex

@[expose] public section

/-! # Actual small-relative cap in positive target degree
-/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicTopology.Singular HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The actual three-degree cap morphism on the original complement-small
quotient in every positive target degree, with both adjacent signs retained.
Source: Hatcher, Algebraic Topology, §3.3, cap boundary formula. -/
def smallRelativeCapShortComplexHomSucc (X : TopCat.{0}) (S T : Set X) (p q : ℕ)
    (u : RelativeCochain ℚ (TopPair.ofSubset (X := X) Sᶜ) p)
    (hu : relativeCoboundary ℚ (TopPair.ofSubset (X := X) Sᶜ) p u = 0) :
    (ccm14_smallRelativeComplex X S T).sc' (p + (q + 2)) (p + (q + 1)) (p + q) ⟶
      ((relativeChainFunctor ℚ).obj (TopPair.ofSubset (X := X) Tᶜ)).sc' (q + 2) (q + 1) q := by
  let s : ℚ := (-1 : ℚ) ^ p
  have hs : s * s = 1 := by
    dsimp only [s]
    rw [← pow_add, (Even.add_self p).neg_one_pow]
  refine { τ₁ := ModuleCat.ofHom (s • smallRelativeCap X S T p (q + 2) u)
           τ₂ := ModuleCat.ofHom (smallRelativeCap X S T p (q + 1) u)
           τ₃ := ModuleCat.ofHom (s • smallRelativeCap X S T p q u)
           comm₁₂ := ?_
           comm₂₃ := ?_ }
  · ext c
    change relativeBoundary ℚ (TopPair.ofSubset (X := X) Tᶜ) (q + 1)
      (s • smallRelativeCap X S T p (q + 2) u c) =
      smallRelativeCap X S T p (q + 1) u
        ((ccm14_smallRelativeComplex X S T).d (p + (q + 2)) (p + (q + 1)) c)
    rw [map_smul]
    have h := smallRelativeCap_boundary X S T p (q + 1) u hu c
    simpa [s, hs, smul_smul] using congrArg (fun z => s • z) h
  · ext c
    exact smallRelativeCap_boundary X S T p q u hu c

#print axioms smallRelativeCapShortComplexHomSucc
end HodgeLean.Foundations.Motives
