module

public import HodgeLean.Foundations.Library.Families.SquareZeroOrderedMatchingFramesProofs

/-! # Ordered affine covers carrying a fixed reduction comparison

An ordered finite affine refinement retains the frames and their prescribed comparison
by restriction. The result applies to the reduction in the inversion norm argument.
-/

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

universe u

namespace HodgeLean.Foundations.Library.Families.SquareZeroOrderedMatchingFrames

open WeilModuliSmallLiftLineObstruction

/-- On a quasi-compact scheme, a finite ordered affine refinement carries the given frames
and their comparison under pullback.
Source: Stacks Project (2026), Lemma 26.11.2 (Tag 01IT) for the affine-open basis. -/
public theorem exists_orderedAffineCover_refining_matchingFrames
    {X X₀ : Scheme.{u}} [CompactSpace X] (r : X₀ ⟶ X)
    {I : Type u} {U : I → X.Opens} (hU : iSup U = ⊤)
    {M N : X.Modules} {m : ∀ i, Γ(M, U i)} {n : ∀ i, Γ(N, U i)}
    (hm : ∀ i, Scheme.Modules.IsFrameOn (m i) (U i))
    (hn : ∀ i, Scheme.Modules.IsFrameOn (n i) (U i))
    (e₀ : (Scheme.Modules.pullback r).obj M ≅ (Scheme.Modules.pullback r).obj N)
    (he₀ : ∀ i, e₀.hom.app (r ⁻¹ᵁ U i) (pullbackSection r (m i)) = pullbackSection r (n i)) :
    ∃ (K : X.OrderedAffineCover) (chart : K.ι → I) (h : ∀ a, K.U a ≤ U (chart a)),
      let m' (a : K.ι) := M.presheaf.map (homOfLE (h a)).op (m (chart a))
      let n' (a : K.ι) := N.presheaf.map (homOfLE (h a)).op (n (chart a))
      (∀ a, Scheme.Modules.IsFrameOn (m' a) (K.U a)) ∧
      (∀ a, Scheme.Modules.IsFrameOn (n' a) (K.U a)) ∧
      (∀ a, e₀.hom.app (r ⁻¹ᵁ K.U a) (pullbackSection r (m' a)) =
        pullbackSection r (n' a)) :=
  exists_orderedAffineCover_refining_matchingFrames_aux r hU hm hn e₀ he₀

#print axioms exists_orderedAffineCover_refining_matchingFrames

end HodgeLean.Foundations.Library.Families.SquareZeroOrderedMatchingFrames
