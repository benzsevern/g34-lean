module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.RawOneCoboundaryFaces
public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.LogarithmicTriangleIdentity
public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.LogarithmicRawOneCochain
public import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj

@[expose] public section

/-! The actual logarithmic singular one-cochain has zero raw differential. -/
noncomputable section
set_option maxHeartbeats 200000
open CategoryTheory AlgebraicTopology.Singular TopologicalSpace Convexity
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo

/-- The actual raw rational logarithmic one-cochain of every continuous punctured-plane function has zero raw singular coboundary.
Source: Bredon, Sheaf Theory, III.1; Hatcher, Algebraic Topology, Proposition 1.33. -/
theorem logarithmicRawOneCochain_coboundary (T : TopCat.{0}) (U : Opens T)
    (u : C(U, {z : ℂ // z ≠ 0})) :
    (singularCochainCoboundary ℚ T 1).app (Opposite.op U)
      (logarithmicRawOneCochain T U u) = 0 := by
  apply (singularCochainEquivSimplexFunction ℚ T (Opposite.op U) 2).injective
  funext σ
  change singularCochainToSimplexFunction ℚ T (Opposite.op U) 2
    ((singularCochainCoboundary ℚ T 1).app (Opposite.op U)
      (logarithmicRawOneCochain T U u)) σ = 0
  rw [rawOneCoboundary_faces, logarithmicRawOneCochain_eval,
    logarithmicRawOneCochain_eval, logarithmicRawOneCochain_eval]
  let s := TopCat.toSSetObjEquiv ((Opens.toTopCat T).obj U)
    (Opposite.op (SimplexCategory.mk 2)) σ
  have h (i : Fin 3) :
      TopCat.toSSetObjEquiv ((Opens.toTopCat T).obj U)
        (Opposite.op (SimplexCategory.mk 1))
        ((TopCat.toSSet.obj ((Opens.toTopCat T).obj U)).δ i σ) =
      s.comp (triangleEdge i) := by
    ext z
    exact TopCat.toSSetObjEquiv_δ_apply σ i z
  rw [h 0, h 1, h 2]
  exact logarithmicSimplexValue_triangle u s

#print axioms logarithmicRawOneCochain_coboundary
end HodgeLean.Foundations.LefschetzOneOne.StageTwo
