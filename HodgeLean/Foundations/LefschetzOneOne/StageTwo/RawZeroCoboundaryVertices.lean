module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.RawZeroCoboundaryFaces
public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.SingularOneSimplexVertices

@[expose] public section

/-! The actual singular zero-cochain coboundary as a literal endpoint difference. -/
noncomputable section
set_option maxHeartbeats 200000
open CategoryTheory AlgebraicTopology.Singular TopologicalSpace Convexity
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo

/-- The actual raw coboundary of a pointwise function is its vertex-one value minus its vertex-zero value.
Source: Bredon, Sheaf Theory, III.1; Mathlib SSet.ιChainComplex_d. -/
theorem rawZeroCoboundary_vertices (T : TopCat.{0}) (U : Opens T) (f : U → ℚ)
    (σ : OpenSimplex T (Opposite.op U) 1) :
    let s := TopCat.toSSetObjEquiv ((Opens.toTopCat T).obj U)
      (Opposite.op (SimplexCategory.mk 1)) σ
    singularCochainToSimplexFunction ℚ T (Opposite.op U) 1
        ((singularCochainCoboundary ℚ T 0).app (Opposite.op U)
          (singularZeroCochainOfFunction ℚ T (Opposite.op U) f)) σ =
      f (s (StdSimplex.single 1)) - f (s (StdSimplex.single 0)) := by
  rw [rawZeroCoboundary_faces]
  let ψ : OpenSimplex T (Opposite.op U) 0 → ℚ := f ∘ TopCat.toSSetObj₀Equiv
  change singularCochainToSimplexFunction ℚ T (Opposite.op U) 0
      (singularCochainOfSimplexFunction ℚ T (Opposite.op U) 0 ψ)
        ((TopCat.toSSet.obj ((Opens.toTopCat T).obj U)).δ 0 σ) -
    singularCochainToSimplexFunction ℚ T (Opposite.op U) 0
      (singularCochainOfSimplexFunction ℚ T (Opposite.op U) 0 ψ)
        ((TopCat.toSSet.obj ((Opens.toTopCat T).obj U)).δ 1 σ) = _
  erw [singularCochainToSimplexFunction_ofFunction]
  change f (TopCat.toSSetObj₀Equiv
      ((TopCat.toSSet.obj ((Opens.toTopCat T).obj U)).δ 0 σ)) -
    f (TopCat.toSSetObj₀Equiv
      ((TopCat.toSSet.obj ((Opens.toTopCat T).obj U)).δ 1 σ)) = _
  rw [singularOneSimplex_face_vertex, singularOneSimplex_face_vertex]
  rfl

#print axioms rawZeroCoboundary_vertices
end HodgeLean.Foundations.LefschetzOneOne.StageTwo
