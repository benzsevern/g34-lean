module

public import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Sheaf.CochainDescent
public import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj

@[expose] public section

/-! Literal vertex points of the actual singular one-simplex faces. -/
noncomputable section
set_option maxHeartbeats 200000
open CategoryTheory AlgebraicTopology.Singular Convexity TopologicalSpace
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo

/-- The actual singular zero-face point is the corresponding retained geometric vertex.
Source: Mathlib TopCat.toSSetObjEquiv_δ_apply. -/
theorem singularOneSimplex_face_vertex (T : TopCat.{0}) (U : Opens T)
    (σ : OpenSimplex T (Opposite.op U) 1) (i : Fin 2) :
    TopCat.toSSetObj₀Equiv
        ((TopCat.toSSet.obj ((Opens.toTopCat T).obj U)).δ i σ) =
      (TopCat.toSSetObjEquiv ((Opens.toTopCat T).obj U)
        (Opposite.op (SimplexCategory.mk 1)) σ) (StdSimplex.single (i.succAbove 0)) := by
  change (TopCat.toSSetObjEquiv _ _
    ((TopCat.toSSet.obj ((Opens.toTopCat T).obj U)).δ i σ)) default = _
  rw [TopCat.toSSetObjEquiv_δ_apply]
  rw [show (default : StdSimplex ℝ (Fin 1)) = StdSimplex.single 0 from Subsingleton.elim _ _,
    StdSimplex.map_single]

#print axioms singularOneSimplex_face_vertex
end HodgeLean.Foundations.LefschetzOneOne.StageTwo
