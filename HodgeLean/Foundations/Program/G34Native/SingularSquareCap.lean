module

public import HodgeLean.Foundations.Program.G34Native.SingularSquareBoundary
public import HodgeLean.Foundations.Port.AlgebraicTopology.Singular.Cap.Simplicial

@[expose] public section

/-! # The singular cap of the two ordered square triangles -/
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicTopology AlgebraicTopology.Singular Convexity
namespace HodgeLean.Foundations.Program.G34Native

/-- The cap keeps the actual diagonal and left front edges and their ordered
opposite tails. This detects the front/back and middle-face conventions.
Source: Hatcher, Algebraic Topology, §3.3, the cap formula. -/
theorem singularSquare_cap {X : Type} [TopologicalSpace X]
    (H : C(unitInterval × unitInterval, X))
    (φ : Simplicial.Cochain ℤ (TopCat.toSSet.obj (TopCat.of X)) 1) :
    Simplicial.cap ℤ 1 1 φ (singularSquareChain H) =
      φ (Simplicial.chainOfSimplex ℤ (b3Rest2_pathSimplex (singularSquareDiagonal H))) •
        Simplicial.chainOfSimplex ℤ (b3Rest2_pathSimplex (singularSquareRightReverse H)) +
      φ (Simplicial.chainOfSimplex ℤ (b3Rest2_pathSimplex (singularSquareLeft H))) •
        Simplicial.chainOfSimplex ℤ (b3Rest2_pathSimplex (singularSquareTop H)) := by
  have hf : Simplicial.frontInclusion 1 1 = SimplexCategory.δ (2 : Fin 3) := by
    ext i
    fin_cases i <;> rfl
  have hb : Simplicial.backInclusion 1 1 = SimplexCategory.δ (0 : Fin 3) := by
    ext i
    fin_cases i <;> rfl
  have face (σ : C(Convexity.StdSimplex ℝ (Fin 3), X)) (k : Fin 3) :
      (TopCat.toSSet.obj (TopCat.of X)).map (SimplexCategory.δ k).op
          (b3Rest2_triSimplex σ) = b3Rest2_pathSimplex (hg5_face σ k) :=
    hg5_delta_face σ k
  simp only [singularSquareChain, map_add, Simplicial.cap_chainOfSimplex,
    Simplicial.frontFace, Simplicial.backFace, hf, hb, face,
    singularSquare_first_face, singularSquare_second_face]
  norm_num
  apply congrArg₂ (· + ·)
  all_goals exact (int_smul_eq_zsmul (inferInstance : Module ℤ
    (Simplicial.ChainGroup ℤ (TopCat.toSSet.obj (TopCat.of X)) 1)) _ _)

end HodgeLean.Foundations.Program.G34Native
