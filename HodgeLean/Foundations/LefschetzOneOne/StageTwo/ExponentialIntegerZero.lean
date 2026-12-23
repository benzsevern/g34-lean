module

public import HodgeLean.Foundations.LefschetzOneOne.SequenceDefs
public import Mathlib.CategoryTheory.Adjunction.Additive

@[expose] public section

/-! The literal zero composite in the fixed normalized analytic exponential sequence. -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.Foundations.Analytic
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo

/-- The fixed integral inclusion has zero composite with the actual normalized exponential.
Source: Voisin, Hodge Theory and Complex Algebraic Geometry I, Theorem 11.30. -/
theorem integerInclusion_exponential_zero (X : Over (Spec ↧ℂ)) [IsIntegral X.left]
    [Smooth X.hom] [IsProjective X.hom] : integerInclusion X ≫ exponential X = 0 := by
  let J := Opens.grothendieckTopology (TopCat.of (ComplexPoint X))
  let adj := constantSheafAdj J AddCommGrpCat Limits.isTerminalTop
  let global := (sheafSections J AddCommGrpCat).obj (Opposite.op ⊤)
  let Z := AddCommGrpCat.of ℤ
  let G := unitSheaf (f4_analytification X).atlas.holSheafRing
  let a := AddCommGrpCat.ofHom
    (Int.castAddHom ((f4_analytification X).atlas.holSubring Set.univ))
  have hcomp : a ≫ global.map (exponential X) = 0 := by
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro n
    apply Units.ext
    apply Subtype.ext
    funext x
    change Complex.exp ((2 * Real.pi * Complex.I) * (n : ℂ)) = 1
    rw [mul_comm]
    exact Complex.exp_int_mul_two_pi_mul_I n
  have h := adj.homEquiv_naturality_right_symm a (exponential X)
  change (adj.homEquiv Z G).symm (a ≫ global.map (exponential X)) =
    integerInclusion X ≫ exponential X at h
  rw [← h, hcomp]
  exact adj.homAddEquiv_symm_zero Z G

#print axioms integerInclusion_exponential_zero
end HodgeLean.Foundations.LefschetzOneOne.StageTwo
