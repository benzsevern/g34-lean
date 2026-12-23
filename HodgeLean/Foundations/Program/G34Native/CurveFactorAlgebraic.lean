module

public import HodgeLean.Foundations.Program.G34Native.CurveFactorData
public import HodgeLean.Foundations.Program.PrymSelectedRealizationProofsInterfaces

@[expose] public section

/-! # The quadratic operator of a curve factor is algebraic

The Weil operator `W.J` of `CurveFactorData.fiber` is the pullback on rational `H¹` of an
algebraic endomorphism of the factor.
-/

set_option maxHeartbeats 400000
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.RealDefs HodgeLean.Adapters HodgeLean.Papers
open HodgeLean.Foundations HodgeLean.Foundations.Symplectic
open scoped TensorProduct CategoryTheory.MonObj
namespace HodgeLean.Foundations.Program.G34Native

variable {G : Type} [Group G] [Fintype G] {r : ℕ} (D : GaloisCurveCover G r)
local instance : Module.Finite ℤ (b3_periodLattice ℂ D.C) := curvePeriodsFinite D
local instance : Module.Free ℤ (b3_periodLattice ℂ D.C) := curvePeriodsFree D

/-- The Weil operator of the curve factor is the rational `H¹` pullback of an algebraic
endomorphism: the factor is a `b63g2_sixfold` whose `W.J` is the model operator of the
filtration-preserving lattice map `B.operator`, and `g32x_exists_end_of_filtration` realizes it.
Source: Birkenhake–Lange, Complex Abelian Varieties, 2nd ed. (2004), Theorem 4.5.1 and §1.2;
G34 v1.5, Lemma 3.3 (citation not checked against the text). -/
theorem CurveFactorData.quadratic_algebraic (B : CurveFactorData D) :
    ∃ f : AbelianEnd (B.fiber D).X, homPullback f.hom 1 = (B.fiber D).W.J := by
  letI := eigenLatticeFinite (b4_groupEnd ℂ (C := D.C) B.coefficient) B.denominator
  letI := eigenLatticeFree (b4_groupEnd ℂ (C := D.C) B.coefficient) B.denominator
  apply g32x_exists_end_of_filtration
  apply b63g_modelMap_filtration
  exact B.operator_preserves D

#print axioms CurveFactorData.quadratic_algebraic

end HodgeLean.Foundations.Program.G34Native
