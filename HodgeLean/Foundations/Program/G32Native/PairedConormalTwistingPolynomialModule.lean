module

public import HodgeLean.Foundations.Program.G32Native.PairedConormalTwistingGlobal
public import HodgeLean.Foundations.Program.G32Native.PairedConormalPolynomialZeroEquiv
public import HodgeLean.Ported.NYLL.SchemeTheory.Cohomology.Cech.ProjSpaceCechGradedModuleHEquivFD
public import HodgeLean.Foundations.Library.ProjectiveTwisting.PairedConormalTwistingPolynomialModule

@[expose] public section

/-! # The module of actual global twisting sections -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory AlgebraicGeometry ProjSpaceCech
open AlgebraicCurves.Cohomology.Cech.Proofs.ProjSpaceCech_Twist_finite_cohomology.ProjSpaceCech
open scoped ProjSpaceCech.Twist
namespace HodgeLean.Foundations.Program.G32Native
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] GradedModule.acg GradedModule.modR GradedModule.Frac.setoid
  GradedModule.sec.instAddCommGroup GradedModule.sec.instModule
  GradedModule.H.addCommGroup GradedModule.H.module

end HodgeLean.Foundations.Program.G32Native
