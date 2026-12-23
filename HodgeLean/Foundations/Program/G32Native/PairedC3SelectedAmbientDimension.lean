module

public import HodgeLean.Foundations.Program.G32Native.PairedC3SelectedRestrictions
public import HodgeLean.Foundations.Program.SchoenCycleC2TowerDimensionHelpers

@[expose] public section

/-! # The smooth dimension of the actual retained ambient tower -/
noncomputable section
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory AlgebraicGeometry
namespace HodgeLean.Foundations.Program.ResidueSelected
open HodgeLean.Foundations.Library.JointSelected
attribute [local instance] JointSelectedPrefix.inst1 JointSelectedPrefix.inst2 JointSelectedPrefix.inst3 JointSelectedPrefix.inst4 JointSelectedPrefix.inst5 JointSelectedPrefix.inst6 JointSelectedPrefix.inst7 JointSelectedPrefix.inst8 JointSelectedPrefix.inst9 JointSelectedPrefix.inst10 JointSelectedPrefix.inst11 JointSelectedPrefix.inst12 JointSelectedPrefix.inst13 JointSelectedPrefix.inst14 JointSelectedPrefix.inst15 JointSelectedPrefix.inst16 JointSelectedPrefix.inst17 JointSelectedPrefix.inst18 JointSelectedPrefix.inst19 JointSelectedPrefix.inst25 JointSelectedPrefix.inst26 JointSelectedPrefix.inst27 JointSelectedPrefix.inst28 JointSelectedPrefix.inst29
attribute [local instance] JointSelectedBase.inst20 JointSelectedBase.inst21 JointSelectedBase.inst22 JointSelectedBase.inst23 JointSelectedBase.inst24



/-- Every actual retained ambient stage is smooth of relative dimension 2k.
Source: Schoen, Compositio Mathematica 65 (1988), Lemma 2.2;
Hartshorne, Algebraic Geometry, III.10. -/
theorem paired_c3_selected_ambient_relative_dimension
    {J : Over (Spec ↧ℂ)} [GrpObj J] [IsCommMonObj J]
    [IsIntegral J.left] [Smooth J.hom] [IsProjective J.hom]
    {aut : g32p_G → (J ⟶ J)} {S : g32p_Supplier}
    (R : JointSelectedPrefix J aut S) (P : JointSelectedOrientedPositiveData R)
    (i : Fin (R.r + 1)) :
    SmoothOfRelativeDimension (2 * R.P.k) (P.T.B i).hom := by
  have hdim := s2e_retained_tower_dimension R.Z R.B₀ R.hdimZ (R.h + 1) R.r
    R.γ R.hγsurj P.T.B P.T.e₀ P.T.b P.T.D P.T.hcartier P.T.hblowup i
  have h := (inferInstance : SmoothOfRelativeDimension
    (TopologicalSpace.dim (P.T.B i).left) (P.T.B i).hom)
  simpa only [hdim, R.hselected] using h

#print axioms paired_c3_selected_ambient_relative_dimension
end HodgeLean.Foundations.Program.ResidueSelected
