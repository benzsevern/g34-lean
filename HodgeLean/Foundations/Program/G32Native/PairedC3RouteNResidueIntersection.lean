module

public import HodgeLean.Foundations.Program.G32Native.PairedC3SelectedRestrictions
public import HodgeLean.Foundations.Program.G32Native.PairedResidualIntersectionIdentification

@[expose] public section

/-! # The actual retained intersection is the specified residue hyperplane -/
noncomputable section
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory AlgebraicGeometry
namespace HodgeLean.Foundations.Program.G32Native
open HodgeLean.Foundations.Library.JointSelected
open HodgeLean.Foundations.Program HodgeLean.Foundations.Program.ResidueSelected
attribute [local instance] JointSelectedPrefix.inst1 JointSelectedPrefix.inst2 JointSelectedPrefix.inst3 JointSelectedPrefix.inst4 JointSelectedPrefix.inst5 JointSelectedPrefix.inst6 JointSelectedPrefix.inst7 JointSelectedPrefix.inst8 JointSelectedPrefix.inst9 JointSelectedPrefix.inst10 JointSelectedPrefix.inst11 JointSelectedPrefix.inst12 JointSelectedPrefix.inst13 JointSelectedPrefix.inst14 JointSelectedPrefix.inst15 JointSelectedPrefix.inst16 JointSelectedPrefix.inst17 JointSelectedPrefix.inst18 JointSelectedPrefix.inst19 JointSelectedPrefix.inst25 JointSelectedPrefix.inst26 JointSelectedPrefix.inst27 JointSelectedPrefix.inst28 JointSelectedPrefix.inst29
attribute [local instance] JointSelectedBase.inst20 JointSelectedBase.inst21 JointSelectedBase.inst22 JointSelectedBase.inst23 JointSelectedBase.inst24

/-- The actual total-transform residual intersection has the specified
reduced hyperplane scheme structure and retains its original immersion.
Source: Schoen, Compositio Mathematica 65 (1988), Sublemma 2.7;
Hartshorne, Algebraic Geometry, II.7.13. -/
theorem paired_c3_route_n_residue_intersection
    {J : Over (Spec ↧ℂ)} [GrpObj J] [IsCommMonObj J]
    [IsIntegral J.left] [Smooth J.hom] [IsProjective J.hom]
    {aut : g32p_G → (J ⟶ J)} {S : g32p_Supplier}
    (R : JointSelectedPrefix J aut S) (P : JointSelectedOrientedPositiveData R)
    (i : Fin R.r) :
    letI := P.C.sliceImmersion i.succ
    let E := (P.T.D i.castSucc ⟨2 * i.val, by omega⟩ ⊔
      P.T.D i.castSucc ⟨2 * i.val + 1, by omega⟩).comap (P.T.b i).left
    let I := (P.C.slices i.castSucc).left.ker.comap (P.T.b i).left
    let H := s2e_s2b_residueIdeal R.P.k (P.C.residue.indices i)
    ∃ e : (residualIntersection (P.C.slices i.succ) (E ⊔ I)).left ≅ H.subscheme,
      e.hom ≫ H.subschemeι =
        (residualIntersectionFirst (P.C.slices i.succ) (E ⊔ I)).left := by
  letI := P.C.sliceImmersion i.succ
  apply (FibreB.residual_intersection_subscheme_iff _ _ _).mpr
  exact paired_c3_selected_residual_restriction R P i

#print axioms paired_c3_route_n_residue_intersection
end HodgeLean.Foundations.Program.G32Native
