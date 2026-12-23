module

public import HodgeLean.Foundations.Program.G32Native.PairedC3SelectedNormalizationUnit
public import HodgeLean.Foundations.Program.G32Native.PairedC3SliceQuotientRegular

@[expose] public section

/-! # Slice cancellation for the selected ruling overlaps -/
noncomputable section
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory AlgebraicGeometry
namespace HodgeLean.Foundations.Program.ResidueSelected
open HodgeLean.Foundations.Library.JointSelected
attribute [local instance] JointSelectedPrefix.inst1 JointSelectedPrefix.inst2 JointSelectedPrefix.inst3 JointSelectedPrefix.inst4 JointSelectedPrefix.inst5 JointSelectedPrefix.inst6 JointSelectedPrefix.inst7 JointSelectedPrefix.inst8 JointSelectedPrefix.inst9 JointSelectedPrefix.inst10 JointSelectedPrefix.inst11 JointSelectedPrefix.inst12 JointSelectedPrefix.inst13 JointSelectedPrefix.inst14 JointSelectedPrefix.inst15 JointSelectedPrefix.inst16 JointSelectedPrefix.inst17 JointSelectedPrefix.inst18 JointSelectedPrefix.inst19 JointSelectedPrefix.inst25 JointSelectedPrefix.inst26 JointSelectedPrefix.inst27 JointSelectedPrefix.inst28 JointSelectedPrefix.inst29
attribute [local instance] JointSelectedBase.inst20 JointSelectedBase.inst21 JointSelectedBase.inst22 JointSelectedBase.inst23 JointSelectedBase.inst24

attribute [local instance] JointSelectedSlicedComponent.sliceImmersion

/-- Both chosen branch generators cancel on the original selected slice
quotient on every nonempty affine slice neighbourhood.
Source: Schoen, Compositio Mathematica 65 (1988), Lemma 2.3(iv,vi);
Hartshorne, Algebraic Geometry, II.3 and II.6. -/
theorem pairedC3_selected_slice_quotient_regular
    {J : Over (Spec ↧ℂ)} [GrpObj J] [IsCommMonObj J]
    [IsIntegral J.left] [Smooth J.hom] [IsProjective J.hom]
    {aut : g32p_G → (J ⟶ J)} {S : g32p_Supplier}
    (R : JointSelectedPrefix J aut S) (P : JointSelectedOrientedPositiveData R)
    (i : Fin R.r) (U : (P.T.B i.castSucc).left.affineOpens)
    [Nonempty ((P.C.slices i.castSucc).left ⁻¹ᵁ U.1)]
    (u v : Γ((P.T.B i.castSucc).left, U))
    (hu : (P.T.D i.castSucc ⟨2 * i.val, by omega⟩).ideal U = Ideal.span {u})
    (hv : (P.T.D i.castSucc ⟨2 * i.val + 1, by omega⟩).ideal U = Ideal.span {v}) :
    IsRegular (Ideal.Quotient.mk ((P.C.slices i.castSucc).left.ker.ideal U) u) ∧
      IsRegular (Ideal.Quotient.mk ((P.C.slices i.castSucc).left.ker.ideal U) v) := by
  letI : IsIntegral (Over.mk
      (ProjectiveSpace.toBase (Fin (R.P.k + 1)) (Spec ↧ℂ))).left :=
    HodgeLean.Adapters.IntersectionProductScaf_projective_integral R.P.k
  have hp := paired_c3_selected_unprocessed_restrictions R P i.castSucc i (by rfl)
  constructor
  · apply G32Native.pairedC3_slice_quotient_branch_regular
      (P.C.slices i.castSucc).left _ ?_ U u hu
    rw [hp.1]
    exact G32Native.paired_c3_residue_support_proper R.P.k (P.C.residue.indices i)
  · apply G32Native.pairedC3_slice_quotient_branch_regular
      (P.C.slices i.castSucc).left _ ?_ U v hv
    rw [hp.2]
    exact G32Native.paired_c3_residue_support_proper R.P.k (P.C.residue.indices i)

#print axioms pairedC3_selected_slice_quotient_regular
end HodgeLean.Foundations.Program.ResidueSelected
