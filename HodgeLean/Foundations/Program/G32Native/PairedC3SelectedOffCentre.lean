module

public import HodgeLean.Foundations.Library.JointSelected.ResidueJointSelectedOrientedPositiveData
public import HodgeLean.Foundations.Program.SchoenTowerFoundC1b
public import HodgeLean.Foundations.Program.G32Native.PairedC3ClosedPointCover
public import HodgeLean.Foundations.Program.SchoenSelectedGeometryProjectiveDimension
public import HodgeLean.Foundations.Program.G32Native.PairedC3SelectedReesCharts
public import HodgeLean.Foundations.Program.G32Native.PairedC3ResidueSupport

@[expose] public section

/-! # Actual total-transform identities on the two selected last charts -/
noncomputable section
set_option maxHeartbeats 400000
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory AlgebraicGeometry
namespace HodgeLean.Foundations.Program.ResidueSelected
open HodgeLean.Foundations.Library.JointSelected
attribute [local instance] JointSelectedPrefix.inst1 JointSelectedPrefix.inst2 JointSelectedPrefix.inst3 JointSelectedPrefix.inst4 JointSelectedPrefix.inst5 JointSelectedPrefix.inst6 JointSelectedPrefix.inst7 JointSelectedPrefix.inst8 JointSelectedPrefix.inst9 JointSelectedPrefix.inst10 JointSelectedPrefix.inst11 JointSelectedPrefix.inst12 JointSelectedPrefix.inst13 JointSelectedPrefix.inst14 JointSelectedPrefix.inst15 JointSelectedPrefix.inst16 JointSelectedPrefix.inst17 JointSelectedPrefix.inst18 JointSelectedPrefix.inst19 JointSelectedPrefix.inst25 JointSelectedPrefix.inst26 JointSelectedPrefix.inst27 JointSelectedPrefix.inst28 JointSelectedPrefix.inst29
attribute [local instance] JointSelectedBase.inst20 JointSelectedBase.inst21 JointSelectedBase.inst22 JointSelectedBase.inst23 JointSelectedBase.inst24

/-- The supplied selected blowup is an actual isomorphism off its paired
centre, by the image-ideal universal property.
Source: Hartshorne, Algebraic Geometry, II.7.14. -/
theorem paired_c3_selected_off_centre_iso
    {J : Over (Spec ↧ℂ)} [GrpObj J] [IsCommMonObj J]
    [IsIntegral J.left] [Smooth J.hom] [IsProjective J.hom]
    {aut : g32p_G → (J ⟶ J)} {S : g32p_Supplier}
    (R : JointSelectedPrefix J aut S) (P : JointSelectedOrientedPositiveData R)
    (i : Fin R.r) :
    let K := P.T.D i.castSucc ⟨2 * i.val, by omega⟩ ⊔
      P.T.D i.castSucc ⟨2 * i.val + 1, by omega⟩
    let U : (P.T.B i.castSucc).left.Opens :=
      ⟨(K.support : Set _)ᶜ, K.support.isClosed.isOpen_compl⟩
    ∃ e : ((P.T.b i).left ⁻¹ᵁ U).toScheme ≅ U.toScheme,
      e.hom = (P.T.b i).left ∣_ U ∧
      e.inv ≫ ((P.T.b i).left ⁻¹ᵁ U).ι ≫ (P.T.b i).left = U.ι := by
  dsimp only
  apply ExistsUnique.exists
  apply s2t_cartierUniversal_offCentre
  · intro T f hf
    let T' : Over (Spec ↧ℂ) := Over.mk (f ≫ (P.T.B i.castSucc).hom)
    let f' : T' ⟶ P.T.B i.castSucc := Over.homMk f rfl
    obtain ⟨u, hu, huniq⟩ := P.T.hblowup i T' f' hf
    refine ⟨u.left, congrArg (fun v => v.left) hu, ?_⟩
    intro v hv
    have hvbase : v ≫ (P.T.B i.succ).hom = T'.hom := by
      rw [← (P.T.b i).w, ← Category.assoc, hv]
      rfl
    let v' : T' ⟶ P.T.B i.succ := Over.homMk v hvbase
    have heq : v' ≫ P.T.b i = f' := by
      apply Over.OverMorphism.ext
      exact hv
    exact congrArg (fun v => v.left) (huniq v' heq)
  · intro x hx
    exact hx

#print axioms paired_c3_selected_off_centre_iso
end HodgeLean.Foundations.Program.ResidueSelected
