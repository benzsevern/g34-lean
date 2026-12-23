module

public import HodgeLean.Foundations.Program.G32Native.PairedC3SelectedSliceQuotientRegular
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated

@[expose] public section

/-! # Morphism properties of the selected step used for ratio comparison -/
noncomputable section
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory AlgebraicGeometry HodgeLean.Adapters HodgeLean.RealDefs
namespace HodgeLean.Foundations.Program.ResidueSelected
open HodgeLean.Foundations.Library.JointSelected
attribute [local instance] JointSelectedPrefix.inst1 JointSelectedPrefix.inst2 JointSelectedPrefix.inst3 JointSelectedPrefix.inst4 JointSelectedPrefix.inst5 JointSelectedPrefix.inst6 JointSelectedPrefix.inst7 JointSelectedPrefix.inst8 JointSelectedPrefix.inst9 JointSelectedPrefix.inst10 JointSelectedPrefix.inst11 JointSelectedPrefix.inst12 JointSelectedPrefix.inst13 JointSelectedPrefix.inst14 JointSelectedPrefix.inst15 JointSelectedPrefix.inst16 JointSelectedPrefix.inst17 JointSelectedPrefix.inst18 JointSelectedPrefix.inst19 JointSelectedPrefix.inst25 JointSelectedPrefix.inst26 JointSelectedPrefix.inst27 JointSelectedPrefix.inst28 JointSelectedPrefix.inst29
attribute [local instance] JointSelectedBase.inst20 JointSelectedBase.inst21 JointSelectedBase.inst22 JointSelectedBase.inst23 JointSelectedBase.inst24

attribute [local instance] JointSelectedSlicedComponent.sliceImmersion

/-- The selected blow-up step is dominant and quasi-compact. Dominance
comes from the retained dominant generic source, and quasi-compactness
from the projective structure morphisms.
Source: Hartshorne, Algebraic Geometry, II.7.13. -/
theorem pairedC3_selected_ruling_step_properties
    {J : Over (Spec ↧ℂ)} [GrpObj J] [IsCommMonObj J]
    [IsIntegral J.left] [Smooth J.hom] [IsProjective J.hom]
    {aut : g32p_G → (J ⟶ J)} {S : g32p_Supplier}
    (R : JointSelectedPrefix J aut S) (P : JointSelectedOrientedPositiveData R)
    (i : Fin R.r) : IsDominant (P.T.b i).left ∧ QuasiCompact (P.T.b i).left := by
  haveI : IsDominant R.β₀.left := n1bc_dominant_of_points_surjective R.β₀
    (n1bc_originalCover_points_surjective R.p₀ R.hpsurj (R.h + 1)
      R.q₀ R.γ R.hγsurj R.β₀ R.hβ₀)
  haveI : IsDominant (R.W₀.left.fromSpecStalk (genericPoint R.W₀.left)) :=
    s2_genericPointMorphism_dominant R.W₀.left
  haveI : IsDominant (P.T.η 0 ≫ P.T.e₀.hom.left) := by rw [P.T.hη₀]; infer_instance
  have hdom₀ : IsDominant (P.T.η 0) :=
    IsDominant.of_comp_of_isOpenImmersion (P.T.η 0) P.T.e₀.hom.left
  let K := fun j : Fin R.r => P.T.D j.castSucc ⟨2 * j.val, by omega⟩ ⊔
    P.T.D j.castSucc ⟨2 * j.val + 1, by omega⟩
  haveI : ∀ j, IsDominant (P.T.η j) :=
    s2v_i2b_tower_genericSource_dominant P.T.B P.T.b K P.T.hcartier
      P.T.hblowup P.T.η P.T.hη hdom₀
  haveI : IsDominant (P.T.η i.succ ≫ (P.T.b i).left) := by rw [P.T.hη]; infer_instance
  have hdom := IsDominant.of_comp (P.T.η i.succ) (P.T.b i).left
  haveI : QuasiCompact ((P.T.b i).left ≫ (P.T.B i.castSucc).hom) := by
    rw [Over.w]
    infer_instance
  exact ⟨hdom, QuasiCompact.of_comp (P.T.b i).left (P.T.B i.castSucc).hom⟩

#print axioms pairedC3_selected_ruling_step_properties
end HodgeLean.Foundations.Program.ResidueSelected
