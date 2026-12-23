module

public import HodgeLean.Foundations.Program.G32Native.PairedC3SelectedResidual
public import HodgeLean.Foundations.Program.G32Native.PairedC3ResidualBaseSmooth

@[expose] public section

/-! # The smooth base on the actual selected tower -/
noncomputable section
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory AlgebraicGeometry
open HodgeLean.Adapters HodgeLean.RealDefs
namespace HodgeLean.Foundations.Program
open HodgeLean.Foundations.Library.JointSelected
namespace ResidueSelected
attribute [local instance] JointSelectedSlicedComponent.sliceImmersion
attribute [local instance] JointSelectedPrefix.inst1 JointSelectedPrefix.inst2 JointSelectedPrefix.inst3 JointSelectedPrefix.inst4 JointSelectedPrefix.inst5 JointSelectedPrefix.inst6 JointSelectedPrefix.inst7 JointSelectedPrefix.inst8 JointSelectedPrefix.inst9 JointSelectedPrefix.inst10 JointSelectedPrefix.inst11 JointSelectedPrefix.inst12 JointSelectedPrefix.inst13 JointSelectedPrefix.inst14 JointSelectedPrefix.inst15 JointSelectedPrefix.inst16 JointSelectedPrefix.inst17 JointSelectedPrefix.inst18 JointSelectedPrefix.inst19 JointSelectedPrefix.inst25 JointSelectedPrefix.inst26 JointSelectedPrefix.inst27 JointSelectedPrefix.inst28 JointSelectedPrefix.inst29
attribute [local instance] JointSelectedBase.inst20 JointSelectedBase.inst21 JointSelectedBase.inst22 JointSelectedBase.inst23 JointSelectedBase.inst24
attribute [local instance] JointSelectedComponent.hQ

/-- The paired centre cuts the retained hyperplane already on the penultimate
slice, before taking its inverse image in the last blow-up.
Source: Schoen, Compositio Mathematica 65 (1988), Lemma 2.3(iv,vi). -/
theorem pairedC3_selected_penultimate_restriction
    {J : Over (Spec ↧ℂ)} [GrpObj J] [IsCommMonObj J]
    [IsIntegral J.left] [Smooth J.hom] [IsProjective J.hom]
    {aut : g32p_G → (J ⟶ J)} {S : g32p_Supplier}
    (R : JointSelectedPrefix J aut S) (T : JointSelectedBase R)
    (W : Over (Spec ↧ℂ))
    (eFinal : s2b_normalizationOver (T.B (Fin.last R.r)) (T.η (Fin.last R.r)) ≅ W)
    (C : JointSelectedSlicedComponent R T W eFinal) (i : Fin R.r) :
    let K := T.D i.castSucc ⟨2 * i.val, by omega⟩ ⊔
      T.D i.castSucc ⟨2 * i.val + 1, by omega⟩
    K.comap (C.slices i.castSucc).left =
      s2e_s2b_residueIdeal R.P.k (C.residue.indices i) := by
  dsimp only
  have h := pairedC3_selected_residual_restriction R T W eFinal C i
  dsimp only at h
  have hfac : (C.slices i.succ).left ≫ (T.b i).left =
      (C.slices i.castSucc).left := congrArg Over.Hom.left (C.sliceComp i)
  rw [G32Native.pairedC3_residual_restriction (C.slices i.succ) (T.b i).left
    (C.slices i.castSucc).left (𝟙 _) (by simpa only [Category.id_comp] using hfac),
    ← Scheme.IdealSheafData.comap_comp, hfac] at h
  exact h

/-- The actual base D of the residual component is smooth over the ground
field, using the retained hyperplane rather than a dimension count.
Source: Schoen, Compositio Mathematica 65 (1988), Lemma 2.3(iv,vi);
Hartshorne, Algebraic Geometry, II.8. -/
theorem pairedC3_selected_residual_base_smooth
    {J : Over (Spec ↧ℂ)} [GrpObj J] [IsCommMonObj J]
    [IsIntegral J.left] [Smooth J.hom] [IsProjective J.hom]
    {aut : g32p_G → (J ⟶ J)} {S : g32p_Supplier}
    (R : JointSelectedPrefix J aut S) (T : JointSelectedBase R)
    (W : Over (Spec ↧ℂ))
    (eFinal : s2b_normalizationOver (T.B (Fin.last R.r)) (T.η (Fin.last R.r)) ≅ W)
    (C : JointSelectedSlicedComponent R T W eFinal) (i : Fin R.r) :
    let K := T.D i.castSucc ⟨2 * i.val, by omega⟩ ⊔
      T.D i.castSucc ⟨2 * i.val + 1, by omega⟩
    Smooth ((K ⊔ (C.slices i.castSucc).left.ker).subschemeι ≫
      (T.B i.castSucc).hom) := by
  dsimp only
  exact G32Native.pairedC3_residual_base_smooth R.P.k R.P.act.cyc_positive
    (C.slices i.castSucc) _ (C.residue.indices i)
    (pairedC3_selected_penultimate_restriction R T W eFinal C i)

#print axioms pairedC3_selected_residual_base_smooth

/-- The selected marked intersection has a standard hyperplane model over
the explicitly changed projective coordinates.
Source: Hartshorne, Algebraic Geometry, II.2; Schoen,
Compositio Mathematica 65 (1988), Lemma 2.3(iv,vi). -/
theorem pairedC3_selected_normalized_intersection
    {J : Over (Spec ↧ℂ)} [GrpObj J] [IsCommMonObj J]
    [IsIntegral J.left] [Smooth J.hom] [IsProjective J.hom]
    {aut : g32p_G → (J ⟶ J)} {S : g32p_Supplier}
    (R : JointSelectedPrefix J aut S) (T : JointSelectedBase R)
    (W : Over (Spec ↧ℂ))
    (eFinal : s2b_normalizationOver (T.B (Fin.last R.r)) (T.η (Fin.last R.r)) ≅ W)
    (C : JointSelectedSlicedComponent R T W eFinal) (i : Fin R.r) :
    let K := T.D i.castSucc ⟨2 * i.val, by omega⟩ ⊔
      T.D i.castSucc ⟨2 * i.val + 1, by omega⟩
    let Jres := K.comap (T.b i).left ⊔
      (C.slices i.castSucc).left.ker.comap (T.b i).left
    ∃ e : (G32Native.residualIntersection (C.slices i.succ) Jres).left ≅
        (s2e_hyperplaneIdeal R.P.k).subscheme,
      e.hom ≫ (s2e_hyperplaneIdeal R.P.k).subschemeι =
        (G32Native.residualIntersectionFirst (C.slices i.succ) Jres).left ≫
          (s2e_linearProjectiveOverIso
            (G32Native.pairedC3CoordinateSwap R.P.k (C.residue.indices i))).hom.left := by
  dsimp only
  exact G32Native.pairedC3_normalized_intersection R.P.k (C.slices i.succ) _
    (C.residue.indices i) (pairedC3_selected_residual_restriction R T W eFinal C i)

#print axioms pairedC3_selected_normalized_intersection

#print axioms pairedC3_selected_penultimate_restriction
end ResidueSelected
end HodgeLean.Foundations.Program
