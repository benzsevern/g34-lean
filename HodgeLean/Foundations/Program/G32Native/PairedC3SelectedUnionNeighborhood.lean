module

public import HodgeLean.Foundations.Program.G32Native.PairedC3SelectedChartCover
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

/-- Every point over the centre-slice intersection has an actual affine
neighborhood on which the required total-transform ideal identity holds.
Source: Hartshorne, Algebraic Geometry, II.7.13;
Schoen, Compositio Mathematica 65 (1988), Sublemma 2.7. -/
theorem paired_c3_selected_residual_union_neighborhood
    {J : Over (Spec ↧ℂ)} [GrpObj J] [IsCommMonObj J]
    [IsIntegral J.left] [Smooth J.hom] [IsProjective J.hom]
    {aut : g32p_G → (J ⟶ J)} {S : g32p_Supplier}
    (R : JointSelectedPrefix J aut S) (P : JointSelectedOrientedPositiveData R)
    (i : Fin R.r) (hi : i.val + 1 = R.r)
    (y : (P.T.B i.succ).left)
    (hslice : (P.T.b i).left y ∈ (P.C.slices i.castSucc).left.ker.support)
    (hcentre : (P.T.b i).left y ∈
      (P.T.D i.castSucc ⟨2 * i.val, by omega⟩ ⊔
        P.T.D i.castSucc ⟨2 * i.val + 1, by omega⟩).support) :
    let σ := (P.T.b i).left
    let I := (P.C.slices i.castSucc).left.ker.comap σ
    let K := P.T.D i.castSucc ⟨2 * i.val, by omega⟩ ⊔
      P.T.D i.castSucc ⟨2 * i.val + 1, by omega⟩
    ∃ V : (P.T.B i.succ).left.affineOpens, y ∈ V.1 ∧
      I.ideal V = (P.C.slices i.succ).left.ker.ideal V ⊓
        ((K.comap σ).ideal V ⊔ I.ideal V) := by
  dsimp only
  letI := P.C.sliceImmersion i.castSucc
  have hrange : (P.T.b i).left y ∈ Set.range (P.C.slices i.castSucc).left := by
    have h := hslice
    change (P.T.b i).left y ∈ ((P.C.slices i.castSucc).left.ker.support : Set _) at h
    rw [Scheme.Hom.support_ker] at h
    rwa [(P.C.slices i.castSucc).left.isClosedEmbedding.isClosed_range.closure_eq] at h
  obtain ⟨x, hx⟩ := hrange
  have hp := paired_c3_selected_unprocessed_restrictions R P i.castSucc i le_rfl
  have hKres : (P.T.D i.castSucc ⟨2 * i.val, by omega⟩ ⊔
      P.T.D i.castSucc ⟨2 * i.val + 1, by omega⟩).comap
      (P.C.slices i.castSucc).left =
        s2e_s2b_residueIdeal R.P.k (P.C.residue.indices i) := by
    rw [Scheme.IdealSheafData.comap_sup, hp.1, hp.2, sup_idem]
  have hxH : x ∈ (s2e_s2b_residueIdeal R.P.k (P.C.residue.indices i)).support := by
    rw [← hKres, Scheme.IdealSheafData.support_comap]
    change (P.C.slices i.castSucc).left x ∈
      ((P.T.D i.castSucc ⟨2 * i.val, by omega⟩ ⊔
        P.T.D i.castSucc ⟨2 * i.val + 1, by omega⟩).support : Set _)
    rw [hx]
    exact hcentre
  obtain ⟨U, V₁, V₂, hxU, hcover, hcalc⟩ :=
    paired_c3_selected_chart_union_at_point R P i hi x hxH
  have hy : y ∈ V₁.1 ⊔ V₂.1 := by
    rw [hcover]
    change (P.T.b i).left y ∈ U.1
    rwa [hx] at hxU
  rcases hy with hy | hy
  · exact ⟨V₁, hy, hcalc V₁ (Set.mem_insert _ _)⟩
  · exact ⟨V₂, hy, hcalc V₂ (Set.mem_insert_of_mem _ (Set.mem_singleton _))⟩

#print axioms paired_c3_selected_residual_union_neighborhood
end HodgeLean.Foundations.Program.ResidueSelected
