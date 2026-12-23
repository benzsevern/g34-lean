module

public import HodgeLean.Foundations.Program.G32Native.PairedC3SelectedNormalizationUnit
public import HodgeLean.Foundations.Program.G32Native.PairedC3SuppliedMarkedIdeal
public import HodgeLean.Foundations.Program.G32Native.PairedC3ResidueSupport

@[expose] public section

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
open HodgeLean.Foundations.Program.G32Native

/-- On an actual selected Rees chart, the next slice cuts the residual
component at the translated raw ratio. The slice ideal is the stored one. -/
theorem pairedC3_selected_chart_marked_ideal
    {J : Over (Spec ↧ℂ)} [GrpObj J] [IsCommMonObj J]
    [IsIntegral J.left] [Smooth J.hom] [IsProjective J.hom]
    {aut : g32p_G → (J ⟶ J)} {S : g32p_Supplier}
    (R : JointSelectedPrefix J aut S) (P : JointSelectedOrientedPositiveData R)
    (i : Fin R.r) (U : (P.T.B i.castSucc).left.affineOpens)
    [Nonempty ((P.C.slices i.castSucc).left ⁻¹ᵁ U.1)]
    (V : (P.T.B i.succ).left.affineOpens)
    (hV : V.1 ≤ (P.T.b i).left ⁻¹ᵁ U.1)
    (u v α : Γ((P.T.B i.castSucc).left, U))
    (t : Γ((P.T.B i.succ).left, V))
    (hu : (P.T.D i.castSucc ⟨2 * i.val, by omega⟩).ideal U = Ideal.span {u})
    (hv : (P.T.D i.castSucc ⟨2 * i.val + 1, by omega⟩).ideal U = Ideal.span {v})
    (hrel : ((P.T.b i).left.appLE U.1 V.1 hV).hom v =
      t * ((P.T.b i).left.appLE U.1 V.1 hV).hom u)
    (hs : Function.Surjective
      (Polynomial.eval₂RingHom ((P.T.b i).left.appLE U.1 V.1 hV).hom t))
    (hk : RingHom.ker
      (Polynomial.eval₂RingHom ((P.T.b i).left.appLE U.1 V.1 hV).hom t) =
      Ideal.span {Polynomial.C v - Polynomial.X * Polynomial.C u})
    (hα : ((P.C.slices i.castSucc).left.app U.1).hom (v - α * u) = 0) :
    let K := P.T.D i.castSucc ⟨2 * i.val, by omega⟩ ⊔
      P.T.D i.castSucc ⟨2 * i.val + 1, by omega⟩
    let M := (K ⊔ (P.C.slices i.castSucc).left.ker).comap (P.T.b i).left
    let q := Ideal.Quotient.mk (M.ideal V)
    Ideal.map q ((P.C.slices i.succ).left.ker.ideal V) =
      Ideal.span {q t - q (((P.T.b i).left.appLE U.1 V.1 hV).hom α)} := by
  dsimp only
  letI : IsIntegral (Over.mk
      (ProjectiveSpace.toBase (Fin (R.P.k + 1)) (Spec ↧ℂ))).left :=
    HodgeLean.Adapters.IntersectionProductScaf_projective_integral R.P.k
  letI := P.C.sliceImmersion i.castSucc
  have hp := paired_c3_selected_unprocessed_restrictions R P i.castSucc i le_rfl
  have hproper : ((P.T.D i.castSucc ⟨2 * i.val, by omega⟩).comap
      (P.C.slices i.castSucc).left).support ≠ ⊤ := by
    rw [hp.1]
    exact paired_c3_residue_support_proper _ _
  rw [P.C.sliceStrict i]
  exact pairedC3_supplied_strict_marked_ideal (P.C.slices i.castSucc).left
    (P.T.b i).left _ _ hproper U V hV u v α t hu hv hrel hs hk hα

#print axioms pairedC3_selected_chart_marked_ideal
end HodgeLean.Foundations.Program.ResidueSelected
