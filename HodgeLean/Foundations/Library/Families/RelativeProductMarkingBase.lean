module

public import HodgeLean.Foundations.Library.Families.RelativePolarizationMarkingDefs

/-! # The base map of an integral product marking

The base map of an integral product marking is continuous. This sits below the relative
continuity targets and the local period frames, which both use it.
-/

public section

open AlgebraicGeometry CategoryTheory
open HodgeLean.Adapters HodgeLean.Foundations.Program
open HodgeLean.Foundations.Library.Families.PolarisedAbelianSchemeOfGrpObj
open scoped CategoryTheory.MonObj

namespace HodgeLean.Foundations.Library.Families.RelativePolarizationMarking

/-- The base map of an integral product marking is continuous.
Source: `IntegralProductMarking.product` and `Point.continuous_map`. -/
theorem IntegralProductMarking.continuous_base
    {B : Type} [TopologicalSpace B] {M : Over (Spec ↧ℂ)}
    {A : RelativeAbelianScheme M.left} {q : B → ComplexPoint M}
    {X : Over (Spec ↧ℂ)} [GrpObj X] [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    {hP : ∀ b, IsProjective (b1_complexFiber A (q b)).total.hom}
    (mark : IntegralProductMarking A q X hP) (x : ComplexPoint X) : Continuous q := by
  have hslice : Continuous (fun b : B ↦ mark.product (b, x)) :=
    mark.product.continuous.comp (continuous_id.prodMk continuous_const)
  have htotal := continuous_snd.comp (continuous_subtype_val.comp hslice)
  exact ((Point.continuous_map (relTorus_totalProj M A)).comp htotal).congr
    (fun b ↦ (mark.product (b, x)).property.trans
      (congrArg q (congrArg Prod.fst (mark.on_fibre b x))))

#print axioms IntegralProductMarking.continuous_base

end HodgeLean.Foundations.Library.Families.RelativePolarizationMarking
