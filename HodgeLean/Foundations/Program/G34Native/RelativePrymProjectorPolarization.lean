module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.RelativePrymProjectorPolarizationProofs
import HodgeLean.Foundations.Program.G34Native.MarkedRelativePrymData
import HodgeLean.Foundations.Program.G34Native.MarkedRelativePrymDataChecks

/-! Implication from an ambient integral intersection comparison and projector
conjugacy to the pullback equality on the saturated marking. -/

noncomputable section
open HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Adapters
open scoped CategoryTheory.MonObj TensorProduct

namespace HodgeLean.Foundations.Program.G34Native

/-- Restrict the ambient pairing equality along the saturated projector marking.
Source: `saturatedProjectorMarkOfAmbient_apply_coe`, `projectorQ`, and the
third clause of `markedPlumbing_retainedPeriodComparison`. -/
public theorem saturatedProjectorMarkOfAmbient_intersection
    {M : Type*} [AddCommGroup M] {N : Type} [AddCommGroup N]
    [Module.IsTorsionFree ℤ N]
    (a : Module.End ℤ M) (p : N →+ N) (d : ℕ) (hd : d ≠ 0)
    (hp : ∀ y, p (p y) = d • p y)
    (ambient : M ≃ₗ[ℤ] N) (ha : ∀ x, ambient (a x) = p (ambient x))
    (source : LinearMap.BilinForm ℤ M) (target : LinearMap.BilinForm ℤ N)
    (hintersection : ∀ x y, target (ambient x) (ambient y) = source x y)
    {H : Type*} [AddCommGroup H]
    (sat : H ≃+ b63l_saturation (LinearMap.range a)) :
    let inclusion := (b63l_saturation (LinearMap.range a)).subtype ∘ₗ
      sat.toIntLinearEquiv.toLinearMap
    let mark := sat.trans (saturatedProjectorMarkOfAmbient a p d hd hp ambient ha).toAddEquiv
    source.compl₁₂ inclusion inclusion =
      (projectorQ p d target).compl₁₂
        mark.toIntLinearEquiv.toLinearMap mark.toIntLinearEquiv.toLinearMap :=
  saturatedProjectorMarkOfAmbient_intersection_aux a p d hd hp ambient ha source target hintersection sat

#print axioms markedPlumbing_retainedPeriodComparison
#print axioms markedPlumbing_retainedLatticeInputs
#print axioms saturatedProjectorMarkOfAmbient_intersection

end HodgeLean.Foundations.Program.G34Native
