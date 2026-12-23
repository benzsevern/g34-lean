module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.RelativePrymProjectorMark

@[expose] public section

namespace HodgeLean.Foundations.Program.G34Native.RelativePrymRetraction

/-- Corestrict the integral numerator to its saturated image and express it in the Prym marking.
Source: `g32y_saturated_marking_retraction` and `b63l_saturation`. -/
def retract {M K : Type*} [AddCommGroup M] [AddCommGroup K]
    (a : Module.End ℤ M) (e : K ≃+ b63l_saturation (LinearMap.range a)) : M →+ K :=
  e.symm.toAddMonoidHom.comp
    (a.codRestrict (b63l_saturation (LinearMap.range a)) (fun x ↦
      ⟨1, one_ne_zero, x, (one_smul ℤ (a x)).symm⟩)).toAddMonoidHom

example {M K : Type*} [AddCommGroup M] [AddCommGroup K]
    (a : Module.End ℤ M) (e : K ≃+ b63l_saturation (LinearMap.range a)) (x : M) :
    (e (retract a e x) : M) = a x :=
  congrArg Subtype.val (e.apply_symm_apply _)

end HodgeLean.Foundations.Program.G34Native.RelativePrymRetraction
