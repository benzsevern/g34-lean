module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.RelativePrymRetractionDefs

namespace HodgeLean.Foundations.Program.G34Native.RelativePrymRetraction

public theorem retract_transport_aux
    {M N K J : Type*} [AddCommGroup M] [AddCommGroup N]
    [AddCommGroup K] [AddCommGroup J]
    (a : Module.End ℤ M) (a' : Module.End ℤ N)
    (e : K ≃+ b63l_saturation (LinearMap.range a))
    (e' : J ≃+ b63l_saturation (LinearMap.range a'))
    (t : M ≃+ N) (u : K ≃+ J)
    (hmark : ∀ x, (e' (u x) : N) = t (e x : M))
    (hnum : ∀ x, t (a x) = a' (t x)) (x : M) :
    u (retract a e x) = retract a' e' (t x) := by
  apply e'.injective
  apply Subtype.ext
  change (e' (u (retract a e x)) : N) = (e' (retract a' e' (t x)) : N)
  have htarget : (e' (retract a' e' (t x)) : N) = a' (t x) :=
    congrArg Subtype.val (e'.apply_symm_apply _)
  calc
    _ = t (e (retract a e x) : M) := hmark (retract a e x)
    _ = t (a x) := congrArg (fun y : M ↦ t y) (congrArg Subtype.val (e.apply_symm_apply _))
    _ = a' (t x) := hnum x
    _ = (e' (retract a' e' (t x)) : N) := htarget.symm

end HodgeLean.Foundations.Program.G34Native.RelativePrymRetraction
