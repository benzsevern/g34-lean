module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.RelativePrymRetractionProofs

namespace HodgeLean.Foundations.Program.G34Native.RelativePrymRetraction

/-! Implication from compatible integral markings and numerator transport to transition
compatibility for the retraction used on holomorphic frame sections. -/

/-- Transport the corestricted numerator through the same integral marking as the inclusion.
Source: `latticeLocalSystem_saturatedImage` and injectivity of the marked inclusion. -/
public theorem retract_transport
    {M N K J : Type*} [AddCommGroup M] [AddCommGroup N]
    [AddCommGroup K] [AddCommGroup J]
    (a : Module.End ℤ M) (a' : Module.End ℤ N)
    (e : K ≃+ b63l_saturation (LinearMap.range a))
    (e' : J ≃+ b63l_saturation (LinearMap.range a'))
    (t : M ≃+ N) (u : K ≃+ J)
    (hmark : ∀ x, (e' (u x) : N) = t (e x : M))
    (hnum : ∀ x, t (a x) = a' (t x)) (x : M) :
    u (retract a e x) = retract a' e' (t x) :=
  retract_transport_aux a a' e e' t u hmark hnum x

private def twice : Module.End ℤ ℤ := LinearMap.id + LinearMap.id

private def twiceMark : ℤ ≃+ b63l_saturation (LinearMap.range twice) where
  toFun x := ⟨x, 2, by decide, x, by
    change x + x = (2 : ℤ) • x
    rw [two_zsmul]⟩
  invFun := Subtype.val
  left_inv _ := rfl
  right_inv x := Subtype.ext rfl
  map_add' _ _ := Subtype.ext rfl

-- Both routes through the negative integral transition evaluate to -6.
example :
    LinearEquiv.neg ℤ (retract twice twiceMark 3) = (-6 : ℤ) ∧
    retract twice twiceMark (LinearEquiv.neg ℤ (3 : ℤ)) = -6 ∧
    retract twice twiceMark (3 : ℤ) = 6 :=
  ⟨rfl, rfl, rfl⟩

end HodgeLean.Foundations.Program.G34Native.RelativePrymRetraction
