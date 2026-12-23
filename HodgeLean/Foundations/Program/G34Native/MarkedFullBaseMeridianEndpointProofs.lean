module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedFullBaseMeridianEndpointDefs

public section

noncomputable section

namespace HodgeLean.Foundations.Program.G34Native.MarkedFullBaseMeridianMotion

open MarkedFullBaseGlobalSheet (centreCover centreInfinity includeCentre referenceParameter
  referenceConfiguration)
open MarkedFullBaseDescent (infinitySection parameterMeridian Configuration)

set_option quotPrecheck false in
local notation "FibreSpace" => (centreCover referenceParameter).puncturedBase
local notation "yref" => centreInfinity referenceParameter
local notation "Fibre" => FundamentalGroup FibreSpace yref
local notation "Total" => FundamentalGroup Configuration referenceConfiguration
set_option quotPrecheck false in
local notation "incl" => (FundamentalGroup.map (includeCentre referenceParameter) yref : Fibre →* Total)
set_option quotPrecheck false in
local infixl:70 " *ₜ " => @Mul.mul Total _

theorem powered_meridian_endpoint_action_aux
    (k : Fin 17) (b : Path referenceParameter referenceParameter)
    (c : ℂ) (r : ℝ × ℝ) (n : ℕ)
    (hcontinuous : Continuous (fun v : unitInterval × OnePoint ℂ ↦
      supportedMotion c r n v.1 v.2))
    (hzero : ∀ z : OnePoint ℂ, supportedMotion c r n 0 z = z)
    (htrack : ∀ (t : unitInterval) (j : Fin 20), supportedMotion c r n t
      (MarkedFullBaseChart.position referenceParameter j : OnePoint ℂ) =
        (MarkedFullBaseChart.position (b t) j : OnePoint ℂ))
    (hsection : (parameterMeridian k).Homotopic (b.map infinitySection.continuous))
    (γ : Fibre) :
    let hfix := fun j ↦ (htrack 1 j).trans
      (congrArg (fun v ↦ (MarkedFullBaseChart.position v j : OnePoint ℂ)) b.target)
    let E := supportedEndpoint c r n hfix
    let a : Total := FundamentalGroup.fromPath ⟦parameterMeridian k⟧
    a *ₜ incl γ *ₜ a⁻¹ = incl (FundamentalGroup.mapOfEq E (show E yref = yref from rfl) γ) := by
  dsimp only
  let hfix := fun j ↦ (htrack 1 j).trans
    (congrArg (fun v ↦ (MarkedFullBaseChart.position v j : OnePoint ℂ)) b.target)
  let E := supportedEndpoint c r n hfix
  let H : ContinuousMap.Homotopy (includeCentre referenceParameter)
      ((includeCentre referenceParameter).comp E) :=
    { toContinuousMap := supportedSweep b c r n hcontinuous htrack
      map_zero_left := fun z ↦ Subtype.ext (Prod.ext b.source (hzero z.val))
      map_one_left := fun _ ↦ Subtype.ext (Prod.ext b.target rfl) }
  obtain ⟨p, hp⟩ := Quotient.exists_rep γ.toPath
  have hγ : FundamentalGroup.fromPath ⟦p⟧ = γ :=
    congrArg FundamentalGroup.fromPath hp
  rw [← hγ, FundamentalGroup.mapOfEq_apply]
  let s := b.map infinitySection.continuous
  have hs : H.evalAt yref = s := by
    apply Path.ext
    rfl
  have square := Path.Homotopic.map_trans_evalAt H p
  rw [hs] at square
  let a : Total := FundamentalGroup.fromPath ⟦s⟧
  have he : a *ₜ incl (FundamentalGroup.fromPath ⟦p⟧) =
      incl (FundamentalGroup.fromPath
        ((Path.Homotopic.Quotient.map ⟦p⟧ E).cast
          (show yref = E yref from rfl) (show yref = E yref from rfl))) *ₜ a := by
    exact congrArg (fun q : Path.Homotopic.Quotient
      referenceConfiguration referenceConfiguration ↦ FundamentalGroup.fromPath q)
      (Quotient.sound square)
  have ha : (FundamentalGroup.fromPath ⟦parameterMeridian k⟧ : Total) = a :=
    congrArg FundamentalGroup.fromPath (Quotient.sound hsection)
  rw [ha]
  exact (congrArg (fun g : Total ↦ g *ₜ a⁻¹) he).trans (mul_inv_cancel_right _ _)

end HodgeLean.Foundations.Program.G34Native.MarkedFullBaseMeridianMotion
