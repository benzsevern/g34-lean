module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedFullBaseMeridianEndpointProofs

import Mathlib.GroupTheory.Perm.Basic

/-! # The powered meridian endpoint in the total fundamental group

Implication from a supported branch motion and a section path comparison to the
categorically ordered conjugation in the total complement.
-/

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

/-- The sweep identifies left section conjugation with the endpoint image.
Source: Hatcher, Algebraic Topology, Proposition 1.5; G34 v1.5, Lemma 8.2. -/
theorem powered_meridian_endpoint_action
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
    a *ₜ incl γ *ₜ a⁻¹ = incl (FundamentalGroup.mapOfEq E (show E yref = yref from rfl) γ) :=
  powered_meridian_endpoint_action_aux k b c r n hcontinuous hzero htrack hsection γ

-- A noncommuting evaluation of the two sides of the sweep square.
-- The positive cyclic relabelling sends the transposition (0 1) to (1 2).
example :
    let a : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
    let γ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
    let endpoint : Equiv.Perm (Fin 3) := Equiv.swap (a 0) (a 1)
    (a * γ * a⁻¹) 1 = 2 ∧ endpoint 1 = 2 ∧ (a⁻¹ * γ * a) 1 = 1 := by
  decide +kernel

end HodgeLean.Foundations.Program.G34Native.MarkedFullBaseMeridianMotion
