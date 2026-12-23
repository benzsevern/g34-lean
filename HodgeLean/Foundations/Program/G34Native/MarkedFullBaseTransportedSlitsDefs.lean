module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedFullBaseReferenceMonodromyDefs
public import HodgeLean.Foundations.Program.G34Native.MarkedCoverSlitPresentation
public import HodgeLean.Foundations.Program.G34Native.PeripheralIntervalActions

import Mathlib.GroupTheory.Perm.Basic

public section

noncomputable section

open Topology HodgeLean.Foundations.Program
open HodgeLean.Foundations.Program.G34Native.MarkedFullBaseGlobalSheet (centreCover centreInfinity includeCentre referenceParameter
  referenceConfiguration)
open HodgeLean.Foundations.Program.G34Native.MarkedFullBaseDescent (Configuration infinitySection parameterMeridian)

namespace HodgeLean.Foundations.Program.G34Native.MarkedFullBaseTransportedSlits

local notation "Dref" => centreCover referenceParameter
local notation "yref" => centreInfinity referenceParameter
local notation "Fibre" =>
  FundamentalGroup (GaloisCurveCover.puncturedBase (centreCover referenceParameter)) yref
local notation "Total" => FundamentalGroup Configuration referenceConfiguration
local notation "centreMap" => (FundamentalGroup.map (includeCentre referenceParameter) yref :
  Fibre →* Total)

/-- A basis transported from infinity in the Appendix A marking through a change
of the real coordinate that preserves the imaginary coordinate.
Source: G34 v1.5, Appendix A; `MarkedCoverSlitPresentation.ReferenceSlits`. -/
def IsTransportedAppendixBasis (γ : Fin 20 → Fibre) : Prop :=
  ∃ (f : ℝ ≃ₜ ℝ) (E : OnePoint ℂ ≃ₜ OnePoint ℂ)
    (e : ↥(Set.range AppendixAffineCut.affineBranch)ᶜ ≃ₜ (Dref).puncturedBase)
    (y : ↥(Set.range AppendixAffineCut.affineBranch)ᶜ)
    (δ : Fin 20 → FundamentalGroup ↥(Set.range AppendixAffineCut.affineBranch)ᶜ y)
    (hy : e y = yref),
    StrictMono f ∧ E OnePoint.infty = OnePoint.infty ∧
    (∀ z : ℂ, E (z : OnePoint ℂ) = ((⟨f z.re, z.im⟩ : ℂ) : OnePoint ℂ)) ∧
    (∀ j, E (AppendixAffineCut.affineBranch j) = (Dref).branch j) ∧
    (∀ p, (e p : OnePoint ℂ) = E p) ∧
    MarkedCoverSlitPresentation.ReferenceSlits (Set.range AppendixAffineCut.affineBranch) y
      (fun j ↦ δ j.rev) ∧
    γ = fun j ↦ FundamentalGroup.mapOfEq ⟨e, e.continuous⟩ hy (δ j)

-- Construct the transported tuple from the reference slits and a compatible chart.
example
    (f : ℝ ≃ₜ ℝ) (E : OnePoint ℂ ≃ₜ OnePoint ℂ)
    (e : ↥(Set.range AppendixAffineCut.affineBranch)ᶜ ≃ₜ (Dref).puncturedBase)
    (hf : StrictMono f) (hinfty : E OnePoint.infty = OnePoint.infty)
    (hform : ∀ z : ℂ, E (z : OnePoint ℂ) = ((⟨f z.re, z.im⟩ : ℂ) : OnePoint ℂ))
    (hbranch : ∀ j, E (AppendixAffineCut.affineBranch j) = (Dref).branch j)
    (hrestrict : ∀ p, (e p : OnePoint ℂ) = E p) :
    ∃ γ, IsTransportedAppendixBasis γ := by
  obtain ⟨y, η, _, _, _, hη⟩ := MarkedCoverSlitPresentation.exists_reference
  have hyInfty : (y : OnePoint ℂ) = OnePoint.infty := by
    obtain ⟨h, hη'⟩ := hη
    have ha : MarkedCoverSlitPresentation.OnAffineBase y η := by
      cases h
      exact hη'
    obtain ⟨C, hy, _⟩ := ha
    exact (congrArg Subtype.val hy).trans C.ho
  have hy : e y = yref := Subtype.ext ((hrestrict y).trans
    ((congrArg E hyInfty).trans hinfty))
  let δ := fun j : Fin 20 ↦ η j.rev
  refine ⟨_, f, E, e, y, δ, hy, hf, hinfty, hform, hbranch, hrestrict, ?_, rfl⟩
  simpa only [δ, Fin.rev_rev] using hη

/-- The inverse boundary word for the positive radial turn, to the power of the
actual parameter meridian. Outside the moving interval its conjugator is the unit.
Source: `peripheral_standard_positive_crossing` and G34 v1.5, Lemma 8.2. -/
@[expose] def poweredSlitConjugator {A : Type} [Group A] (γ : Fin 20 → A)
    (k : Fin 17) (j : Fin 20) : A :=
  let l := Fin.ofNat 20 (MarkedPlumbingAtlasDefs.plumbingLeft k - 1)
  let r := Fin.ofNat 20 (MarkedPlumbingAtlasDefs.plumbingRight k - 1)
  if l ≤ j ∧ j ≤ r then (peripheralIntervalProduct γ l r ^ markedRootPlumbingExponent k)⁻¹
  else 1

example :
    let γ : Fin 20 → Equiv.Perm (Fin 5) := fun j ↦
      if j = 0 then Equiv.swap 0 1 else if j = 1 then Equiv.swap 1 2 else
      if j = 2 then Equiv.swap 2 3 else if j = 3 then Equiv.swap 3 4 else 1
    poweredSlitConjugator γ 0 0 1 = 2 ∧ poweredSlitConjugator γ 0 12 1 = 1 := by
  decide +kernel

end HodgeLean.Foundations.Program.G34Native.MarkedFullBaseTransportedSlits
