/-
Ported from anthropics/fermats-last-theorem at commit 6e837e75, modified.
Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Theorems/Thm_AlgebraicGeometry_Polarisation_SchrodingerFrame_act_ofScalar_mul_lift_mul_dualLift_sigma.lean
Copyright 2026 Anthropic, PBC. Licensed under the Apache License, Version 2.0;
see HodgeLean/Ported/FLT/LICENSE and HodgeLean/Ported/FLT/NOTICE.
Modifications: converted to the Lean module system, module paths relocated under
HodgeLean.Ported.FLT, and adapted to Lean v4.36.0 / Mathlib v4.36.0.
-/

module

public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_ThetaGroupLaw
public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_ThetaLevelGroup
public import HodgeLean.Ported.FLT.P2M.Util
public import HodgeLean.Ported.FLT.P2M.Sol.S_AlgebraicGeometry_Polarisation_SchrodingerFrame_act_ofScalar_mul_lift_mul_dualLift_sigma

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 400000

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation
open scoped BigOperators

theorem AlgebraicGeometry.Polarisation.SchrodingerFrame.act_ofScalar_mul_lift_mul_dualLift_sigma
    {S : Type} [CommRing S] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of S)) (L : RelativeGroupLaw S f) (𝓛 : A.Modules)
    {R : Type} [CommRing R] (t : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of S))
    {g : ℕ} (δ : Fin g → ℕ) [∀ i, NeZero (δ i)] (d : ℕ) [NeZero d] (ω : R) (hω : ω ^ (2 * d) = 1)
    (F : SchrodingerFrame f L 𝓛 t δ) (z : ThetaLevel.Heis δ d)
    (χ : AddChar (ThetaLevel.HH δ) R) (hχ : ∀ y, χ y = ThetaLevel.thetaChar δ d R ω z.k y)
    (c : Rˣ) (hc : (c : R) = ThetaLevel.omegaPow d R ω z.a) (y : ThetaLevel.HH δ) :
    (ThetaPt.ofScalar c * F.lift z.h * F.dualLift χ).act (F.σ y) =
      baseScalar f t (ThetaLevel.omegaPow d R ω (z.a + ThetaLevel.pair δ d z.k y)) • F.σ (y + z.h) := by p2m_exact_reverting @_root_.P2MW.S_AlgebraicGeometry_Polarisation_SchrodingerFrame_act_ofScalar_mul_lift_mul_dualLift_sigma.solution
