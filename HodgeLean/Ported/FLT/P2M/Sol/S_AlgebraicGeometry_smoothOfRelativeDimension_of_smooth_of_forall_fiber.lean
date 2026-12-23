/-
Ported from anthropics/fermats-last-theorem at commit 6e837e75, modified.
Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_AlgebraicGeometry_smoothOfRelativeDimension_of_smooth_of_forall_fiber.lean
Copyright 2026 Anthropic, PBC. Licensed under the Apache License, Version 2.0;
see HodgeLean/Ported/FLT/LICENSE and HodgeLean/Ported/FLT/NOTICE.
Modifications: converted to the Lean module system, module paths relocated under
HodgeLean.Ported.FLT, and adapted to Lean v4.36.0 / Mathlib v4.36.0.
-/

module

public import Mathlib
public import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_eq_of_isStandardSmoothOfRelativeDimension_appLE_of_smoothOfRelativeDimension
public import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_exists_isStandardSmoothOfRelativeDimension_appLE_fiberToSpecResidueField
public import HodgeLean.Ported.FLT.P2M.Util

set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 400000

namespace P2MW.S_AlgebraicGeometry_smoothOfRelativeDimension_of_smooth_of_forall_fiber

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

public theorem solution
    {X Y : Scheme.{u}} (f : X ⟶ Y) [Smooth f] (n : ℕ)
    (h : ∀ y : Y, SmoothOfRelativeDimension n (f.fiberToSpecResidueField y)) :
    SmoothOfRelativeDimension n f := by
  refine ⟨fun x => ?_⟩
  obtain ⟨U, hU, V, hV, hxV, e, hstd⟩ := Smooth.exists_isStandardSmooth f x

  obtain ⟨m, hm⟩ : ∃ m : ℕ, (f.appLE U V e).hom.IsStandardSmoothOfRelativeDimension m := by
    letI := (f.appLE U V e).hom.toAlgebra
    have : Algebra.IsStandardSmooth Γ(Y, U) Γ(X, V) := hstd
    obtain ⟨ι, σ, _, _, ⟨P⟩⟩ := this
    exact ⟨P.dimension, P.isStandardSmoothOfRelativeDimension rfl⟩

  obtain ⟨U', V', hV', hxV', e', hm'⟩ :=
    AlgebraicGeometry.exists_isStandardSmoothOfRelativeDimension_appLE_fiberToSpecResidueField f x m U hU V hV hxV e hm
  have hmn : m = n :=
    AlgebraicGeometry.eq_of_isStandardSmoothOfRelativeDimension_appLE_of_smoothOfRelativeDimension
      (f.fiberToSpecResidueField (f.base x)) n (h (f.base x)) m U' V' hV' (f.asFiber x) hxV' e' hm'
  subst hmn
  exact ⟨U, hU, V, hV, hxV, e, hm⟩
