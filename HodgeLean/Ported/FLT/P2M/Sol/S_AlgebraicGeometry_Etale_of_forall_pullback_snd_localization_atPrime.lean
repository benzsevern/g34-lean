/-
Ported from anthropics/fermats-last-theorem at commit 6e837e75, modified.
Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_AlgebraicGeometry_Etale_of_forall_pullback_snd_localization_atPrime.lean
Copyright 2026 Anthropic, PBC. Licensed under the Apache License, Version 2.0;
see HodgeLean/Ported/FLT/LICENSE and HodgeLean/Ported/FLT/NOTICE.
Modifications: converted to the Lean module system, module paths relocated under
HodgeLean.Ported.FLT, and adapted to Lean v4.36.0 / Mathlib v4.36.0.
-/

module

public import Mathlib
public import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_FormallyUnramified_of_forall_pullback_snd_localization_atPrime
public import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Flat_of_forall_pullback_snd_localization_atPrime
public import HodgeLean.Ported.FLT.P2M.Util

set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 400000

namespace P2MW.S_AlgebraicGeometry_Etale_of_forall_pullback_snd_localization_atPrime

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

public theorem solution
    {R : Type u} [CommRing R] {X : Scheme.{u}} (g : X ⟶ Spec (CommRingCat.of R)) [LocallyOfFinitePresentation g]
    (H : ∀ (p : Ideal R) [p.IsPrime],
      Etale (pullback.snd g (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.AtPrime p)))))) :
    Etale g := by
  haveI : Flat g := AlgebraicGeometry.Flat.of_forall_pullback_snd_localization_atPrime g
    (fun p _ => by haveI := H p; infer_instance)
  haveI : FormallyUnramified g := AlgebraicGeometry.FormallyUnramified.of_forall_pullback_snd_localization_atPrime g
    (fun p _ => by haveI := H p; infer_instance)
  exact Etale.of_formallyUnramified_of_flat g
