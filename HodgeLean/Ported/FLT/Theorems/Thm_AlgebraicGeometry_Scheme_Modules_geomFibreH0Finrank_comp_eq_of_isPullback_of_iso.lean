/-
Ported from anthropics/fermats-last-theorem at commit 6e837e75, modified.
Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Theorems/Thm_AlgebraicGeometry_Scheme_Modules_geomFibreH0Finrank_comp_eq_of_isPullback_of_iso.lean
Copyright 2026 Anthropic, PBC. Licensed under the Apache License, Version 2.0;
see HodgeLean/Ported/FLT/LICENSE and HodgeLean/Ported/FLT/NOTICE.
Modifications: converted to the Lean module system, module paths relocated under
HodgeLean.Ported.FLT, and adapted to Lean v4.36.0 / Mathlib v4.36.0.
-/

module

public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_PolarisedAbelianScheme
public import HodgeLean.Ported.FLT.P2M.Util
public import HodgeLean.Ported.FLT.P2M.Sol.S_AlgebraicGeometry_Scheme_Modules_geomFibreH0Finrank_comp_eq_of_isPullback_of_iso

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 400000

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

theorem AlgebraicGeometry.Scheme.Modules.geomFibreH0Finrank_comp_eq_of_isPullback_of_iso
    {S S₀ : Type u} [CommRing S] [CommRing S₀] (φ : S →+* S₀)
    {A A₀ : Scheme.{u}} (f : A ⟶ Spec (CommRingCat.of S)) (f₀ : A₀ ⟶ Spec (CommRingCat.of S₀))
    (t : A₀ ⟶ A) (ht : IsPullback t f₀ f (Spec.map (CommRingCat.ofHom φ)))
    (M : A.Modules) (M₀ : A₀.Modules) (hiso : Nonempty ((Scheme.Modules.pullback t).obj M ≅ M₀))
    (k : Type u) [Field k] (sk₀ : S₀ →+* k) :
    Scheme.Modules.geomFibreH0Finrank f M k (sk₀.comp φ) = Scheme.Modules.geomFibreH0Finrank f₀ M₀ k sk₀ := by p2m_exact_reverting @_root_.P2MW.S_AlgebraicGeometry_Scheme_Modules_geomFibreH0Finrank_comp_eq_of_isPullback_of_iso.solution
