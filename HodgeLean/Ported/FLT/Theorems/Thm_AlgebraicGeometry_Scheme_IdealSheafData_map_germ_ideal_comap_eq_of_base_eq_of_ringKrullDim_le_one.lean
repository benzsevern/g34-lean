/-
Ported from anthropics/fermats-last-theorem at commit 6e837e75, modified.
Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Theorems/Thm_AlgebraicGeometry_Scheme_IdealSheafData_map_germ_ideal_comap_eq_of_base_eq_of_ringKrullDim_le_one.lean
Copyright 2026 Anthropic, PBC. Licensed under the Apache License, Version 2.0;
see HodgeLean/Ported/FLT/LICENSE and HodgeLean/Ported/FLT/NOTICE.
Modifications: converted to the Lean module system, module paths relocated under
HodgeLean.Ported.FLT, and adapted to Lean v4.36.0 / Mathlib v4.36.0.
-/

module

public import Mathlib
public import HodgeLean.Ported.FLT.P2M.Util
public import HodgeLean.Ported.FLT.P2M.Sol.S_AlgebraicGeometry_Scheme_IdealSheafData_map_germ_ideal_comap_eq_of_base_eq_of_ringKrullDim_le_one

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 400000

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem AlgebraicGeometry.Scheme.IdealSheafData.map_germ_ideal_comap_eq_of_base_eq_of_ringKrullDim_le_one
    {X : Scheme.{u}} (I : X.IdealSheafData) (σ : X ≅ X) (x : X) (hx : σ.hom.base x = x)
    [IsNoetherianRing (X.presheaf.stalk x)] [IsDomain (X.presheaf.stalk x)]
    [IsIntegrallyClosed (X.presheaf.stalk x)] (hdim : ringKrullDim (X.presheaf.stalk x) ≤ 1)
    (U : X.affineOpens) (hxU : x ∈ (U : X.Opens)) :
    Ideal.map (X.presheaf.germ U x hxU).hom ((I.comap σ.hom).ideal U) =
      Ideal.map (X.presheaf.germ U x hxU).hom (I.ideal U) := by p2m_exact_reverting @_root_.P2MW.S_AlgebraicGeometry_Scheme_IdealSheafData_map_germ_ideal_comap_eq_of_base_eq_of_ringKrullDim_le_one.solution
