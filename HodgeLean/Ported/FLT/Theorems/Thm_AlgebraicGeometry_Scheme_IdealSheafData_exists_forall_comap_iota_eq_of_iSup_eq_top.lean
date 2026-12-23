/-
Ported from anthropics/fermats-last-theorem at commit 6e837e75, modified.
Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Theorems/Thm_AlgebraicGeometry_Scheme_IdealSheafData_exists_forall_comap_iota_eq_of_iSup_eq_top.lean
Copyright 2026 Anthropic, PBC. Licensed under the Apache License, Version 2.0;
see HodgeLean/Ported/FLT/LICENSE and HodgeLean/Ported/FLT/NOTICE.
Modifications: converted to the Lean module system, module paths relocated under
HodgeLean.Ported.FLT, and adapted to Lean v4.36.0 / Mathlib v4.36.0.
-/

module

public import Mathlib
public import HodgeLean.Ported.FLT.P2M.Util
public import HodgeLean.Ported.FLT.P2M.Sol.S_AlgebraicGeometry_Scheme_IdealSheafData_exists_forall_comap_iota_eq_of_iSup_eq_top

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 400000

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

universe u

theorem AlgebraicGeometry.Scheme.IdealSheafData.exists_forall_comap_iota_eq_of_iSup_eq_top
    {Y : Scheme.{u}} {ι : Type u} (𝒰 : ι → Y.Opens) (h𝒰 : ⨆ j, 𝒰 j = ⊤)
    (I : ∀ j, (𝒰 j : Scheme.{u}).IdealSheafData)
    (hI : ∀ j k, (I j).comap (Y.homOfLE (inf_le_left : 𝒰 j ⊓ 𝒰 k ≤ 𝒰 j)) =
      (I k).comap (Y.homOfLE (inf_le_right : 𝒰 j ⊓ 𝒰 k ≤ 𝒰 k))) :
    ∃ I₀ : Y.IdealSheafData, ∀ j, I₀.comap (𝒰 j).ι = I j := by p2m_exact_reverting @_root_.P2MW.S_AlgebraicGeometry_Scheme_IdealSheafData_exists_forall_comap_iota_eq_of_iSup_eq_top.solution
