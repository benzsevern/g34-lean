/-
Ported from anthropics/fermats-last-theorem at commit 6e837e75, modified.
Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_AlgebraicGeometry_RelEffCartierDiv_isUniversal_empty.lean
Copyright 2026 Anthropic, PBC. Licensed under the Apache License, Version 2.0;
see HodgeLean/Ported/FLT/LICENSE and HodgeLean/Ported/FLT/NOTICE.
Modifications: converted to the Lean module system, module paths relocated under
HodgeLean.Ported.FLT, and adapted to Lean v4.36.0 / Mathlib v4.36.0.
-/

module

public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_RelEffCartierDivSum
public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_RelEffCartierDivFunctor
public import HodgeLean.Ported.FLT.P2M.Util

set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 400000

namespace P2MW.S_AlgebraicGeometry_RelEffCartierDiv_isUniversal_empty

set_option autoImplicit false

universe u

p2m_open "CategoryTheory CategoryTheory.Limits AlgebraicGeometry P2MW.S_AlgebraicGeometry_RelEffCartierDiv_isUniversal_empty.AlgebraicGeometry"

namespace AlgebraicGeometry
p2m_export "AlgebraicGeometry" "Scheme Scheme.IdealSheafData.comap_top Scheme.IdealSheafData RelEffCartierDiv.empty RelEffCartierDiv.empty_I RelEffCartierDiv"
namespace RelEffCartierDiv
p2m_export "AlgebraicGeometry.RelEffCartierDiv" "empty empty_I I_eq_top_of_degree_zero ext I IsUniversal"
p2m_open "AlgebraicGeometry.RelEffCartierDiv AlgebraicGeometry"

theorem isUniversal_empty_aux {𝒞 S : Scheme.{u}} (f : 𝒞 ⟶ S) :
    (RelEffCartierDiv.empty f (𝟙 S)).IsUniversal := by
  intro T g D
  refine ⟨⟨g, Category.comp_id g⟩, ?_, ?_⟩
  · change (RelEffCartierDiv.empty f (𝟙 S)).I.comap _ = D.I
    rw [RelEffCartierDiv.empty_I, Scheme.IdealSheafData.comap_top, D.I_eq_top_of_degree_zero]
  · rintro ⟨ψ, hψ⟩ -
    exact Subtype.ext ((Category.comp_id ψ).symm.trans hψ)

end AlgebraicGeometry.RelEffCartierDiv

public theorem solution {𝒞 S : Scheme.{u}} (f : 𝒞 ⟶ S) :
    (RelEffCartierDiv.empty f (𝟙 S)).IsUniversal :=
  AlgebraicGeometry.RelEffCartierDiv.isUniversal_empty_aux f
