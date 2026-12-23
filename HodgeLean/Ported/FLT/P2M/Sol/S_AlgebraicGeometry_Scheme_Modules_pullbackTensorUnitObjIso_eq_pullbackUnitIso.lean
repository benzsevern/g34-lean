/-
Ported from anthropics/fermats-last-theorem at commit 6e837e75, modified.
Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_AlgebraicGeometry_Scheme_Modules_pullbackTensorUnitObjIso_eq_pullbackUnitIso.lean
Copyright 2026 Anthropic, PBC. Licensed under the Apache License, Version 2.0;
see HodgeLean/Ported/FLT/LICENSE and HodgeLean/Ported/FLT/NOTICE.
Modifications: converted to the Lean module system, module paths relocated under
HodgeLean.Ported.FLT, and adapted to Lean v4.36.0 / Mathlib v4.36.0.
-/

module

public import Mathlib
public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_ModulesPullbackMonoidalV2
public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_RelativePicardFunctor
public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_ModulesSectionsTensorV2
public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_ModulesPullbackLocalSection
public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_ModulesSectionZeroSchemeV2
public import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Scheme_Modules_pullbackTensorUnitObjIso_hom_app_pullbackLocalSection_unitSection_monoidalV2
public import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Scheme_Modules_pullbackUnitIso_hom_app_pullbackLocalSection_toUnitSection_monoidalV2
public import HodgeLean.Ported.FLT.P2M.Util

set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 400000

namespace P2MW.S_AlgebraicGeometry_Scheme_Modules_pullbackTensorUnitObjIso_eq_pullbackUnitIso

set_option autoImplicit false

universe u

p2m_open "CategoryTheory CategoryTheory.MonoidalCategory AlgebraicGeometry"

public theorem solution
    {X Y : Scheme.{u}} (f : X ⟶ Y) :
    Scheme.Modules.pullbackTensorUnitObjIso f = Scheme.Modules.pullbackUnitIso f := by
  refine Iso.ext ?_
  apply AlgebraicGeometry.Scheme.Modules.pullback_hom_ext
  intro U s

  let r : Γ(Y, U) := AlgebraicGeometry.Scheme.Modules.ofUnitSection U s
  have hs : s = r • AlgebraicGeometry.Scheme.Modules.unitSection U :=
    (AlgebraicGeometry.Scheme.Modules.smul_unitSection r).symm

  have lhs : (AlgebraicGeometry.Scheme.Modules.pullbackTensorUnitObjIso f).hom.app (f ⁻¹ᵁ U)
        (AlgebraicGeometry.Scheme.Modules.pullbackLocalSection f s)
      = (f.app U r : Γ(X, f ⁻¹ᵁ U)) := by
    rw [hs, AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_smul, AlgebraicGeometry.Scheme.Modules.Hom.app_smul,
      AlgebraicGeometry.Scheme.Modules.pullbackTensorUnitObjIso_hom_app_pullbackLocalSection_unitSection_monoidalV2,
      AlgebraicGeometry.Scheme.Modules.smul_unitSection]

  have rhs : (AlgebraicGeometry.Scheme.Modules.pullbackUnitIso f).hom.app (f ⁻¹ᵁ U)
        (AlgebraicGeometry.Scheme.Modules.pullbackLocalSection f s)
      = (f.app U r : Γ(X, f ⁻¹ᵁ U)) :=
    AlgebraicGeometry.Scheme.Modules.pullbackUnitIso_hom_app_pullbackLocalSection_toUnitSection_monoidalV2 f U r
  exact lhs.trans rhs.symm
