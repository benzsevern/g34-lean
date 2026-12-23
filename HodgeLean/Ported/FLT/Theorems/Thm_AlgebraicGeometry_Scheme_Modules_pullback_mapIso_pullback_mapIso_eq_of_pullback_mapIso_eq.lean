/-
Ported from anthropics/fermats-last-theorem at commit 6e837e75, modified.
Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Theorems/Thm_AlgebraicGeometry_Scheme_Modules_pullback_mapIso_pullback_mapIso_eq_of_pullback_mapIso_eq.lean
Copyright 2026 Anthropic, PBC. Licensed under the Apache License, Version 2.0;
see HodgeLean/Ported/FLT/LICENSE and HodgeLean/Ported/FLT/NOTICE.
Modifications: converted to the Lean module system, module paths relocated under
HodgeLean.Ported.FLT, and adapted to Lean v4.36.0 / Mathlib v4.36.0.
-/

module

public import Mathlib
public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_RelativePicardFunctor
public import HodgeLean.Ported.FLT.P2M.Util
public import HodgeLean.Ported.FLT.P2M.Sol.S_AlgebraicGeometry_Scheme_Modules_pullback_mapIso_pullback_mapIso_eq_of_pullback_mapIso_eq

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 400000

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

theorem AlgebraicGeometry.Scheme.Modules.pullback_mapIso_pullback_mapIso_eq_of_pullback_mapIso_eq
    {A A' B B' : Scheme.{u}} (g : A' ⟶ A) (e : B ⟶ A) (e' : B' ⟶ A') (u : B' ⟶ B) (hsq : e' ≫ g = u ≫ e)
    (L M : A.Modules)
    (ρL : (Scheme.Modules.pullback e).obj L ≅ SheafOfModules.unit B.ringCatSheaf)
    (ρM : (Scheme.Modules.pullback e).obj M ≅ SheafOfModules.unit B.ringCatSheaf)
    (φ : L ≅ M) (hφ : (Scheme.Modules.pullback e).mapIso φ = ρL ≪≫ ρM.symm) :
    (Scheme.Modules.pullback e').mapIso ((Scheme.Modules.pullback g).mapIso φ) =
      ((Scheme.Modules.pullbackComp e' g).app L ≪≫ (Scheme.Modules.pullbackCongr hsq).app L ≪≫
          ((Scheme.Modules.pullbackComp u e).app L).symm ≪≫ (Scheme.Modules.pullback u).mapIso ρL ≪≫
          Scheme.Modules.pullbackUnitIso u) ≪≫
        ((Scheme.Modules.pullbackComp e' g).app M ≪≫ (Scheme.Modules.pullbackCongr hsq).app M ≪≫
          ((Scheme.Modules.pullbackComp u e).app M).symm ≪≫ (Scheme.Modules.pullback u).mapIso ρM ≪≫
          Scheme.Modules.pullbackUnitIso u).symm := by p2m_exact_reverting @_root_.P2MW.S_AlgebraicGeometry_Scheme_Modules_pullback_mapIso_pullback_mapIso_eq_of_pullback_mapIso_eq.solution
