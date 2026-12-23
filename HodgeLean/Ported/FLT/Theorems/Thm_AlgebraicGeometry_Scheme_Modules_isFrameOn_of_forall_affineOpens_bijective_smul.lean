/-
Ported from anthropics/fermats-last-theorem at commit 6e837e75, modified.
Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Theorems/Thm_AlgebraicGeometry_Scheme_Modules_isFrameOn_of_forall_affineOpens_bijective_smul.lean
Copyright 2026 Anthropic, PBC. Licensed under the Apache License, Version 2.0;
see HodgeLean/Ported/FLT/LICENSE and HodgeLean/Ported/FLT/NOTICE.
Modifications: converted to the Lean module system, module paths relocated under
HodgeLean.Ported.FLT, and adapted to Lean v4.36.0 / Mathlib v4.36.0.
-/

module

public import Mathlib
public import HodgeLean.Ported.FLT.Definitions.Def_SheafOfModules_MonoidalV2
public import HodgeLean.Ported.NYLL.SchemeTheory.Modules.Tensor.TensorPowers
public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_ModulesSectionsTensorV2
public import HodgeLean.Ported.FLT.P2M.Util
public import HodgeLean.Ported.FLT.P2M.Sol.S_AlgebraicGeometry_Scheme_Modules_isFrameOn_of_forall_affineOpens_bijective_smul

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 400000

@[expose] public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry

universe u

theorem AlgebraicGeometry.Scheme.Modules.isFrameOn_of_forall_affineOpens_bijective_smul
    {X : Scheme.{u}} (N : X.Modules) (U : X.Opens) (s : Γ(N, U))
    (h : ∀ (W : X.affineOpens) (hW : W.1 ≤ U),
      Function.Bijective (fun a : Γ(X, W.1) => a • (N.presheaf.map (homOfLE hW).op s : Γ(N, W.1)))) :
    Scheme.Modules.IsFrameOn s U := by p2m_exact_reverting @_root_.P2MW.S_AlgebraicGeometry_Scheme_Modules_isFrameOn_of_forall_affineOpens_bijective_smul.solution
