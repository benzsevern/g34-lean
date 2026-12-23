/-
Ported from anthropics/fermats-last-theorem at commit 6e837e75, modified.
Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Theorems/Thm_AlgebraicGeometry_Scheme_Modules_IsFrameOn_nonempty_pullback_iso_unit.lean
Copyright 2026 Anthropic, PBC. Licensed under the Apache License, Version 2.0;
see HodgeLean/Ported/FLT/LICENSE and HodgeLean/Ported/FLT/NOTICE.
Modifications: converted to the Lean module system, module paths relocated under
HodgeLean.Ported.FLT, and adapted to Lean v4.36.0 / Mathlib v4.36.0.
-/

module

public import Mathlib
public import HodgeLean.Ported.NYLL.SchemeTheory.Modules.PresheafInternalHom
public import HodgeLean.Ported.NYLL.SchemeTheory.Modules.Tensor.SheafificationMonoidal
public import HodgeLean.Ported.NYLL.SchemeTheory.Modules.Tensor.Monoidal
public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_ModulesTensorPow
public import HodgeLean.Ported.NYLL.SchemeTheory.Modules.Frames.Frames
public import HodgeLean.Ported.NYLL.SchemeTheory.Modules.Tensor.TensorSections
public import HodgeLean.Ported.FLT.P2M.Util
public import HodgeLean.Ported.FLT.P2M.Sol.S_AlgebraicGeometry_Scheme_Modules_IsFrameOn_nonempty_pullback_iso_unit

set_option backward.isDefEq.respectTransparency.types false

@[expose] public section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry

theorem _root_.HodgeLean.Ported.FLT.AlgebraicGeometry.Scheme.Modules.IsFrameOn.nonempty_pullback_iso_unit
    {X : AlgebraicGeometry.Scheme.{u}} {M : X.Modules} {U V : X.Opens} {s : Γ(M, U)}
    (h : AlgebraicGeometry.Scheme.Modules.IsFrameOn s V) (W : X.Opens) (hWU : W ≤ U) (hWV : W ≤ V) :
    Nonempty ((AlgebraicGeometry.Scheme.Modules.pullback W.ι).obj M ≅
      SheafOfModules.unit (W : AlgebraicGeometry.Scheme.{u}).ringCatSheaf) := by p2m_exact_reverting @_root_.P2MW.S_AlgebraicGeometry_Scheme_Modules_IsFrameOn_nonempty_pullback_iso_unit.solution
