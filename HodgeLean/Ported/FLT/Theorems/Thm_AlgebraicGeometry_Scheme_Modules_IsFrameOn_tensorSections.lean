/-
Ported from anthropics/fermats-last-theorem at commit 6e837e75, modified.
Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Theorems/Thm_AlgebraicGeometry_Scheme_Modules_IsFrameOn_tensorSections.lean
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
public import HodgeLean.Ported.FLT.P2M.Sol.S_AlgebraicGeometry_Scheme_Modules_IsFrameOn_tensorSections

set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 400000

@[expose] public section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry

theorem _root_.HodgeLean.Ported.FLT.AlgebraicGeometry.Scheme.Modules.IsFrameOn.tensorSections
    {X : AlgebraicGeometry.Scheme.{u}} {L M : X.Modules} {U V : X.Opens}
    {s : Γ(L, U)} {t : Γ(M, U)}
    (hs : AlgebraicGeometry.Scheme.Modules.IsFrameOn s V)
    (ht : AlgebraicGeometry.Scheme.Modules.IsFrameOn t V) :
    AlgebraicGeometry.Scheme.Modules.IsFrameOn
      (AlgebraicGeometry.Scheme.Modules.tensorSections s t) V := by p2m_exact_reverting @_root_.P2MW.S_AlgebraicGeometry_Scheme_Modules_IsFrameOn_tensorSections.solution
