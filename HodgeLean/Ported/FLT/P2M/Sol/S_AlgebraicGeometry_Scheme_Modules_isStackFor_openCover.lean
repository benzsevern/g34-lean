/-
Ported from anthropics/fermats-last-theorem at commit 6e837e75, modified.
Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_AlgebraicGeometry_Scheme_Modules_isStackFor_openCover.lean
Copyright 2026 Anthropic, PBC. Licensed under the Apache License, Version 2.0;
see HodgeLean/Ported/FLT/LICENSE and HodgeLean/Ported/FLT/NOTICE.
Modifications: converted to the Lean module system, module paths relocated under
HodgeLean.Ported.FLT, and adapted to Lean v4.36.0 / Mathlib v4.36.0.
-/

module

public import Mathlib
public import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Scheme_Modules_toDescentData_map_bijective_of_openCover
public import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Scheme_Modules_toDescentData_essSurj_of_openCover
public import HodgeLean.Ported.FLT.P2M.Util

set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 400000

namespace P2MW.S_AlgebraicGeometry_Scheme_Modules_isStackFor_openCover

set_option autoImplicit false

universe v u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

public theorem solution (Y : Scheme.{u}) (𝒰 : Y.OpenCover) :
    ((Scheme.Modules.pseudofunctor.{u}).comp Bicategory.Adj.forget₁).IsStackFor
      (Presieve.ofArrows 𝒰.X 𝒰.f) := by
  rw [Pseudofunctor.isStackFor_ofArrows_iff]
  set F := ((Scheme.Modules.pseudofunctor.{u}).comp Bicategory.Adj.forget₁).toDescentData 𝒰.f with hF
  have hcov : ∀ y : Y, ∃ i, y ∈ Set.range (𝒰.f i).base := fun y => ⟨𝒰.idx y, 𝒰.covers y⟩
  haveI : F.Faithful :=
    ⟨fun {L₁ L₂} => (Scheme.Modules.toDescentData_map_bijective_of_openCover 𝒰.f hcov L₁ L₂).1⟩
  haveI : F.Full :=
    ⟨fun {L₁ L₂} φ => ⟨_, ((Scheme.Modules.toDescentData_map_bijective_of_openCover 𝒰.f hcov L₁ L₂).2 φ).choose_spec⟩⟩
  haveI : F.EssSurj := Scheme.Modules.toDescentData_essSurj_of_openCover 𝒰.f hcov
  exact { faithful := inferInstance, full := inferInstance, essSurj := inferInstance }
