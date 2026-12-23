/-
Ported from anthropics/fermats-last-theorem at commit 6e837e75, modified.
Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_AlgebraicGeometry_Polarisation_InPicZero_tensor.lean
Copyright 2026 Anthropic, PBC. Licensed under the Apache License, Version 2.0;
see HodgeLean/Ported/FLT/LICENSE and HodgeLean/Ported/FLT/NOTICE.
Modifications: converted to the Lean module system, module paths relocated under
HodgeLean.Ported.FLT, and adapted to Lean v4.36.0 / Mathlib v4.36.0.
-/

module

public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_PolarisationPicZero
public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_PolarisationRosati
public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_ModulesPullbackMonoidalV2
public import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Scheme_Modules_IsInvertible_tensor_monoidalV2
public import HodgeLean.Ported.FLT.P2M.Util

set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 400000

namespace P2MW.S_AlgebraicGeometry_Polarisation_InPicZero_tensor

set_option autoImplicit false

p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation"

public theorem solution
    (k : Type) [Field k] [IsAlgClosed k] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of k))
    (L : RelativeGroupLaw k f) {M N : A.Modules} (hM : InPicZero f L M) (hN : InPicZero f L N) :
    InPicZero f L (M ⊗ N) := by
  refine ⟨Scheme.Modules.IsInvertible.tensor_monoidalV2 hM.1 hN.1, fun x => ?_⟩
  obtain ⟨eM⟩ := hM.2 x
  obtain ⟨eN⟩ := hN.2 x
  exact ⟨Scheme.Modules.pullbackTensorObjIso (L.translate x) M N ≪≫ (eM ⊗ᵢ eN)⟩
