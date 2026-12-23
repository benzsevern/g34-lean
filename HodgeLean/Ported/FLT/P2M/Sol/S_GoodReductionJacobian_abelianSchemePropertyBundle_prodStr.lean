/-
Ported from anthropics/fermats-last-theorem at commit 6e837e75, modified.
Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_GoodReductionJacobian_abelianSchemePropertyBundle_prodStr.lean
Source: anthropics/fermats-last-theorem (2026), commit 6e837e75, the solution of theorem `GoodReductionJacobian.abelianSchemePropertyBundle_prodStr` (the file above).
Copyright 2026 Anthropic, PBC. Licensed under the Apache License, Version 2.0;
see HodgeLean/Ported/FLT/LICENSE and HodgeLean/Ported/FLT/NOTICE.
Modifications: converted to the Lean module system, module paths relocated under
HodgeLean.Ported.FLT, and adapted to Lean v4.36.0 / Mathlib v4.36.0.
-/

module

public import Mathlib
public import HodgeLean.Ported.FLT.Definitions.Def_JacJ1Iface
public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_RelativeGroupLaw
public import HodgeLean.Ported.FLT.Definitions.Def_GoodReductionJacobian_RelativeGroupLawProd
public import HodgeLean.Ported.FLT.Theorems.Thm_GoodReductionJacobian_AbelianSchemePropertyBundle_geometricallyIntegral
public import HodgeLean.Ported.FLT.P2M.Util

set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 400000

namespace P2MW.S_GoodReductionJacobian_abelianSchemePropertyBundle_prodStr
attribute [-simp] RegularLocalRingQuotientAscent.dualNumberFst_apply

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u

public theorem solution
    {K : Type u} [Field K] {B C : Scheme.{u}} {g : B ⟶ Spec (CommRingCat.of K)}
    {h : C ⟶ Spec (CommRingCat.of K)} (hB : AbelianSchemePropertyBundle K g)
    (hC : AbelianSchemePropertyBundle K h) :
    AbelianSchemePropertyBundle K (prodStr g h) := by
  haveI : Smooth g := hB.smooth
  haveI : Smooth h := hC.smooth
  haveI : IsProper g := hB.proper
  haveI : IsProper h := hC.proper
  haveI : GeometricallyIntegral g := hB.geometricallyIntegral
  haveI : GeometricallyIntegral h := hC.geometricallyIntegral
  haveI : IrreducibleSpace C := GeometricallyIrreducible.irreducibleSpace_of_subsingleton h
  haveI : UniversallyOpen g := UniversallyOpen.of_flat g
  haveI : IrreducibleSpace ↥(pullback g h) := inferInstance
  obtain ⟨GB⟩ := hB.hasGroupLaw
  obtain ⟨GC⟩ := hC.hasGroupLaw
  refine ⟨inferInstance, inferInstance, fun s => ?_, ⟨GB.prod GC⟩⟩
  have hs : (prodStr g h).base ⁻¹' {s} = Set.univ :=
    Set.eq_univ_of_forall fun a => Subsingleton.elim _ _
  rw [hs, ← connectedSpace_iff_univ]
  infer_instance
