/-
Ported from anthropics/fermats-last-theorem at commit 6e837e75, modified.
Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_AlgebraicGeometry_Scheme_Modules_nonempty_pullback_comp_point_iso_unit.lean
Copyright 2026 Anthropic, PBC. Licensed under the Apache License, Version 2.0;
see HodgeLean/Ported/FLT/LICENSE and HodgeLean/Ported/FLT/NOTICE.
Modifications: converted to the Lean module system, module paths relocated under
HodgeLean.Ported.FLT, and adapted to Lean v4.36.0 / Mathlib v4.36.0.
-/

module

public import Mathlib
public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_RelativePicardFunctor
public import HodgeLean.Ported.FLT.Definitions.Def_SheafOfModules_MonoidalV2
public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_ModulesPullbackMonoidalV2
public import HodgeLean.Ported.FLT.P2M.Util

set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 400000

namespace P2MW.S_AlgebraicGeometry_Scheme_Modules_nonempty_pullback_comp_point_iso_unit

set_option autoImplicit false

universe u

p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry"

noncomputable section

public theorem solution
    {k : Type u} [Field k] {A : Scheme.{u}} (f : A ⟶ Spec (CommRingCat.of k))
    (y : Spec (CommRingCat.of k) ⟶ A) (hy : y ≫ f = 𝟙 _)
    (𝓛 : A.Modules) (h𝓛 : Scheme.Modules.IsInvertible 𝓛) :
    Nonempty ((Scheme.Modules.pullback (f ≫ y)).obj 𝓛 ≅ 𝟙_ (A.Modules)) := by

  have hN := Scheme.Modules.IsInvertible.pullback y h𝓛
  obtain ⟨s⟩ := (inferInstance : Nonempty (Spec (CommRingCat.of k)))
  obtain ⟨U, hsU, ⟨eU⟩⟩ := hN.1 s
  have hU : U = ⊤ := by
    ext z
    exact ⟨fun _ => trivial, fun _ => (Subsingleton.elim s z) ▸ hsU⟩
  subst hU

  let e := (Spec (CommRingCat.of k)).topIso
  have eN : (Scheme.Modules.pullback y).obj 𝓛 ≅ 𝟙_ _ :=
    ((Scheme.Modules.pullbackId _).app _).symm ≪≫
      (Scheme.Modules.pullbackCongr e.inv_hom_id.symm).app _ ≪≫
      ((Scheme.Modules.pullbackComp e.inv e.hom).app _).symm ≪≫
      (Scheme.Modules.pullback e.inv).mapIso eU ≪≫
      Scheme.Modules.pullbackUnitIso e.inv ≪≫ (Scheme.Modules.pullbackTensorUnitObjIso (𝟙 _)).symm ≪≫
      (Scheme.Modules.pullbackId _).app _
  exact ⟨((Scheme.Modules.pullbackComp f y).app 𝓛).symm ≪≫ (Scheme.Modules.pullback f).mapIso eN ≪≫
    Scheme.Modules.pullbackTensorUnitObjIso f⟩
