/-
Ported from anthropics/fermats-last-theorem at commit 6e837e75, modified.
Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_AlgebraicGeometry_Scheme_Modules_app_pullbackTensorPowIso_tensorPowMapIso_tensorPowAdd_tensorSections.lean
Copyright 2026 Anthropic, PBC. Licensed under the Apache License, Version 2.0;
see HodgeLean/Ported/FLT/LICENSE and HodgeLean/Ported/FLT/NOTICE.
Modifications: converted to the Lean module system, module paths relocated under
HodgeLean.Ported.FLT, and adapted to Lean v4.36.0 / Mathlib v4.36.0.
-/

module

public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_GradedOAlgebraSectionRing
public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_ModulesPullbackLocalSection
public import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Scheme_Modules_map_tensorPowAdd_hom_comp_pullbackTensorPowIso_tensorPowMapIso_hom
public import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Scheme_Modules_pullbackTensorObjIso_hom_app_pullbackLocalSection_monoidalV2
public import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Scheme_Modules_tensorHom_app_tensorSections_monoidalV2
public import HodgeLean.Ported.FLT.P2M.Util

set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 400000

namespace P2MW.S_AlgebraicGeometry_Scheme_Modules_app_pullbackTensorPowIso_tensorPowMapIso_tensorPowAdd_tensorSections

set_option autoImplicit false

universe u

p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules"

public theorem solution
    {X X' : Scheme.{u}} (c : X' ⟶ X) (L : X.Modules) (L' : X'.Modules) (e : (Scheme.Modules.pullback c).obj L ≅ L')
    (m n : ℕ) (s : Γ(L.tensorPow m, ⊤)) (t : Γ(L.tensorPow n, ⊤)) :
    ((HodgeLean.Ported.FLT.AlgebraicGeometry.Scheme.Modules.pullbackTensorPowIso c L (m + n) ≪≫ HodgeLean.Ported.FLT.AlgebraicGeometry.Scheme.Modules.tensorPowMapIso e (m + n)).hom.app ⊤)
        ((((Scheme.Modules.pullbackPushforwardAdjunction c).unit.app (L.tensorPow (m + n))).app ⊤)
          (((HodgeLean.Ported.FLT.AlgebraicGeometry.Scheme.Modules.tensorPowAdd L m n).hom.app ⊤) (Scheme.Modules.tensorSections s t)))
      = ((HodgeLean.Ported.FLT.AlgebraicGeometry.Scheme.Modules.tensorPowAdd L' m n).hom.app ⊤)
          (Scheme.Modules.tensorSections
            (((HodgeLean.Ported.FLT.AlgebraicGeometry.Scheme.Modules.pullbackTensorPowIso c L m ≪≫ HodgeLean.Ported.FLT.AlgebraicGeometry.Scheme.Modules.tensorPowMapIso e m).hom.app ⊤) ((((Scheme.Modules.pullbackPushforwardAdjunction c).unit.app (L.tensorPow m)).app ⊤) s))
            (((HodgeLean.Ported.FLT.AlgebraicGeometry.Scheme.Modules.pullbackTensorPowIso c L n ≪≫ HodgeLean.Ported.FLT.AlgebraicGeometry.Scheme.Modules.tensorPowMapIso e n).hom.app ⊤) ((((Scheme.Modules.pullbackPushforwardAdjunction c).unit.app (L.tensorPow n)).app ⊤) t))) := by
  have key := AlgebraicGeometry.Scheme.Modules.map_tensorPowAdd_hom_comp_pullbackTensorPowIso_tensorPowMapIso_hom c L L' e m n
  have h := congrArg (fun φ => (Scheme.Modules.Hom.app φ ⊤)
    (Scheme.Modules.pullbackLocalSection c (Scheme.Modules.tensorSections s t))) key
  simp only [Scheme.Modules.Hom.comp_app, CategoryTheory.comp_apply] at h
  have e1 : Scheme.Modules.pullbackLocalSection c ((HodgeLean.Ported.FLT.AlgebraicGeometry.Scheme.Modules.tensorPowAdd L m n).hom.app ⊤ (Scheme.Modules.tensorSections s t)) =
      ((Scheme.Modules.pullback c).map (HodgeLean.Ported.FLT.AlgebraicGeometry.Scheme.Modules.tensorPowAdd L m n).hom).app ⊤
        (Scheme.Modules.pullbackLocalSection c (Scheme.Modules.tensorSections s t)) :=
    Scheme.Modules.pullbackLocalSection_app c (HodgeLean.Ported.FLT.AlgebraicGeometry.Scheme.Modules.tensorPowAdd L m n).hom (Scheme.Modules.tensorSections s t)
  have e2 : (Scheme.Modules.pullbackTensorObjIso c (L.tensorPow m) (L.tensorPow n)).hom.app ⊤
        (Scheme.Modules.pullbackLocalSection c (Scheme.Modules.tensorSections s t)) =
      Scheme.Modules.tensorSections (Scheme.Modules.pullbackLocalSection c s) (Scheme.Modules.pullbackLocalSection c t) :=
    AlgebraicGeometry.Scheme.Modules.pullbackTensorObjIso_hom_app_pullbackLocalSection_monoidalV2 c s t
  have e3 := AlgebraicGeometry.Scheme.Modules.tensorHom_app_tensorSections_monoidalV2
    (HodgeLean.Ported.FLT.AlgebraicGeometry.Scheme.Modules.pullbackTensorPowIso c L m ≪≫ HodgeLean.Ported.FLT.AlgebraicGeometry.Scheme.Modules.tensorPowMapIso e m).hom
    (HodgeLean.Ported.FLT.AlgebraicGeometry.Scheme.Modules.pullbackTensorPowIso c L n ≪≫ HodgeLean.Ported.FLT.AlgebraicGeometry.Scheme.Modules.tensorPowMapIso e n).hom
    (U := ⊤) (Scheme.Modules.pullbackLocalSection c s) (Scheme.Modules.pullbackLocalSection c t)
  change (HodgeLean.Ported.FLT.AlgebraicGeometry.Scheme.Modules.pullbackTensorPowIso c L (m + n) ≪≫ HodgeLean.Ported.FLT.AlgebraicGeometry.Scheme.Modules.tensorPowMapIso e (m + n)).hom.app ⊤
      (Scheme.Modules.pullbackLocalSection c ((HodgeLean.Ported.FLT.AlgebraicGeometry.Scheme.Modules.tensorPowAdd L m n).hom.app ⊤ (Scheme.Modules.tensorSections s t))) =
    (HodgeLean.Ported.FLT.AlgebraicGeometry.Scheme.Modules.tensorPowAdd L' m n).hom.app ⊤
      (Scheme.Modules.tensorSections
        ((HodgeLean.Ported.FLT.AlgebraicGeometry.Scheme.Modules.pullbackTensorPowIso c L m ≪≫ HodgeLean.Ported.FLT.AlgebraicGeometry.Scheme.Modules.tensorPowMapIso e m).hom.app ⊤ (Scheme.Modules.pullbackLocalSection c s))
        ((HodgeLean.Ported.FLT.AlgebraicGeometry.Scheme.Modules.pullbackTensorPowIso c L n ≪≫ HodgeLean.Ported.FLT.AlgebraicGeometry.Scheme.Modules.tensorPowMapIso e n).hom.app ⊤ (Scheme.Modules.pullbackLocalSection c t)))
  rw [e1, h, e2]
  exact congrArg ((HodgeLean.Ported.FLT.AlgebraicGeometry.Scheme.Modules.tensorPowAdd L' m n).hom.app ⊤) e3
