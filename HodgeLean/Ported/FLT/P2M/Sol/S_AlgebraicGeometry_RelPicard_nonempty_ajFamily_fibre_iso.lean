/-
Ported from anthropics/fermats-last-theorem at commit 6e837e75, modified.
Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_AlgebraicGeometry_RelPicard_nonempty_ajFamily_fibre_iso.lean
Copyright 2026 Anthropic, PBC. Licensed under the Apache License, Version 2.0;
see HodgeLean/Ported/FLT/LICENSE and HodgeLean/Ported/FLT/NOTICE.
Modifications: converted to the Lean module system, module paths relocated under
HodgeLean.Ported.FLT, and adapted to Lean v4.36.0 / Mathlib v4.36.0.
-/

module

public import Mathlib
public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_RelPicardAbelJacobiFamily
public import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_RelEffCartierDiv_isInvertible_I
public import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_RelEffCartierDiv_pullbackAlong_ofPoint
public import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Scheme_IdealSheafData_IsInvertible_nonempty_pullback_invModule_iso
public import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Scheme_IdealSheafData_IsInvertible_isIso_pullbackModuleComparison
public import HodgeLean.Ported.FLT.P2M.Util

set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 400000

namespace P2MW.S_AlgebraicGeometry_RelPicard_nonempty_ajFamily_fibre_iso

set_option autoImplicit false

universe u

p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry AlgebraicGeometry.RelPicard NeronModelInfra GoodReductionJacobian"

public theorem solution
    {k : Type u} [Field k] {A : Scheme.{u}} {a : A ⟶ Spec (CommRingCat.of k)}
    [IsSeparated a] [SmoothOfRelativeDimension 1 a]
    (ε t : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) a) :
    Nonempty ((Scheme.Modules.pullback (baseChangeSnd a t)).obj (ajFamily (a := a) ε) ≅
      pointSubBasepointModule (a := a) t ε) :=
  by
  rw [baseChangeSnd_eq_mapOnProdOver]

  have hΔ : (diagDiv (a := a)).pullbackAlong t.1 t.2 = RelEffCartierDiv.ofPoint a t.1 t.2 :=
    (RelEffCartierDiv.pullbackAlong_ofPoint a (𝟙 A) (Category.id_comp a) t.1 t.2).trans
      (RelEffCartierDiv.ofPoint_congr a (Category.comp_id _) _ _)
  have hE : (constDiv (a := a) ε).pullbackAlong t.1 t.2 = RelEffCartierDiv.ofPoint a ε.1 ε.2 :=
    (RelEffCartierDiv.pullbackAlong_ofPoint a (a ≫ ε.1) (comp_point_comp ε) t.1 t.2).trans
      (RelEffCartierDiv.ofPoint_congr a (by rw [← Category.assoc, t.2, Category.id_comp]) _ _)

  have hΔ' : (diagDiv (a := a)).I.comap (mapOnProdOver a t.1 t.2) = (RelEffCartierDiv.ofPoint a t.1 t.2).I :=
    congrArg RelEffCartierDiv.I hΔ
  have hE' : (constDiv (a := a) ε).I.comap (mapOnProdOver a t.1 t.2) = (RelEffCartierDiv.ofPoint a ε.1 ε.2).I :=
    congrArg RelEffCartierDiv.I hE
  have hcΔ : (HodgeLean.Ported.FLT.AlgebraicGeometry.Scheme.IdealSheafData.IsInvertible ((diagDiv (a := a)).I.comap (mapOnProdOver a t.1 t.2))) :=
    RelEffCartierDiv.isInvertible_I ((diagDiv (a := a)).pullbackAlong t.1 t.2)
  have hcE : (HodgeLean.Ported.FLT.AlgebraicGeometry.Scheme.IdealSheafData.IsInvertible ((constDiv (a := a) ε).I.comap (mapOnProdOver a t.1 t.2))) :=
    RelEffCartierDiv.isInvertible_I ((constDiv (a := a) ε).pullbackAlong t.1 t.2)

  obtain ⟨iΔ⟩ := HodgeLean.Ported.FLT.AlgebraicGeometry.Scheme.IdealSheafData.IsInvertible.nonempty_pullback_invModule_iso (mapOnProdOver a t.1 t.2)
    (RelEffCartierDiv.isInvertible_I (diagDiv (a := a))) hcΔ
  let iE : (Scheme.Modules.pullback (mapOnProdOver a t.1 t.2)).obj (constDiv (a := a) ε).I.module ≅
      ((constDiv (a := a) ε).I.comap (mapOnProdOver a t.1 t.2)).module :=
    @asIso _ _ _ _ ((constDiv (a := a) ε).I.pullbackModuleComparison (mapOnProdOver a t.1 t.2))
      (HodgeLean.Ported.FLT.AlgebraicGeometry.Scheme.IdealSheafData.IsInvertible.isIso_pullbackModuleComparison (mapOnProdOver a t.1 t.2)
        (RelEffCartierDiv.isInvertible_I (constDiv (a := a) ε)) hcE)
  refine ⟨Scheme.Modules.pullbackTensorObjIso _ _ _ ≪≫ (?_ ⊗ᵢ ?_)⟩
  · exact iΔ ≪≫ eqToIso (congrArg Scheme.IdealSheafData.invModule hΔ')
  · exact iE ≪≫ eqToIso (congrArg Scheme.IdealSheafData.module hE')
