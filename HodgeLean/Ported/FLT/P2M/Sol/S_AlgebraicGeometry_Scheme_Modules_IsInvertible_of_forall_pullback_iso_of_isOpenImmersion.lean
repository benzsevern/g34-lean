/-
Ported from anthropics/fermats-last-theorem at commit 6e837e75, modified.
Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_AlgebraicGeometry_Scheme_Modules_IsInvertible_of_forall_pullback_iso_of_isOpenImmersion.lean
Copyright 2026 Anthropic, PBC. Licensed under the Apache License, Version 2.0;
see HodgeLean/Ported/FLT/LICENSE and HodgeLean/Ported/FLT/NOTICE.
Modifications: converted to the Lean module system, module paths relocated under
HodgeLean.Ported.FLT, and adapted to Lean v4.36.0 / Mathlib v4.36.0.
-/

module

public import Mathlib
public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_RelativePicardFunctor
public import HodgeLean.Ported.FLT.P2M.Util

set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 400000

namespace P2MW.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_of_forall_pullback_iso_of_isOpenImmersion

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u v

public theorem solution
    {Y : Scheme.{u}} {I : Type v} {X : I → Scheme.{u}} (ι : ∀ i, X i ⟶ Y) [∀ i, IsOpenImmersion (ι i)]
    (hι : ∀ y : ↥Y, ∃ (i : I) (x : ↥(X i)), (ι i).base x = y)
    (M : ∀ i, (X i).Modules) (hM : ∀ i, Scheme.Modules.IsInvertible (M i))
    (Mg : Y.Modules) (ψ : ∀ i, (Scheme.Modules.pullback (ι i)).obj Mg ≅ M i) :
    Scheme.Modules.IsInvertible Mg := by
  refine ⟨fun y => ?_⟩
  obtain ⟨i, x, rfl⟩ := hι y
  obtain ⟨U, hxU, ⟨eU⟩⟩ := (hM i).exists_trivialization x
  let e := Scheme.Hom.isoImage (ι i) U
  have hV : ((ι i) ''ᵁ U).ι = e.inv ≫ U.ι ≫ ι i :=
    (Iso.eq_inv_comp e).mpr (Scheme.Hom.isoImage_hom_ι (ι i) U)
  refine ⟨(ι i) ''ᵁ U, (Scheme.Hom.apply_mem_image_iff (ι i)).mpr hxU, ⟨?_⟩⟩
  exact (Scheme.Modules.pullbackCongr hV).app Mg ≪≫
    ((Scheme.Modules.pullbackComp e.inv (U.ι ≫ ι i)).app Mg).symm ≪≫
    (Scheme.Modules.pullback e.inv).mapIso
      (((Scheme.Modules.pullbackComp U.ι (ι i)).app Mg).symm ≪≫ (Scheme.Modules.pullback U.ι).mapIso (ψ i) ≪≫ eU) ≪≫
    Scheme.Modules.pullbackUnitIso e.inv
