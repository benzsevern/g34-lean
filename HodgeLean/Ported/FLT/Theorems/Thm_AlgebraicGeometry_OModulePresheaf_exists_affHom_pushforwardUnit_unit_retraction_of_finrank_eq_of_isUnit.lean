/-
Ported from anthropics/fermats-last-theorem at commit 6e837e75, modified.
Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Theorems/Thm_AlgebraicGeometry_OModulePresheaf_exists_affHom_pushforwardUnit_unit_retraction_of_finrank_eq_of_isUnit.lean
Copyright 2026 Anthropic, PBC. Licensed under the Apache License, Version 2.0;
see HodgeLean/Ported/FLT/LICENSE and HodgeLean/Ported/FLT/NOTICE.
Modifications: converted to the Lean module system, module paths relocated under
HodgeLean.Ported.FLT, and adapted to Lean v4.36.0 / Mathlib v4.36.0.
-/

module

public import Mathlib
public import HodgeLean.Ported.NYLL.SchemeTheory.Cohomology.Cech.OrderedAffineCoverCech
public import HodgeLean.Ported.NYLL.SchemeTheory.Cohomology.Sheaves.OModulePresheafHom
public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_OModulePresheafConstructions
public import HodgeLean.Ported.FLT.P2M.Util
public import HodgeLean.Ported.FLT.P2M.Sol.S_AlgebraicGeometry_OModulePresheaf_exists_affHom_pushforwardUnit_unit_retraction_of_finrank_eq_of_isUnit

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 400000

@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry

theorem AlgebraicGeometry.OModulePresheaf.exists_affHom_pushforwardUnit_unit_retraction_of_finrank_eq_of_isUnit
    {R : Type u} [CommRing R] {V W : Scheme.{u}} (π : V ⟶ Spec (.of R))
    (γ : W ⟶ V) [IsFinite γ] [Flat γ] [LocallyOfFinitePresentation γ]
    (d : ℕ) (hd : ∀ x : V, γ.finrank x = d) (hdu : IsUnit ((d : ℕ) : R)) :
    ∃ r : OModulePresheaf.AffHom (OModulePresheaf.pushforwardUnit π γ) (OModulePresheaf.unit π),
      ∀ (U : V.affineOpens) (a : Γ(V, U.1)),
        r.app U (show (OModulePresheaf.pushforwardUnit π γ).obj U.1 from
            (γ.appLE U.1 (γ ⁻¹ᵁ U.1) le_rfl).hom a) =
          (show (OModulePresheaf.unit π).obj U.1 from a) := by p2m_exact_reverting @_root_.P2MW.S_AlgebraicGeometry_OModulePresheaf_exists_affHom_pushforwardUnit_unit_retraction_of_finrank_eq_of_isUnit.solution
