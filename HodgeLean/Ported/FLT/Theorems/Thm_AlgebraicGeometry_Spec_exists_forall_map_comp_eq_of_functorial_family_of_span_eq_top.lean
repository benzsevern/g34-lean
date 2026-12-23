/-
Ported from anthropics/fermats-last-theorem at commit 6e837e75, modified.
Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Theorems/Thm_AlgebraicGeometry_Spec_exists_forall_map_comp_eq_of_functorial_family_of_span_eq_top.lean
Copyright 2026 Anthropic, PBC. Licensed under the Apache License, Version 2.0;
see HodgeLean/Ported/FLT/LICENSE and HodgeLean/Ported/FLT/NOTICE.
Modifications: converted to the Lean module system, module paths relocated under
HodgeLean.Ported.FLT, and adapted to Lean v4.36.0 / Mathlib v4.36.0.
-/

module

public import Mathlib
public import HodgeLean.Ported.FLT.P2M.Util
public import HodgeLean.Ported.FLT.P2M.Sol.S_AlgebraicGeometry_Spec_exists_forall_map_comp_eq_of_functorial_family_of_span_eq_top

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 400000

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem AlgebraicGeometry.Spec.exists_forall_map_comp_eq_of_functorial_family_of_span_eq_top
    {S : Type} [CommRing S] {Y : Scheme.{0}}

    (adm : ∀ (S' : Type) [CommRing S'], (S →+* S') → Prop)
    (hadm : ∀ (S' S'' : Type) [CommRing S'] [CommRing S''] (ψ : S →+* S') (χ : S' →+* S''),
      adm S' ψ → adm S'' (χ.comp ψ))

    (z : ∀ (S' : Type) [CommRing S'] (ψ : S →+* S'), adm S' ψ → (Spec (CommRingCat.of S') ⟶ Y))
    (hz : ∀ (S' S'' : Type) [CommRing S'] [CommRing S''] (ψ : S →+* S') (hψ : adm S' ψ) (χ : S' →+* S'')
      (hχ : adm S'' (χ.comp ψ)), z S'' (χ.comp ψ) hχ = Spec.map (CommRingCat.ofHom χ) ≫ z S' ψ hψ)

    (R : Set S) (hR : Ideal.span R = ⊤)
    (hcov : ∀ r ∈ R, adm (Localization.Away r) (algebraMap S (Localization.Away r))) :
    ∃ q : Spec (CommRingCat.of S) ⟶ Y,
      (∀ (S' : Type) [CommRing S'] (ψ : S →+* S') (hψ : adm S' ψ), Spec.map (CommRingCat.ofHom ψ) ≫ q = z S' ψ hψ) ∧
      ∀ q' : Spec (CommRingCat.of S) ⟶ Y,
        (∀ r (hr : r ∈ R), Spec.map (CommRingCat.ofHom (algebraMap S (Localization.Away r))) ≫ q' =
          z (Localization.Away r) (algebraMap S (Localization.Away r)) (hcov r hr)) → q' = q := by p2m_exact_reverting @_root_.P2MW.S_AlgebraicGeometry_Spec_exists_forall_map_comp_eq_of_functorial_family_of_span_eq_top.solution
