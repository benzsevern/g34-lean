/-
Ported from anthropics/fermats-last-theorem at commit 6e837e75, modified.
Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Theorems/Thm_AlgebraicGeometry_formallyUnramified_of_forall_specMap_comp_eq_imp_eq.lean
Copyright 2026 Anthropic, PBC. Licensed under the Apache License, Version 2.0;
see HodgeLean/Ported/FLT/LICENSE and HodgeLean/Ported/FLT/NOTICE.
Modifications: converted to the Lean module system, module paths relocated under
HodgeLean.Ported.FLT, and adapted to Lean v4.36.0 / Mathlib v4.36.0.
-/

module

public import Mathlib
public import HodgeLean.Ported.FLT.P2M.Util
public import HodgeLean.Ported.FLT.P2M.Sol.S_AlgebraicGeometry_formallyUnramified_of_forall_specMap_comp_eq_imp_eq

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 400000

@[expose] public section

universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem AlgebraicGeometry.formallyUnramified_of_forall_specMap_comp_eq_imp_eq
    {S : Type u} [CommRing S] {H : Scheme.{u}} (q : H ⟶ Spec (CommRingCat.of S))
    (huniq : ∀ (S' S'' : Type u) [CommRing S'] [CommRing S''] (ψ : S' →+* S''), Function.Surjective ψ →
      RingHom.ker ψ ^ 2 = ⊥ →
      ∀ (s : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S)) (x₁ x₂ : Spec (CommRingCat.of S') ⟶ H),
        x₁ ≫ q = s → x₂ ≫ q = s →
        Spec.map (CommRingCat.ofHom ψ) ≫ x₁ = Spec.map (CommRingCat.ofHom ψ) ≫ x₂ → x₁ = x₂) :
    FormallyUnramified q := by p2m_exact_reverting @_root_.P2MW.S_AlgebraicGeometry_formallyUnramified_of_forall_specMap_comp_eq_imp_eq.solution
