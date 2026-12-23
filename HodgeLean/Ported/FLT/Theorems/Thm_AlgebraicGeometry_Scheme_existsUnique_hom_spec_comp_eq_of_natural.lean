/-
Ported from anthropics/fermats-last-theorem at commit 6e837e75, modified.
Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Theorems/Thm_AlgebraicGeometry_Scheme_existsUnique_hom_spec_comp_eq_of_natural.lean
Copyright 2026 Anthropic, PBC. Licensed under the Apache License, Version 2.0;
see HodgeLean/Ported/FLT/LICENSE and HodgeLean/Ported/FLT/NOTICE.
Modifications: converted to the Lean module system, module paths relocated under
HodgeLean.Ported.FLT, and adapted to Lean v4.36.0 / Mathlib v4.36.0.
-/

module

public import Mathlib
public import HodgeLean.Ported.FLT.P2M.Util
public import HodgeLean.Ported.FLT.P2M.Sol.S_AlgebraicGeometry_Scheme_existsUnique_hom_spec_comp_eq_of_natural

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 400000

@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry

theorem AlgebraicGeometry.Scheme.existsUnique_hom_spec_comp_eq_of_natural
    {R : Type u} [CommRing R] {Z Y : Scheme.{u}}
    (fZ : Z ⟶ Spec (CommRingCat.of R)) (fY : Y ⟶ Spec (CommRingCat.of R))

    (η : ∀ (C : Type u) [CommRing C] [Algebra R C] (z : Spec (CommRingCat.of C) ⟶ Z),
      z ≫ fZ = Spec.map (CommRingCat.ofHom (algebraMap R C)) → (Spec (CommRingCat.of C) ⟶ Y))

    (hη_over : ∀ (C : Type u) [CommRing C] [Algebra R C] (z : Spec (CommRingCat.of C) ⟶ Z)
      (hz : z ≫ fZ = Spec.map (CommRingCat.ofHom (algebraMap R C))),
      η C z hz ≫ fY = Spec.map (CommRingCat.ofHom (algebraMap R C)))

    (hη_nat : ∀ (C C' : Type u) [CommRing C] [Algebra R C] [CommRing C'] [Algebra R C'] (φ : C →ₐ[R] C')
      (z : Spec (CommRingCat.of C) ⟶ Z) (hz : z ≫ fZ = Spec.map (CommRingCat.ofHom (algebraMap R C)))
      (hz' : (Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ z) ≫ fZ = Spec.map (CommRingCat.ofHom (algebraMap R C'))),
      η C' (Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ z) hz' = Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ η C z hz) :
    ∃ u : Z ⟶ Y, u ≫ fY = fZ ∧
      (∀ (C : Type u) [CommRing C] [Algebra R C] (z : Spec (CommRingCat.of C) ⟶ Z)
        (hz : z ≫ fZ = Spec.map (CommRingCat.ofHom (algebraMap R C))), z ≫ u = η C z hz) ∧
      ∀ v : Z ⟶ Y,
        (∀ (C : Type u) [CommRing C] [Algebra R C] (z : Spec (CommRingCat.of C) ⟶ Z)
          (hz : z ≫ fZ = Spec.map (CommRingCat.ofHom (algebraMap R C))), z ≫ v = η C z hz) → v = u := by p2m_exact_reverting @_root_.P2MW.S_AlgebraicGeometry_Scheme_existsUnique_hom_spec_comp_eq_of_natural.solution
