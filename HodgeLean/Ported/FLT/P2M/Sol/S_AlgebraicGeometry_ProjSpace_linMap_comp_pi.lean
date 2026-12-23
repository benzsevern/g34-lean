/-
Ported from anthropics/fermats-last-theorem at commit 6e837e75, modified.
Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_AlgebraicGeometry_ProjSpace_linMap_comp_pi.lean
Copyright 2026 Anthropic, PBC. Licensed under the Apache License, Version 2.0;
see HodgeLean/Ported/FLT/LICENSE and HodgeLean/Ported/FLT/NOTICE.
Modifications: converted to the Lean module system, module paths relocated under
HodgeLean.Ported.FLT, and adapted to Lean v4.36.0 / Mathlib v4.36.0.
-/

module

public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_ProjSpaceLinMap
public import HodgeLean.Ported.FLT.P2M.Util

set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 400000

namespace P2MW.S_AlgebraicGeometry_ProjSpace_linMap_comp_pi

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry HomogeneousLocalization
open scoped BigOperators

attribute [local instance] MvPolynomial.gradedAlgebra

namespace K79Pi

open AlgebraicGeometry.ProjSpace

theorem awayMap_comp_fromZero_comp_grad0 {R : Type u} [CommRing R] (n : ℕ)
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R) {s : MvPolynomial (Fin (n + 1)) R} :
    ((Away.map (linSubst R n M) s).comp
        (fromZeroRingHom (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) _)).comp (grad0Equiv R n).toRingHom =
      (fromZeroRingHom (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) _).comp (grad0Equiv R n).toRingHom := by
  refine RingHom.ext fun r => ?_
  change Away.map (linSubst R n M) s (HomogeneousLocalization.mk _) = HomogeneousLocalization.mk _
  rw [Away.map, HomogeneousLocalization.map_mk]
  apply HomogeneousLocalization.val_injective
  simp only [HomogeneousLocalization.val_mk]
  congr 1
  · exact linSubst_C R n M r
  · exact Subtype.ext (map_one _)

end K79Pi

set_option backward.isDefEq.respectTransparency false in
public theorem solution {R : Type u} [CommRing R] (n : ℕ)
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (hM : IsUnit M) :
    ProjSpace.linMap R n M hM ≫ ProjSpace.π R n = ProjSpace.π R n := by
  rw [ProjSpace.linMap_eq]
  refine (Proj.mapAffineOpenCover _ (ProjSpace.irrelevant_le_map_linSubst R n M hM)).openCover.hom_ext _ _ fun s => ?_
  simp only [Scheme.AffineOpenCover.openCover_X, Scheme.AffineOpenCover.openCover_f, Proj.mapAffineOpenCover_f]
  rw [Proj.awayι_comp_map_assoc (ProjSpace.linSubst R n M) (ProjSpace.irrelevant_le_map_linSubst R n M hM) s.1.2 _ s.2.2]
  unfold ProjSpace.π
  simp only [Proj.awayι_toSpecZero_assoc]
  simp only [← Spec.map_comp]
  congr 1
  ext r
  exact congrArg HomogeneousLocalization.val
    (congrArg (fun φ : R →+* _ => φ r) (K79Pi.awayMap_comp_fromZero_comp_grad0 n M (s := s.2.1)))
