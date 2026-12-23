/-
Ported from anthropics/fermats-last-theorem at commit 6e837e75, modified.
Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Theorems/Thm_AlgebraicGeometry_ProjSpace_linMap_map_comp_map.lean
Copyright 2026 Anthropic, PBC. Licensed under the Apache License, Version 2.0;
see HodgeLean/Ported/FLT/LICENSE and HodgeLean/Ported/FLT/NOTICE.
Modifications: converted to the Lean module system, module paths relocated under
HodgeLean.Ported.FLT, and adapted to Lean v4.36.0 / Mathlib v4.36.0.
-/

module

public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_ProjSpaceLinMap
public import HodgeLean.Ported.FLT.P2M.Util
public import HodgeLean.Ported.FLT.P2M.Sol.S_AlgebraicGeometry_ProjSpace_linMap_map_comp_map

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 400000

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped BigOperators

attribute [local instance] MvPolynomial.gradedAlgebra

theorem AlgebraicGeometry.ProjSpace.linMap_map_comp_map {R A : Type u} [CommRing R] [CommRing A] [Algebra R A] (n : ℕ)
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (hM : IsUnit M) (hMA : IsUnit (M.map (algebraMap R A))) :
    ProjSpace.linMap A n (M.map (algebraMap R A)) hMA ≫ ProjSpace.map R A n =
      ProjSpace.map R A n ≫ ProjSpace.linMap R n M hM := by p2m_exact_reverting @_root_.P2MW.S_AlgebraicGeometry_ProjSpace_linMap_map_comp_map.solution
