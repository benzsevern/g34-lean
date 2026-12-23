/-
Ported from anthropics/fermats-last-theorem at commit 6e837e75, modified.
Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Theorems/Thm_Algebra_TensorProduct_exists_fg_subalgebra_surjective_map_of_surjective_map.lean
Copyright 2026 Anthropic, PBC. Licensed under the Apache License, Version 2.0;
see HodgeLean/Ported/FLT/LICENSE and HodgeLean/Ported/FLT/NOTICE.
Modifications: converted to the Lean module system, module paths relocated under
HodgeLean.Ported.FLT, and adapted to Lean v4.36.0 / Mathlib v4.36.0.
-/

module

public import Mathlib
public import HodgeLean.Ported.FLT.P2M.Util
public import HodgeLean.Ported.FLT.P2M.Sol.S_Algebra_TensorProduct_exists_fg_subalgebra_surjective_map_of_surjective_map

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 400000

@[expose] public section

open TensorProduct

universe u

theorem Algebra.TensorProduct.exists_fg_subalgebra_surjective_map_of_surjective_map
    {R A D C : Type u} [CommRing R] [CommRing A] [CommRing D] [CommRing C] [Algebra R A] [Algebra R D] [Algebra R C]
    (φ : D →ₐ[R] C) (hφ : φ.toRingHom.FiniteType)
    (hA : Function.Surjective (Algebra.TensorProduct.map (AlgHom.id A A) φ)) (s : Finset A) :
    ∃ (T : Subalgebra R A), T.FG ∧ (↑s : Set A) ⊆ T ∧
      Function.Surjective (Algebra.TensorProduct.map (AlgHom.id ↥T ↥T) φ) := by p2m_exact_reverting @_root_.P2MW.S_Algebra_TensorProduct_exists_fg_subalgebra_surjective_map_of_surjective_map.solution
