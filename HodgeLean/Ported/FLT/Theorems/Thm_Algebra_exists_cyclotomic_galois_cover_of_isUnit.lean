/-
Ported from anthropics/fermats-last-theorem at commit 6e837e75, modified.
Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Theorems/Thm_Algebra_exists_cyclotomic_galois_cover_of_isUnit.lean
Copyright 2026 Anthropic, PBC. Licensed under the Apache License, Version 2.0;
see HodgeLean/Ported/FLT/LICENSE and HodgeLean/Ported/FLT/NOTICE.
Modifications: converted to the Lean module system, module paths relocated under
HodgeLean.Ported.FLT, and adapted to Lean v4.36.0 / Mathlib v4.36.0.
-/

module

public import Mathlib
public import HodgeLean.Ported.FLT.P2M.Util
public import HodgeLean.Ported.FLT.P2M.Sol.S_Algebra_exists_cyclotomic_galois_cover_of_isUnit

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 400000

@[expose] public section

open CategoryTheory AlgebraicGeometry
open scoped TensorProduct

theorem Algebra.exists_cyclotomic_galois_cover_of_isUnit
    (𝒪 : Type) [CommRing 𝒪] (m : ℕ) (hm : 0 < m) (hmu : IsUnit ((m : ℕ) : 𝒪)) :
    ∃ (𝒪' : Type) (_ : CommRing 𝒪') (_ : Algebra 𝒪 𝒪'),
      Module.Finite 𝒪 𝒪' ∧ Module.Free 𝒪 𝒪' ∧ Module.FaithfullyFlat 𝒪 𝒪' ∧
      (∃ ζ : 𝒪', ζ ^ m = 1 ∧ ∀ j : ℕ, 0 < j → j < m → IsUnit (1 - ζ ^ j)) ∧
      (∀ (S : Type) [CommRing S] [Algebra 𝒪 S], Module.FaithfullyFlat S (S ⊗[𝒪] 𝒪') ∧ Algebra.Etale S (S ⊗[𝒪] 𝒪')) ∧
      ∃ (G : Type) (_ : Group G) (_ : Finite G) (τ : G →* (𝒪' ≃ₐ[𝒪] 𝒪')),
        (Function.Bijective fun x : 𝒪' ⊗[𝒪] 𝒪' => fun σ : G =>
          Algebra.TensorProduct.lmul' (S := 𝒪') 𝒪
            (Algebra.TensorProduct.map (AlgHom.id 𝒪 𝒪') ((τ σ : 𝒪' ≃ₐ[𝒪] 𝒪') : 𝒪' →ₐ[𝒪] 𝒪') x)) ∧
        (∀ (S : Type) [CommRing S] (s₁ s₂ : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪')),
          s₁ ≫ Spec.map (CommRingCat.ofHom (algebraMap 𝒪 𝒪')) = s₂ ≫ Spec.map (CommRingCat.ofHom (algebraMap 𝒪 𝒪')) →
          ∃ (k : ℕ) (r : Fin k → S), Ideal.span (Set.range r) = ⊤ ∧ ∀ i : Fin k, ∃ σ : G,
            Spec.map (CommRingCat.ofHom (algebraMap S (Localization.Away (r i)))) ≫ s₂ =
              Spec.map (CommRingCat.ofHom (algebraMap S (Localization.Away (r i)))) ≫ s₁ ≫
                Spec.map (CommRingCat.ofHom ((τ σ : 𝒪' ≃ₐ[𝒪] 𝒪') : 𝒪' →+* 𝒪'))) := by p2m_exact_reverting @_root_.P2MW.S_Algebra_exists_cyclotomic_galois_cover_of_isUnit.solution
