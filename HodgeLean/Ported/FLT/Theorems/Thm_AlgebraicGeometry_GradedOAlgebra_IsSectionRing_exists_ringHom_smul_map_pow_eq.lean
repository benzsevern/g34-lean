/-
Ported from anthropics/fermats-last-theorem at commit 6e837e75, modified.
Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Theorems/Thm_AlgebraicGeometry_GradedOAlgebra_IsSectionRing_exists_ringHom_smul_map_pow_eq.lean
Copyright 2026 Anthropic, PBC. Licensed under the Apache License, Version 2.0;
see HodgeLean/Ported/FLT/LICENSE and HodgeLean/Ported/FLT/NOTICE.
Modifications: converted to the Lean module system, module paths relocated under
HodgeLean.Ported.FLT, and adapted to Lean v4.36.0 / Mathlib v4.36.0.
-/

module

public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_GradedOAlgebraToProj
public import HodgeLean.Ported.NYLL.SchemeTheory.Modules.ProjectivePresentation.ProjectivePresentation
public import Mathlib
public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_RelativePicardFunctor
public import HodgeLean.Ported.FLT.P2M.Util
public import HodgeLean.Ported.FLT.P2M.Sol.S_AlgebraicGeometry_GradedOAlgebra_IsSectionRing_exists_ringHom_smul_map_pow_eq

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 400000

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules HomogeneousLocalization

theorem AlgebraicGeometry.GradedOAlgebra.IsSectionRing.exists_ringHom_smul_map_pow_eq
    {S : Type u} [CommRing S] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of S)) (L : X.Modules)
    (R : Type u) [CommRing R] [Algebra S R] (𝓡 : ℕ → Submodule S R) [GradedAlgebra 𝓡]
    (ι : ∀ n : ℕ, 𝓡 n → Γ(L.tensorPow n, ⊤)) (hR : AlgebraicGeometry.GradedOAlgebra.IsSectionRing f L R 𝓡 ι)
    (τ : 𝓡 1) (V : X.Opens) (hτ : AlgebraicGeometry.Scheme.Modules.IsFrameOn (ι 1 τ) V) :
    ∃ φ : R →+* Γ(X, V),
      (∀ a : S, φ (algebraMap S R a) =
        X.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op (AlgebraicGeometry.GradedOAlgebra.baseScalar f a)) ∧
      (∀ m : ℕ, AlgebraicGeometry.Scheme.Modules.IsFrameOn
        (ι (m • 1) ⟨(τ : R) ^ m, SetLike.pow_mem_graded m τ.2⟩) V) ∧
      (∀ (m : ℕ) (s : 𝓡 (m • 1)),
        φ (s : R) • (L.tensorPow (m • 1)).presheaf.map (homOfLE (le_top : V ≤ ⊤)).op
            (ι (m • 1) ⟨(τ : R) ^ m, SetLike.pow_mem_graded m τ.2⟩) =
          (L.tensorPow (m • 1)).presheaf.map (homOfLE (le_top : V ≤ ⊤)).op (ι (m • 1) s)) := by p2m_exact_reverting @_root_.P2MW.S_AlgebraicGeometry_GradedOAlgebra_IsSectionRing_exists_ringHom_smul_map_pow_eq.solution
