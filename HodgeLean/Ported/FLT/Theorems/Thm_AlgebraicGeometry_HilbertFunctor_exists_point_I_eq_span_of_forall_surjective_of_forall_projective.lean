/-
Ported from anthropics/fermats-last-theorem at commit 6e837e75, modified.
Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Theorems/Thm_AlgebraicGeometry_HilbertFunctor_exists_point_I_eq_span_of_forall_surjective_of_forall_projective.lean
Copyright 2026 Anthropic, PBC. Licensed under the Apache License, Version 2.0;
see HodgeLean/Ported/FLT/LICENSE and HodgeLean/Ported/FLT/NOTICE.
Modifications: converted to the Lean module system, module paths relocated under
HodgeLean.Ported.FLT, and adapted to Lean v4.36.0 / Mathlib v4.36.0.
-/

module

public import Mathlib
public import HodgeLean.Ported.NYLL.SchemeTheory.ProjectiveSpace.Basic
public import HodgeLean.Ported.NYLL.SchemeTheory.ProjectiveSpace.Cover
public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_ProjTwistDatum
public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_HilbertFunctor
public import HodgeLean.Ported.FLT.P2M.Util
public import HodgeLean.Ported.FLT.P2M.Sol.S_AlgebraicGeometry_HilbertFunctor_exists_point_I_eq_span_of_forall_surjective_of_forall_projective

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 400000

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial TensorProduct AlgebraicGeometry.HilbertFunctor

attribute [local instance] MvPolynomial.gradedAlgebra

theorem AlgebraicGeometry.HilbertFunctor.exists_point_I_eq_span_of_forall_surjective_of_forall_projective
    (n m : ℕ) (A : Type u) [CommRing A] (h : ℕ → ℕ)
    (hlow : ∀ d : ℕ, d < m → h d = Nat.choose (n + d) n)
    (N : ℕ → Type u) [∀ d, AddCommGroup (N d)] [∀ d, Module A (N d)]
    (Θ : ∀ d : ℕ, ↥(MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A d) →ₗ[A] N d)
    (hfin : ∀ d : ℕ, m ≤ d → Module.Finite A (N d))
    (hproj : ∀ d : ℕ, m ≤ d → Module.Projective A (N d))
    (hrank : ∀ d : ℕ, m ≤ d → ∀ 𝔮 : PrimeSpectrum A, Module.rankAtStalk (N d) 𝔮 = h d)
    (hsurj : ∀ d : ℕ, m ≤ d → Function.Surjective (Θ d))
    (hmul : ∀ d : ℕ, m ≤ d → ∀ (F : MvPolynomial (Fin (n + 1)) A) (hF : F.IsHomogeneous d)
      (e : ℕ) (G : MvPolynomial (Fin (n + 1)) A) (hG : G.IsHomogeneous e),
      Θ d ⟨F, (MvPolynomial.mem_homogeneousSubmodule d F).mpr hF⟩ = 0 →
        Θ (e + d) ⟨G * F, (MvPolynomial.mem_homogeneousSubmodule (e + d) (G * F)).mpr (hG.mul hF)⟩ = 0) :
    ∃ p : Point A n h,
      p.I = Ideal.span {F : MvPolynomial (Fin (n + 1)) A | ∃ (d : ℕ) (hF : F.IsHomogeneous d), m ≤ d ∧
        Θ d ⟨F, (MvPolynomial.mem_homogeneousSubmodule d F).mpr hF⟩ = 0} := by p2m_exact_reverting @_root_.P2MW.S_AlgebraicGeometry_HilbertFunctor_exists_point_I_eq_span_of_forall_surjective_of_forall_projective.solution
