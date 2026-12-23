/-
Ported from anthropics/fermats-last-theorem at commit 6e837e75, modified.
Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Theorems/Thm_AlgebraicGeometry_HilbertFunctor_exists_isClosedImmersion_locallyOfFinitePresentation_forall_factors_iff_forall_mem_of_isHomogeneous_of_le_of_fg.lean
Copyright 2026 Anthropic, PBC. Licensed under the Apache License, Version 2.0;
see HodgeLean/Ported/FLT/LICENSE and HodgeLean/Ported/FLT/NOTICE.
Modifications: converted to the Lean module system, module paths relocated under
HodgeLean.Ported.FLT, and adapted to Lean v4.36.0 / Mathlib v4.36.0.
-/

module

public import HodgeLean.Ported.FLT.Definitions.Def_JacJ1Iface
public import HodgeLean.Ported.NYLL.SchemeTheory.ProjectiveSpace.Basic
public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_HilbertFunctor
public import HodgeLean.Ported.FLT.P2M.Util
public import HodgeLean.Ported.FLT.P2M.Sol.S_AlgebraicGeometry_HilbertFunctor_exists_isClosedImmersion_locallyOfFinitePresentation_forall_factors_iff_forall_mem_of_isHomogeneous_of_le_of_fg

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 400000

@[expose] public section

open MvPolynomial CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.HilbertFunctor NeronModelInfra
attribute [local instance] MvPolynomial.gradedAlgebra

theorem AlgebraicGeometry.HilbertFunctor.exists_isClosedImmersion_locallyOfFinitePresentation_forall_factors_iff_forall_mem_of_isHomogeneous_of_le_of_fg
    (R : Type) [CommRing R] (n : ℕ) (h : ℕ → ℕ)
    (hbc : ∀ (A B : Type) [CommRing A] [CommRing B] (φ : A →+* B) (P : Point A n h),
        ∃ Q : Point B n h, Q.I = Ideal.map (MvPolynomial.map φ) P.I)
    (Hilb : Scheme.{0}) (πH : Hilb ⟶ Spec (CommRingCat.of R))
    (pt : ∀ (A : Type) [CommRing A] (ψ : R →+* A),
      Point A n h ≃ SchemeHomOver (Spec.map (CommRingCat.ofHom ψ)) πH)
    (hnat : ∀ (A B : Type) [CommRing A] [CommRing B] (ψ : R →+* A) (φ : A →+* B) (P : Point A n h) (Q : Point B n h),
        Q.I = Ideal.map (MvPolynomial.map φ) P.I →
        (pt B (φ.comp ψ) Q).1 = Spec.map (CommRingCat.ofHom φ) ≫ (pt A ψ P).1)
    (I₀ : Ideal (MvPolynomial (Fin (n + 1)) R)) (hI₀ : ∀ p ∈ I₀, ∀ d : ℕ, homogeneousComponent d p ∈ I₀)
    (hfg : I₀.FG) (m : ℕ) :
    ∃ (C : Scheme.{0}) (ι : C ⟶ Hilb), IsClosedImmersion ι ∧ LocallyOfFinitePresentation ι ∧
      ∀ (A : Type) [CommRing A] (ψ : R →+* A) (P : Point A n h),
        (∃ c : Spec (CommRingCat.of A) ⟶ C, c ≫ ι = (pt A ψ P).1) ↔
          ∀ (d : ℕ), m ≤ d → ∀ F : MvPolynomial (Fin (n + 1)) A,
            F ∈ Ideal.map (MvPolynomial.map ψ) I₀ → F.IsHomogeneous d → F ∈ P.I := by p2m_exact_reverting @_root_.P2MW.S_AlgebraicGeometry_HilbertFunctor_exists_isClosedImmersion_locallyOfFinitePresentation_forall_factors_iff_forall_mem_of_isHomogeneous_of_le_of_fg.solution
