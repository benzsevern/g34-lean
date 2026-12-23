/-
Ported from anthropics/fermats-last-theorem at commit 6e837e75, modified.
Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_AlgebraicGeometry_HilbertFunctor_exists_ideal_forall_projective_piece_succ_iff.lean
Copyright 2026 Anthropic, PBC. Licensed under the Apache License, Version 2.0;
see HodgeLean/Ported/FLT/LICENSE and HodgeLean/Ported/FLT/NOTICE.
Modifications: converted to the Lean module system, module paths relocated under
HodgeLean.Ported.FLT, and adapted to Lean v4.36.0 / Mathlib v4.36.0.
-/

module

public import Mathlib
public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_HilbertFunctor
public import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_HilbertFunctor_exists_linearEquiv_baseChange_piece_map
public import HodgeLean.Ported.FLT.Theorems.Thm_Module_exists_ideal_forall_projective_and_rankAtStalk_eq_iff
public import HodgeLean.Ported.FLT.P2M.Util

set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 400000

namespace P2MW.S_AlgebraicGeometry_HilbertFunctor_exists_ideal_forall_projective_piece_succ_iff

set_option autoImplicit false

open MvPolynomial AlgebraicGeometry.HilbertFunctor
open scoped TensorProduct

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HilbClosedH2b

variable {n : ℕ}

theorem finite_homogeneousSubmodule (R : Type) [CommRing R] (d : ℕ) :
    Module.Finite R ↥(homogeneousSubmodule (Fin (n + 1)) R d) := by
  rw [MvPolynomial.homogeneousSubmodule_eq_finsupp_supported]
  haveI : Finite {x : Fin (n + 1) →₀ ℕ | x.degree = d} :=
    ((Finsupp.finite_of_degree_le d).subset (t := {x | x.degree = d}) fun x (hx : x.degree = d) => le_of_eq hx).to_subtype
  exact Module.Finite.of_basis (MvPolynomial.basisRestrictSupport R {x : Fin (n + 1) →₀ ℕ | x.degree = d})

theorem finite_piece (R : Type) [CommRing R] (J : Ideal (MvPolynomial (Fin (n + 1)) R)) (d : ℕ) :
    Module.Finite R (piece J d) := by
  haveI := finite_homogeneousSubmodule (n := n) R d
  exact Module.Finite.quotient R _

theorem span_homogeneous (A : Type) [CommRing A] (s : Set (MvPolynomial (Fin (n + 1)) A)) (m : ℕ)
    (hs : ∀ p ∈ s, p.IsHomogeneous m) :
    ∀ p ∈ Ideal.span s, ∀ d : ℕ, homogeneousComponent d p ∈ Ideal.span s := by
  intro p hp d
  have H := Ideal.homogeneous_span (homogeneousSubmodule (Fin (n + 1)) A) s (fun x hx => ⟨m, hs x hx⟩)
  have := H d hp
  rwa [show (DirectSum.decompose (homogeneousSubmodule (Fin (n + 1)) A) p d : MvPolynomial (Fin (n + 1)) A) =
      homogeneousComponent d p from MvPolynomial.decomposition.decompose'_apply p d] at this

end HilbClosedH2b

open HilbClosedH2b in
public theorem solution
    (n m q r : ℕ)
    (hmax : ∀ (K : Type) [Field K] (J : Ideal (MvPolynomial (Fin (n + 1)) K)),
      (∃ s : Set (MvPolynomial (Fin (n + 1)) K), (∀ p ∈ s, p.IsHomogeneous m) ∧ J = Ideal.span s) →
      Module.finrank K (piece J m) = q → Module.finrank K (piece J (m + 1)) ≤ r)
    (A : Type) [CommRing A] (I : Ideal (MvPolynomial (Fin (n + 1)) A))
    (hI : ∃ s : Set (MvPolynomial (Fin (n + 1)) A), (∀ p ∈ s, p.IsHomogeneous m) ∧ I = Ideal.span s)
    (hproj : Module.Projective A (piece I m))
    (hrank : ∀ p : PrimeSpectrum A, Module.rankAtStalk (piece I m) p = q) :
    ∃ 𝔞 : Ideal A, ∀ (B : Type) [CommRing B] [Algebra A B],
      (Module.Projective B (piece (I.map (MvPolynomial.map (algebraMap A B))) (m + 1)) ∧
        ∀ 𝔮 : PrimeSpectrum B,
          Module.rankAtStalk (piece (I.map (MvPolynomial.map (algebraMap A B))) (m + 1)) 𝔮 = r) ↔
      ∀ a ∈ 𝔞, algebraMap A B a = 0 := by
  obtain ⟨s, hs, rfl⟩ := hI
  have hIhom := span_homogeneous A s m hs
  haveI : Module.Finite A (piece (Ideal.span s) m) := finite_piece A _ m
  haveI : Module.Finite A (piece (Ideal.span s) (m + 1)) := finite_piece A _ (m + 1)
  haveI := hproj

  have hfib : ∀ 𝔭 : PrimeSpectrum A,
      Module.finrank 𝔭.asIdeal.ResidueField (𝔭.asIdeal.ResidueField ⊗[A] piece (Ideal.span s) (m + 1)) ≤ r := by
    intro 𝔭
    obtain ⟨-, hpiece⟩ := AlgebraicGeometry.HilbertFunctor.exists_linearEquiv_baseChange_piece_map
      n A 𝔭.asIdeal.ResidueField (Ideal.span s) hIhom
    obtain ⟨e₁, -⟩ := hpiece (m + 1)
    obtain ⟨e₀, -⟩ := hpiece m
    rw [e₁.finrank_eq]
    refine hmax 𝔭.asIdeal.ResidueField _ ⟨MvPolynomial.map (algebraMap A 𝔭.asIdeal.ResidueField) '' s, ?_,
      Ideal.map_span _ _⟩ ?_
    · rintro _ ⟨p, hp, rfl⟩
      exact (hs p hp).map _
    · rw [← e₀.finrank_eq, ← hrank 𝔭, Module.rankAtStalk_eq]
  obtain ⟨𝔞, h𝔞⟩ :=
    Module.exists_ideal_forall_projective_and_rankAtStalk_eq_iff A (piece (Ideal.span s) (m + 1)) r hfib
  refine ⟨𝔞, fun B _ _ => ?_⟩
  obtain ⟨-, hpieceB⟩ :=
    AlgebraicGeometry.HilbertFunctor.exists_linearEquiv_baseChange_piece_map n A B (Ideal.span s) hIhom
  obtain ⟨eB, -⟩ := hpieceB (m + 1)
  rw [← h𝔞 B]
  have hrk := Module.rankAtStalk_eq_of_equiv eB
  constructor
  · rintro ⟨hP, hR⟩
    haveI := hP
    exact ⟨Module.Projective.of_equiv eB.symm, fun 𝔮 => by rw [congrFun hrk 𝔮, hR 𝔮]⟩
  · rintro ⟨hP, hR⟩
    haveI := hP
    exact ⟨Module.Projective.of_equiv eB, fun 𝔮 => by rw [← congrFun hrk 𝔮, hR 𝔮]⟩
