/-
Ported from anthropics/fermats-last-theorem at commit 6e837e75, modified.
Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_AlgebraicGeometry_HilbertFunctor_exists_scheme_represents_and_isClosedImmersion_toProjSpace_hilbertFunctionOf.lean
Copyright 2026 Anthropic, PBC. Licensed under the Apache License, Version 2.0;
see HodgeLean/Ported/FLT/LICENSE and HodgeLean/Ported/FLT/NOTICE.
Modifications: converted to the Lean module system, module paths relocated under
HodgeLean.Ported.FLT, and adapted to Lean v4.36.0 / Mathlib v4.36.0.
-/

module

public import Mathlib
public import HodgeLean.Ported.NYLL.SchemeTheory.ProjectiveSpace.Basic
public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_HilbertFunctor
public import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_HilbertFunctor_exists_scheme_represents_and_isClosedImmersion_toProjSpace_of_maximal_growth
public import HodgeLean.Ported.FLT.Theorems.Thm_MvPolynomial_exists_forall_finrank_piece_succ_le_eval_and_exists_eq_eval
public import HodgeLean.Ported.FLT.P2M.Util

set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 400000

namespace P2MW.S_AlgebraicGeometry_HilbertFunctor_exists_scheme_represents_and_isClosedImmersion_toProjSpace_hilbertFunctionOf
attribute [-simp] CategoryTheory.Functor.OverTotal.ofFibre_fst CategoryTheory.Functor.overTotal_map_fst

set_option autoImplicit false

open MvPolynomial CategoryTheory AlgebraicGeometry AlgebraicGeometry.HilbertFunctor
open scoped TensorProduct

attribute [local instance] MvPolynomial.gradedAlgebra

public theorem solution
    (n : ℕ) (P : Polynomial ℚ)
    (hP : ∃ (K : Type) (_ : Field K) (I : Ideal (MvPolynomial (Fin (n + 1)) K)),
      (∀ p ∈ I, ∀ d : ℕ, homogeneousComponent d p ∈ I) ∧
      ∃ d₁ : ℕ, ∀ d : ℕ, d₁ ≤ d → (Module.finrank K (piece I d) : ℚ) = P.eval (d : ℚ)) :
    ∃ D₀ : ℕ, ∀ m : ℕ, D₀ ≤ m →
      (∀ (A B : Type) [CommRing A] [CommRing B] (φ : A →+* B)
          (x : Point A n (hilbertFunctionOf n P m)),
          ∃ y : Point B n (hilbertFunctionOf n P m), y.I = Ideal.map (MvPolynomial.map φ) x.I) ∧
      ∃ (Hilb : Scheme.{0})
        (pt : ∀ (A : Type) [CommRing A],
          Point A n (hilbertFunctionOf n P m) ≃ (Spec (CommRingCat.of A) ⟶ Hilb)),
        (∀ (A B : Type) [CommRing A] [CommRing B] (φ : A →+* B)
            (x : Point A n (hilbertFunctionOf n P m)) (y : Point B n (hilbertFunctionOf n P m)),
            y.I = Ideal.map (MvPolynomial.map φ) x.I →
            pt B y = Spec.map (CommRingCat.ofHom φ) ≫ pt A x) ∧
        ∃ (N : ℕ) (ι : Hilb ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℤ)),
          IsClosedImmersion ι := by
  obtain ⟨D₀, hD⟩ := MvPolynomial.exists_forall_finrank_piece_succ_le_eval_and_exists_eq_eval n P hP
  refine ⟨D₀, fun m hm => ?_⟩

  have hlow : ∀ d, d < m → hilbertFunctionOf n P m d = Nat.choose (n + d) n := by
    intro d hd
    simp [hilbertFunctionOf, hd]
  have hcast : ∀ e, m ≤ e → (hilbertFunctionOf n P m e : ℚ) = P.eval (e : ℚ) := by
    intro e he
    obtain ⟨K, _, J, -, hJe, -⟩ := (hD e (le_trans hm he)).2
    have hnot : ¬ e < m := not_lt.mpr he
    simp only [hilbertFunctionOf, hnot, if_false]
    rw [← hJe, Int.floor_natCast, Int.toNat_natCast]
  have hcast' : ∀ e, m ≤ e → (hilbertFunctionOf n P m (e + 1) : ℚ) = P.eval ((e : ℚ) + 1) := by
    intro e he
    have := hcast (e + 1) (by omega)
    simpa [Nat.cast_succ] using this
  have h₂ : ∀ e, m ≤ e → ∀ (K : Type) [Field K] (J : Ideal (MvPolynomial (Fin (n + 1)) K)),
      (∃ s : Set (MvPolynomial (Fin (n + 1)) K), (∀ p ∈ s, p.IsHomogeneous e) ∧ J = Ideal.span s) →
      Module.finrank K (piece J e) = hilbertFunctionOf n P m e →
      Module.finrank K (piece J (e + 1)) ≤ hilbertFunctionOf n P m (e + 1) := by
    intro e he K _ J hs hJe
    have h1 := (hD e (le_trans hm he)).1 K J hs (by rw [hJe, hcast e he])
    rw [← hcast' e he] at h1
    exact_mod_cast h1
  have h₃ : ∀ e, m ≤ e → ∃ (K : Type) (_ : Field K) (J : Ideal (MvPolynomial (Fin (n + 1)) K)),
      (∃ s : Set (MvPolynomial (Fin (n + 1)) K), (∀ p ∈ s, p.IsHomogeneous e) ∧ J = Ideal.span s) ∧
      Module.finrank K (piece J e) = hilbertFunctionOf n P m e ∧
      Module.finrank K (piece J (e + 1)) = hilbertFunctionOf n P m (e + 1) := by
    intro e he
    obtain ⟨K, inst, J, hs, hJe, hJe1⟩ := (hD e (le_trans hm he)).2
    refine ⟨K, inst, J, hs, ?_, ?_⟩
    · have : (Module.finrank K (piece J e) : ℚ) = hilbertFunctionOf n P m e := by rw [hJe, hcast e he]
      exact_mod_cast this
    · have : (Module.finrank K (piece J (e + 1)) : ℚ) = hilbertFunctionOf n P m (e + 1) := by
        rw [hJe1, hcast' e he]
      exact_mod_cast this
  exact AlgebraicGeometry.HilbertFunctor.exists_scheme_represents_and_isClosedImmersion_toProjSpace_of_maximal_growth
    n m (hilbertFunctionOf n P m) hlow h₂ h₃
