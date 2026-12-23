/-
Ported from anthropics/fermats-last-theorem at commit 6e837e75, modified.
Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_Module_exists_away_forall_nonempty_basis_tensorProduct_of_projective_of_finite.lean
Copyright 2026 Anthropic, PBC. Licensed under the Apache License, Version 2.0;
see HodgeLean/Ported/FLT/LICENSE and HodgeLean/Ported/FLT/NOTICE.
Modifications: converted to the Lean module system, module paths relocated under
HodgeLean.Ported.FLT, and adapted to Lean v4.36.0 / Mathlib v4.36.0.
-/

module

public import Mathlib
public import HodgeLean.Ported.FLT.P2M.Util

set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 400000

namespace P2MW.S_Module_exists_away_forall_nonempty_basis_tensorProduct_of_projective_of_finite

set_option autoImplicit false

universe u

open scoped TensorProduct

public theorem solution
    {S : Type u} [CommRing S] (P : Type u) [AddCommGroup P] [Module S P] [Module.Finite S P] [Module.Projective S P]
    (p : PrimeSpectrum S) :
    ∃ r : S, r ∉ p.asIdeal ∧
      ∀ (S' : Type u) [CommRing S'] [Algebra S S'] [IsLocalization.Away r S'],
        ∃ m : ℕ, Nonempty (Module.Basis (Fin m) S' (S' ⊗[S] P)) := by
  classical
  have hfp : Module.FinitePresentation S P := Module.finitePresentation_of_projective S P
  have hfin : Module.Finite (Localization.AtPrime p.asIdeal) (LocalizedModule p.asIdeal.primeCompl P) :=
    Module.Finite.of_isLocalizedModule p.asIdeal.primeCompl
      (LocalizedModule.mkLinearMap p.asIdeal.primeCompl P)
  have hfree : Module.Free (Localization.AtPrime p.asIdeal) (LocalizedModule p.asIdeal.primeCompl P) :=
    Module.free_of_flat_of_isLocalRing
  obtain ⟨r, hr, hfree', -⟩ := Module.FinitePresentation.exists_free_localizedModule_powers
    p.asIdeal.primeCompl (LocalizedModule.mkLinearMap p.asIdeal.primeCompl P)
    (Localization.AtPrime p.asIdeal)
  refine ⟨r, hr, fun S' _ _ _ => ?_⟩
  let A := Localization (Submonoid.powers r)
  haveI : Module.Free A (A ⊗[S] P) :=
    Module.Free.of_equiv (IsLocalizedModule.isBaseChange (Submonoid.powers r) A
      (LocalizedModule.mkLinearMap (Submonoid.powers r) P)).equiv.symm
  let e : A ≃ₐ[S] S' := Localization.algEquiv (Submonoid.powers r) S'
  letI : Algebra A S' := (e : A →+* S').toAlgebra
  haveI : IsScalarTower S A S' :=
    IsScalarTower.of_algebraMap_eq fun s => (e.commutes s).symm
  haveI : Module.Free S' (S' ⊗[A] (A ⊗[S] P)) := inferInstance
  haveI : Module.Free S' (S' ⊗[S] P) :=
    Module.Free.of_equiv (TensorProduct.AlgebraTensorModule.cancelBaseChange S A S' S' P)
  rcases subsingleton_or_nontrivial S' with h | h
  · haveI : Subsingleton (S' ⊗[S] P) := Module.subsingleton S' _
    exact ⟨0, ⟨Module.Basis.empty _⟩⟩
  · exact ⟨_, ⟨Module.finBasis S' (S' ⊗[S] P)⟩⟩
