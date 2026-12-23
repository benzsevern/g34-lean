/-
Ported from anthropics/fermats-last-theorem at commit 6e837e75, modified.
Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Theorems/Thm_GoodReductionJacobian_RelativeGroupLaw_smooth_irreducibleSpace_geometricFibre_iff_of_isPullback.lean
Copyright 2026 Anthropic, PBC. Licensed under the Apache License, Version 2.0;
see HodgeLean/Ported/FLT/LICENSE and HodgeLean/Ported/FLT/NOTICE.
Modifications: converted to the Lean module system, module paths relocated under
HodgeLean.Ported.FLT, and adapted to Lean v4.36.0 / Mathlib v4.36.0.
-/

module

public import Mathlib
public import HodgeLean.Ported.FLT.Definitions.Def_JacJ1Iface
public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_RelativeGroupLaw
public import HodgeLean.Ported.NYLL.SchemeTheory.ProjectiveSpace.Basic
public import HodgeLean.Ported.FLT.P2M.Util
public import HodgeLean.Ported.FLT.P2M.Sol.S_GoodReductionJacobian_RelativeGroupLaw_smooth_irreducibleSpace_geometricFibre_iff_of_isPullback

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 400000

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
attribute [local instance] MvPolynomial.gradedAlgebra

theorem GoodReductionJacobian.RelativeGroupLaw.smooth_irreducibleSpace_geometricFibre_iff_of_isPullback
    {R R' : Type} [CommRing R] [CommRing R'] (ψ : R →+* R')
    {Z Z' : Scheme.{0}} (f : Z ⟶ Spec (CommRingCat.of R)) (f' : Z' ⟶ Spec (CommRingCat.of R'))
    (gZ : Z' ⟶ Z) (hpb : IsPullback gZ f' f (Spec.map (CommRingCat.ofHom ψ)))
    (g : ℕ) (k : Type) [CommRing k] (x' : R' →+* k) :
    (Smooth (pullback.snd f' (Spec.map (CommRingCat.ofHom x'))) ∧
        IrreducibleSpace ↥(pullback f' (Spec.map (CommRingCat.ofHom x'))) ∧
        topologicalKrullDim ↥(pullback f' (Spec.map (CommRingCat.ofHom x'))) = g ∧
        Nonempty (RelativeGroupLaw k (pullback.snd f' (Spec.map (CommRingCat.ofHom x'))))) ↔
    (Smooth (pullback.snd f (Spec.map (CommRingCat.ofHom (x'.comp ψ)))) ∧
        IrreducibleSpace ↥(pullback f (Spec.map (CommRingCat.ofHom (x'.comp ψ)))) ∧
        topologicalKrullDim ↥(pullback f (Spec.map (CommRingCat.ofHom (x'.comp ψ)))) = g ∧
        Nonempty (RelativeGroupLaw k (pullback.snd f (Spec.map (CommRingCat.ofHom (x'.comp ψ)))))) := by p2m_exact_reverting @_root_.P2MW.S_GoodReductionJacobian_RelativeGroupLaw_smooth_irreducibleSpace_geometricFibre_iff_of_isPullback.solution
