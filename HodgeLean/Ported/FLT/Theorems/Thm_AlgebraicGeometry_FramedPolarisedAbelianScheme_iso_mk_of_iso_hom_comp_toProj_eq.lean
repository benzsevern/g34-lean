/-
Ported from anthropics/fermats-last-theorem at commit 6e837e75, modified.
Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Theorems/Thm_AlgebraicGeometry_FramedPolarisedAbelianScheme_iso_mk_of_iso_hom_comp_toProj_eq.lean
Copyright 2026 Anthropic, PBC. Licensed under the Apache License, Version 2.0;
see HodgeLean/Ported/FLT/LICENSE and HodgeLean/Ported/FLT/NOTICE.
Modifications: converted to the Lean module system, module paths relocated under
HodgeLean.Ported.FLT, and adapted to Lean v4.36.0 / Mathlib v4.36.0.
-/

module

public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_FramedPolarisedAbelianScheme
public import HodgeLean.Ported.NYLL.SchemeTheory.ProjectiveSpace.Basic
public import HodgeLean.Ported.FLT.P2M.Util
public import HodgeLean.Ported.FLT.P2M.Sol.S_AlgebraicGeometry_FramedPolarisedAbelianScheme_iso_mk_of_iso_hom_comp_toProj_eq

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 400000

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

attribute [local instance] MvPolynomial.gradedAlgebra

theorem AlgebraicGeometry.FramedPolarisedAbelianScheme.iso_mk_of_iso_hom_comp_toProj_eq
    {g N n : ℕ} {S : Type} [CommRing S] (u : PolarisedAbelianScheme g (N + 1) n S)
    (X' : FramedPolarisedAbelianScheme g N n S)
    (e : u.A ≅ X'.A) (he : e.hom ≫ X'.f = u.f)
    (hmul : ∀ {T : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of S)) (x y : SchemeHomOver t u.f),
      (u.L.mul t x y).1 ≫ e.hom =
        (X'.L.mul t ⟨x.1 ≫ e.hom, by rw [Category.assoc, he]; exact x.2⟩
          ⟨y.1 ≫ e.hom, by rw [Category.assoc, he]; exact y.2⟩).1)
    (hP : ∀ i, (u.P i).1 ≫ e.hom = (X'.P i).1)
    (ψ : (Scheme.Modules.pullback e.hom).obj X'.pol ≅ u.pol)
    (P : Scheme.Modules.ProjPresentation u.pol u.f N) (h₁ : IsClosedImmersion P.toProj)
    (h₂ : Scheme.Modules.IsSectionBasis u.f u.pol P.σ) (hto : P.toProj = e.hom ≫ X'.frame.toProj) :
    FramedPolarisedAbelianScheme.Iso (⟨u, P, h₁, h₂⟩ : FramedPolarisedAbelianScheme g N n S) X' := by p2m_exact_reverting @_root_.P2MW.S_AlgebraicGeometry_FramedPolarisedAbelianScheme_iso_mk_of_iso_hom_comp_toProj_eq.solution
