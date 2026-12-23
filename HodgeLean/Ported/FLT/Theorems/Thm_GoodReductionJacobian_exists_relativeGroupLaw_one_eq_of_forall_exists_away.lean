/-
Ported from anthropics/fermats-last-theorem at commit 6e837e75, modified.
Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Theorems/Thm_GoodReductionJacobian_exists_relativeGroupLaw_one_eq_of_forall_exists_away.lean
Copyright 2026 Anthropic, PBC. Licensed under the Apache License, Version 2.0;
see HodgeLean/Ported/FLT/LICENSE and HodgeLean/Ported/FLT/NOTICE.
Modifications: converted to the Lean module system, module paths relocated under
HodgeLean.Ported.FLT, and adapted to Lean v4.36.0 / Mathlib v4.36.0.
-/

module

public import Mathlib
public import HodgeLean.Ported.FLT.Definitions.Def_JacJ1Iface
public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_NeronModelEndomorphismExtension
public import HodgeLean.Ported.NYLL.SchemeTheory.ProjectiveSpace.Basic
public import HodgeLean.Ported.FLT.P2M.Util
public import HodgeLean.Ported.FLT.P2M.Sol.S_GoodReductionJacobian_exists_relativeGroupLaw_one_eq_of_forall_exists_away

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 400000

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GoodReductionJacobian NeronModelInfra

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

theorem GoodReductionJacobian.exists_relativeGroupLaw_one_eq_of_forall_exists_away
    {R : Type u} [CommRing R] {A : Scheme.{u}} (f : A ⟶ Spec (CommRingCat.of R))
    (e : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) f)
    (hloc : ∀ s : Spec (CommRingCat.of R), ∃ (r : R), r ∉ s.asIdeal ∧
      ∃ L : RelativeGroupLaw (Localization.Away r)
        (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away r))))),
        (L.one (𝟙 _)).1 = pullback.lift (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away r))) ≫ e.1) (𝟙 _)
          (by rw [Category.assoc, e.2, Category.comp_id, Category.id_comp]))
    (huniq : ∀ (r : R) (L L' : RelativeGroupLaw (Localization.Away r)
        (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away r)))))),
        L.one (𝟙 _) = L'.one (𝟙 _) → L = L') :
    ∃ L : RelativeGroupLaw R f, L.one (𝟙 _) = e := by p2m_exact_reverting @_root_.P2MW.S_GoodReductionJacobian_exists_relativeGroupLaw_one_eq_of_forall_exists_away.solution
