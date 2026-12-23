/-
Ported from anthropics/fermats-last-theorem at commit 6e837e75, modified.
Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_AlgebraicGeometry_Polarisation_lift_one_comp_translate_comp_fst.lean
Copyright 2026 Anthropic, PBC. Licensed under the Apache License, Version 2.0;
see HodgeLean/Ported/FLT/LICENSE and HodgeLean/Ported/FLT/NOTICE.
Modifications: converted to the Lean module system, module paths relocated under
HodgeLean.Ported.FLT, and adapted to Lean v4.36.0 / Mathlib v4.36.0.
-/

module

public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_ThetaAdaptedFrame
public import HodgeLean.Ported.NYLL.SchemeTheory.ProjectiveSpace.Basic
public import HodgeLean.Ported.FLT.P2M.Util

set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 400000

namespace P2MW.S_AlgebraicGeometry_Polarisation_lift_one_comp_translate_comp_fst

set_option autoImplicit false

attribute [local instance] MvPolynomial.gradedAlgebra

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation
open scoped BigOperators TensorProduct

public theorem solution
    {S : Type} [CommRing S] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of S)) (L : RelativeGroupLaw S f)
    (x : SchemeHomOver (𝟙 (Spec (CommRingCat.of S))) f) :
    pullback.lift (L.one (𝟙 (Spec (CommRingCat.of S)))).1 (𝟙 (Spec (CommRingCat.of S))) (by rw [(L.one _).2, Category.comp_id]) ≫
        Polarisation.translate f L (𝟙 (Spec (CommRingCat.of S))) x ≫ pullback.fst f (𝟙 (Spec (CommRingCat.of S))) = x.1 := by
  have hψ : pullback.lift (L.one (𝟙 (Spec (CommRingCat.of S)))).1 (𝟙 (Spec (CommRingCat.of S))) (by rw [(L.one _).2, Category.comp_id]) ≫
      (pullback.snd f (𝟙 (Spec (CommRingCat.of S))) ≫ 𝟙 (Spec (CommRingCat.of S))) = 𝟙 (Spec (CommRingCat.of S)) := by
    rw [← Category.assoc, pullback.lift_snd, Category.id_comp]
  unfold Polarisation.translate
  rw [pullback.lift_fst]
  have key := congrArg Subtype.val (L.mul_natural _ _ _ hψ
    ⟨pullback.fst f (𝟙 (Spec (CommRingCat.of S))), pullback.condition⟩
    (GoodReductionJacobian.schemeHomOverComp (pullback.snd f (𝟙 (Spec (CommRingCat.of S)))) rfl x))
  rw [GoodReductionJacobian.schemeHomOverComp_coe] at key
  rw [key]
  have h1 : GoodReductionJacobian.schemeHomOverComp
      (pullback.lift (L.one (𝟙 (Spec (CommRingCat.of S)))).1 (𝟙 (Spec (CommRingCat.of S))) (by rw [(L.one _).2, Category.comp_id])) hψ
      ⟨pullback.fst f (𝟙 (Spec (CommRingCat.of S))), pullback.condition⟩ = L.one (𝟙 (Spec (CommRingCat.of S))) :=
    Subtype.ext (by rw [GoodReductionJacobian.schemeHomOverComp_coe, pullback.lift_fst])
  have h2 : GoodReductionJacobian.schemeHomOverComp
      (pullback.lift (L.one (𝟙 (Spec (CommRingCat.of S)))).1 (𝟙 (Spec (CommRingCat.of S))) (by rw [(L.one _).2, Category.comp_id])) hψ
      (GoodReductionJacobian.schemeHomOverComp (pullback.snd f (𝟙 (Spec (CommRingCat.of S)))) rfl x) = x :=
    Subtype.ext (by rw [GoodReductionJacobian.schemeHomOverComp_coe, GoodReductionJacobian.schemeHomOverComp_coe,
      ← Category.assoc, pullback.lift_snd, Category.id_comp])
  rw [h1, h2, L.one_mul]
