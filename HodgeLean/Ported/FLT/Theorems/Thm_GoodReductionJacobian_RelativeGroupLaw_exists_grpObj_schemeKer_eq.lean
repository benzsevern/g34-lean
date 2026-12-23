/-
Ported from anthropics/fermats-last-theorem at commit 6e837e75, modified.
Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Theorems/Thm_GoodReductionJacobian_RelativeGroupLaw_exists_grpObj_schemeKer_eq.lean
Copyright 2026 Anthropic, PBC. Licensed under the Apache License, Version 2.0;
see HodgeLean/Ported/FLT/LICENSE and HodgeLean/Ported/FLT/NOTICE.
Modifications: converted to the Lean module system, module paths relocated under
HodgeLean.Ported.FLT, and adapted to Lean v4.36.0 / Mathlib v4.36.0.
-/

module

public import Mathlib
public import HodgeLean.Ported.FLT.Definitions.Def_GoodReductionJacobian_RelativeGroupLawKernel
public import HodgeLean.Ported.FLT.P2M.Util
public import HodgeLean.Ported.FLT.P2M.Sol.S_GoodReductionJacobian_RelativeGroupLaw_exists_grpObj_schemeKer_eq

set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 400000

@[expose] public section

attribute [-simp] GoodReductionJacobian.relativeGroupLawOfGrpObj_inv GoodReductionJacobian.relativeGroupLawOfGrpObj_mul GoodReductionJacobian.overHomEquivSchemeHomOver_apply_coe GoodReductionJacobian.relativeGroupLawOfGrpObj_one GoodReductionJacobian.overHomEquivSchemeHomOver_symm_apply_left

open CategoryTheory AlgebraicGeometry CategoryTheory.CartesianMonoidalCategory NeronModelInfra
  GoodReductionJacobian
open scoped CategoryTheory.MonObj

universe u
set_option maxHeartbeats 400000 in

theorem GoodReductionJacobian.RelativeGroupLaw.exists_grpObj_schemeKer_eq
    {R : Type u} [CommRing R] {J : Scheme.{u}} {f : J ⟶ Spec (CommRingCat.of R)}
    (L : RelativeGroupLaw R f)
    (hcomm : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (x y : SchemeHomOver t f),
      L.mul t x y = L.mul t y x)
    (n : ℕ) :
    ∃ (_ : GrpObj (Over.mk (L.schemeKerStr n))) (_ : IsCommMonObj (Over.mk (L.schemeKerStr n))),
      ∃ pts : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)),
          (Over.mk t ⟶ Over.mk (L.schemeKerStr n)) ≃ L.torsionSubset t n,
        (∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))
            (a b : Over.mk t ⟶ Over.mk (L.schemeKerStr n)),
          (↑(pts t (a * b)) : SchemeHomOver t f) =
            L.mul t (↑(pts t a)) (↑(pts t b))) ∧
        (∀ {T T' : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))
            (t' : T' ⟶ Spec (CommRingCat.of R)) (ψ : T' ⟶ T) (hψ : ψ ≫ t = t')
            (a : Over.mk t ⟶ Over.mk (L.schemeKerStr n)),
          (↑(pts t' (Over.homMk (U := Over.mk t') (V := Over.mk t) ψ hψ ≫ a)) : SchemeHomOver t' f) =
            schemeHomOverComp ψ hψ (↑(pts t a))) := by p2m_exact_reverting @_root_.P2MW.S_GoodReductionJacobian_RelativeGroupLaw_exists_grpObj_schemeKer_eq.solution
