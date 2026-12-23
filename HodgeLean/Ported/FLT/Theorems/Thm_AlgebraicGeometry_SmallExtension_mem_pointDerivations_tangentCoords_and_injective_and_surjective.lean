/-
Ported from anthropics/fermats-last-theorem at commit 6e837e75, modified.
Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Theorems/Thm_AlgebraicGeometry_SmallExtension_mem_pointDerivations_tangentCoords_and_injective_and_surjective.lean
Copyright 2026 Anthropic, PBC. Licensed under the Apache License, Version 2.0;
see HodgeLean/Ported/FLT/LICENSE and HodgeLean/Ported/FLT/NOTICE.
Modifications: converted to the Lean module system, module paths relocated under
HodgeLean.Ported.FLT, and adapted to Lean v4.36.0 / Mathlib v4.36.0.
-/

module

public import Mathlib
public import HodgeLean.Ported.NYLL.SchemeTheory.Cohomology.Cech.TwoAffineOpenCover
public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_SquareZeroDeformation
public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_SquareZeroRelTangent
public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_SmallExtensionPairTangent
public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_TangentCoordsOfPair
public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_SmallExtensionTangentCoords
public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_TangentCoordsOfPairAt
public import HodgeLean.Ported.FLT.Definitions.Def_Algebra_PointDerivations
public import HodgeLean.Ported.FLT.P2M.Util
public import HodgeLean.Ported.FLT.P2M.Sol.S_AlgebraicGeometry_SmallExtension_mem_pointDerivations_tangentCoords_and_injective_and_surjective

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 400000

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct IsLocalRing AlgebraicGeometry.SmallExtension
  Scheme.TwoAffineOpenCover

universe u
theorem AlgebraicGeometry.SmallExtension.mem_pointDerivations_tangentCoords_and_injective_and_surjective
    {T' : Type u} [CommRing T'] [IsLocalRing T']
    (V : Type u) [AddCommGroup V] [Module (ResidueField T') V] [Module (ResidueField T')ᵐᵒᵖ V]
    [IsCentralScalar (ResidueField T') V] [Module.Finite (ResidueField T') V]
    [Module T' V] [IsScalarTower T' (ResidueField T') V]
    (C : Type u) [CommRing C] [Algebra T' C]
    {Ak : Scheme.{u}} (xk : Ak ⟶ Spec (CommRingCat.of (ResidueField T')))
    (pt : Spec (CommRingCat.of (ResidueField T')) ⟶ Ak) (hpt : pt ≫ xk = 𝟙 _)
    (Ue : Ak.Opens) (hUe : IsAffineOpen Ue)
    (e₁ : Spec (CommRingCat.of (ResidueField T')) ⟶ (Ue : Scheme.{u})) (he₁ : e₁ ≫ Ue.ι = pt) :
    letI := algebraOfHom xk Ue
    (∀ w₁ : Spec (CommRingCat.of (thickening T' V C)) ⟶ (Ue : Scheme.{u}),
        (w₁ ≫ Ue.ι) ≫ xk = RelTangentPoints.base V (thickeningSnd T' V C) →
        SquareZero.zeroSection V (reductionBase T' C) (thickeningFst T' V C) (thickeningSnd T' V C) (thickening_isPullback V C)
            ≫ w₁ ≫ Ue.ι = reductionBase T' C ≫ pt →
        ∃ D : ↥(Algebra.PointDerivations (ResidueField T') Γ(Ak, Ue)
                ((Ue.topIso.inv ≫ e₁.appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of (ResidueField T'))).hom).hom)
                (Module.Dual (ResidueField T') V →ₗ[ResidueField T'] (ResidueField T' ⊗[T'] C))),
          ∀ a, D.1 a = tangentCoords T' V C (chartRingHom V C Ue w₁) a) ∧
    (∀ w₁ w₁' : Spec (CommRingCat.of (thickening T' V C)) ⟶ (Ue : Scheme.{u}),
        (w₁ ≫ Ue.ι) ≫ xk = RelTangentPoints.base V (thickeningSnd T' V C) →
        SquareZero.zeroSection V (reductionBase T' C) (thickeningFst T' V C) (thickeningSnd T' V C) (thickening_isPullback V C)
            ≫ w₁ ≫ Ue.ι = reductionBase T' C ≫ pt →
        (w₁' ≫ Ue.ι) ≫ xk = RelTangentPoints.base V (thickeningSnd T' V C) →
        SquareZero.zeroSection V (reductionBase T' C) (thickeningFst T' V C) (thickeningSnd T' V C) (thickening_isPullback V C)
            ≫ w₁' ≫ Ue.ι = reductionBase T' C ≫ pt →
        tangentCoords T' V C (chartRingHom V C Ue w₁) = tangentCoords T' V C (chartRingHom V C Ue w₁') → w₁ = w₁') ∧
    (∀ D : ↥(Algebra.PointDerivations (ResidueField T') Γ(Ak, Ue)
                ((Ue.topIso.inv ≫ e₁.appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of (ResidueField T'))).hom).hom)
                (Module.Dual (ResidueField T') V →ₗ[ResidueField T'] (ResidueField T' ⊗[T'] C))),
        ∃ w₁ : Spec (CommRingCat.of (thickening T' V C)) ⟶ (Ue : Scheme.{u}),
          (w₁ ≫ Ue.ι) ≫ xk = RelTangentPoints.base V (thickeningSnd T' V C) ∧
          SquareZero.zeroSection V (reductionBase T' C) (thickeningFst T' V C) (thickeningSnd T' V C) (thickening_isPullback V C)
              ≫ w₁ ≫ Ue.ι = reductionBase T' C ≫ pt ∧
          ∀ a, D.1 a = tangentCoords T' V C (chartRingHom V C Ue w₁) a) := by p2m_exact_reverting @_root_.P2MW.S_AlgebraicGeometry_SmallExtension_mem_pointDerivations_tangentCoords_and_injective_and_surjective.solution
