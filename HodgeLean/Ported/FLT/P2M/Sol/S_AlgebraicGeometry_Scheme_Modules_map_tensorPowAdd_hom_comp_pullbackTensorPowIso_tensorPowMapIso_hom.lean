/-
Ported from anthropics/fermats-last-theorem at commit 6e837e75, modified.
Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_AlgebraicGeometry_Scheme_Modules_map_tensorPowAdd_hom_comp_pullbackTensorPowIso_tensorPowMapIso_hom.lean
Copyright 2026 Anthropic, PBC. Licensed under the Apache License, Version 2.0;
see HodgeLean/Ported/FLT/LICENSE and HodgeLean/Ported/FLT/NOTICE.
Modifications: converted to the Lean module system, module paths relocated under
HodgeLean.Ported.FLT, and adapted to Lean v4.36.0 / Mathlib v4.36.0.
-/

module

public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_GradedOAlgebraSectionRing
public import HodgeLean.Ported.FLT.P2M.Util

set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 400000

namespace P2MW.S_AlgebraicGeometry_Scheme_Modules_map_tensorPowAdd_hom_comp_pullbackTensorPowIso_tensorPowMapIso_hom

set_option autoImplicit false

universe u

p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry P2MW.S_AlgebraicGeometry_Scheme_Modules_map_tensorPowAdd_hom_comp_pullbackTensorPowIso_tensorPowMapIso_hom.AlgebraicGeometry AlgebraicGeometry.Scheme.Modules"

namespace AlgebraicGeometry
p2m_export "AlgebraicGeometry" "Scheme.Modules.pullback Scheme Scheme.Modules Scheme.Modules.tensorPowAdd Scheme.Modules.tensorPowMapIso Scheme.Modules.pullbackTensorPowIso Scheme.Modules.pullbackTensorObjIso"
p2m_export "HodgeLean.Ported.FLT.AlgebraicGeometry" "Scheme.Modules.pullbackTensorPowIso"
p2m_export "HodgeLean.Ported.FLT.AlgebraicGeometry" "Scheme.Modules.tensorPowAdd"
p2m_export "HodgeLean.Ported.FLT.AlgebraicGeometry" "Scheme.Modules.tensorPowMapIso"
namespace MulMor
p2m_open "AlgebraicGeometry"

variable {X X' : Scheme.{u}} (c : X' ⟶ X) (L : X.Modules) (L' : X'.Modules) (e : (Scheme.Modules.pullback c).obj L ≅ L')

@[scoped simp] theorem tensorPowAdd_zero_hom (M : X.Modules) (m : ℕ) : (HodgeLean.Ported.FLT.AlgebraicGeometry.Scheme.Modules.tensorPowAdd M m 0).hom = (ρ_ (M.tensorPow m)).hom := rfl
@[scoped simp] theorem tensorPowAdd_succ_hom (M : X.Modules) (m n : ℕ) :
    (HodgeLean.Ported.FLT.AlgebraicGeometry.Scheme.Modules.tensorPowAdd M m (n + 1)).hom = (α_ (M.tensorPow m) (M.tensorPow n) M).inv ≫ (HodgeLean.Ported.FLT.AlgebraicGeometry.Scheme.Modules.tensorPowAdd M m n).hom ▷ M := rfl
@[scoped simp] theorem tensorPowMapIso_zero_hom : (HodgeLean.Ported.FLT.AlgebraicGeometry.Scheme.Modules.tensorPowMapIso e 0).hom = 𝟙 _ := rfl
@[scoped simp] theorem tensorPowMapIso_succ_hom (n : ℕ) : (HodgeLean.Ported.FLT.AlgebraicGeometry.Scheme.Modules.tensorPowMapIso e (n + 1)).hom = ((HodgeLean.Ported.FLT.AlgebraicGeometry.Scheme.Modules.tensorPowMapIso e n).hom ⊗ₘ e.hom) := rfl
@[scoped simp] theorem pullbackTensorPowIso_zero_hom :
    (HodgeLean.Ported.FLT.AlgebraicGeometry.Scheme.Modules.pullbackTensorPowIso c L 0).hom = Functor.OplaxMonoidal.η (Scheme.Modules.pullback c) := rfl
@[scoped simp] theorem pullbackTensorPowIso_succ_hom (n : ℕ) :
    (HodgeLean.Ported.FLT.AlgebraicGeometry.Scheme.Modules.pullbackTensorPowIso c L (n + 1)).hom =
      Functor.OplaxMonoidal.δ (Scheme.Modules.pullback c) (L.tensorPow n) L ≫
        (HodgeLean.Ported.FLT.AlgebraicGeometry.Scheme.Modules.pullbackTensorPowIso c L n).hom ▷ ((Scheme.Modules.pullback c).obj L) := rfl
@[scoped simp] theorem pullbackTensorObjIso_hom (M N : X.Modules) :
    (pullbackTensorObjIso c M N).hom = Functor.OplaxMonoidal.δ (Scheme.Modules.pullback c) M N := rfl

theorem main (m n : ℕ) :
    (Scheme.Modules.pullback c).map (HodgeLean.Ported.FLT.AlgebraicGeometry.Scheme.Modules.tensorPowAdd L m n).hom ≫
        ((HodgeLean.Ported.FLT.AlgebraicGeometry.Scheme.Modules.pullbackTensorPowIso c L (m + n)).hom ≫ (HodgeLean.Ported.FLT.AlgebraicGeometry.Scheme.Modules.tensorPowMapIso e (m + n)).hom) =
      (pullbackTensorObjIso c (L.tensorPow m) (L.tensorPow n)).hom ≫
        (((HodgeLean.Ported.FLT.AlgebraicGeometry.Scheme.Modules.pullbackTensorPowIso c L m).hom ≫ (HodgeLean.Ported.FLT.AlgebraicGeometry.Scheme.Modules.tensorPowMapIso e m).hom) ⊗ₘ
          ((HodgeLean.Ported.FLT.AlgebraicGeometry.Scheme.Modules.pullbackTensorPowIso c L n).hom ≫ (HodgeLean.Ported.FLT.AlgebraicGeometry.Scheme.Modules.tensorPowMapIso e n).hom)) ≫
        (HodgeLean.Ported.FLT.AlgebraicGeometry.Scheme.Modules.tensorPowAdd L' m n).hom := by
  induction n with
  | zero =>
    show (Scheme.Modules.pullback c).map (ρ_ (L.tensorPow m)).hom ≫ (HodgeLean.Ported.FLT.AlgebraicGeometry.Scheme.Modules.pullbackTensorPowIso c L m).hom ≫ (HodgeLean.Ported.FLT.AlgebraicGeometry.Scheme.Modules.tensorPowMapIso e m).hom =
      Functor.OplaxMonoidal.δ (Scheme.Modules.pullback c) (L.tensorPow m) (𝟙_ _) ≫
        (((HodgeLean.Ported.FLT.AlgebraicGeometry.Scheme.Modules.pullbackTensorPowIso c L m).hom ≫ (HodgeLean.Ported.FLT.AlgebraicGeometry.Scheme.Modules.tensorPowMapIso e m).hom) ⊗ₘ
          (Functor.OplaxMonoidal.η (Scheme.Modules.pullback c) ≫ 𝟙 _)) ≫ (ρ_ (L'.tensorPow m)).hom
    rw [Functor.Monoidal.map_rightUnitor, MonoidalCategory.tensorHom_def]
    simp only [Category.assoc, Category.comp_id]
    rw [← MonoidalCategory.whisker_exchange_assoc, MonoidalCategory.rightUnitor_naturality]
  | succ n ih =>
    show (Scheme.Modules.pullback c).map ((α_ (L.tensorPow m) (L.tensorPow n) L).inv ≫ (HodgeLean.Ported.FLT.AlgebraicGeometry.Scheme.Modules.tensorPowAdd L m n).hom ▷ L) ≫
        ((Functor.OplaxMonoidal.δ (Scheme.Modules.pullback c) (L.tensorPow (m + n)) L ≫
            (HodgeLean.Ported.FLT.AlgebraicGeometry.Scheme.Modules.pullbackTensorPowIso c L (m + n)).hom ▷ (Scheme.Modules.pullback c).obj L) ≫
          ((HodgeLean.Ported.FLT.AlgebraicGeometry.Scheme.Modules.tensorPowMapIso e (m + n)).hom ⊗ₘ e.hom)) =
      Functor.OplaxMonoidal.δ (Scheme.Modules.pullback c) (L.tensorPow m) (L.tensorPow n ⊗ L) ≫
        (((HodgeLean.Ported.FLT.AlgebraicGeometry.Scheme.Modules.pullbackTensorPowIso c L m).hom ≫ (HodgeLean.Ported.FLT.AlgebraicGeometry.Scheme.Modules.tensorPowMapIso e m).hom) ⊗ₘ
          ((Functor.OplaxMonoidal.δ (Scheme.Modules.pullback c) (L.tensorPow n) L ≫
              (HodgeLean.Ported.FLT.AlgebraicGeometry.Scheme.Modules.pullbackTensorPowIso c L n).hom ▷ (Scheme.Modules.pullback c).obj L) ≫
            ((HodgeLean.Ported.FLT.AlgebraicGeometry.Scheme.Modules.tensorPowMapIso e n).hom ⊗ₘ e.hom))) ≫
        ((α_ (L'.tensorPow m) (L'.tensorPow n) L').inv ≫ (HodgeLean.Ported.FLT.AlgebraicGeometry.Scheme.Modules.tensorPowAdd L' m n).hom ▷ L')

    generalize (HodgeLean.Ported.FLT.AlgebraicGeometry.Scheme.Modules.pullbackTensorPowIso c L m).hom = Pm, (HodgeLean.Ported.FLT.AlgebraicGeometry.Scheme.Modules.tensorPowMapIso e m).hom = Tm,
      (HodgeLean.Ported.FLT.AlgebraicGeometry.Scheme.Modules.pullbackTensorPowIso c L n).hom = Pn, (HodgeLean.Ported.FLT.AlgebraicGeometry.Scheme.Modules.tensorPowMapIso e n).hom = Tn at ih ⊢
    generalize (HodgeLean.Ported.FLT.AlgebraicGeometry.Scheme.Modules.pullbackTensorPowIso c L (m + n)).hom = Pmn, (HodgeLean.Ported.FLT.AlgebraicGeometry.Scheme.Modules.tensorPowMapIso e (m + n)).hom = Tmn,
      (HodgeLean.Ported.FLT.AlgebraicGeometry.Scheme.Modules.tensorPowAdd L m n).hom = a, (HodgeLean.Ported.FLT.AlgebraicGeometry.Scheme.Modules.tensorPowAdd L' m n).hom = a' at ih ⊢
    rw [Functor.map_comp, Functor.Monoidal.map_associator_inv]
    simp only [Category.assoc]
    rw [← Functor.LaxMonoidal.μ_natural_left_assoc, Functor.Monoidal.μ_δ_assoc]
    have ih' := congrArg (fun φ => φ ▷ (Scheme.Modules.pullback c).obj L) ih
    simp only [pullbackTensorObjIso_hom, MonoidalCategory.comp_whiskerRight, Category.assoc] at ih'
    simp only [MonoidalCategory.tensorHom_def, MonoidalCategory.comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [reassoc_of% ih']
    simp only [Functor.Monoidal.whiskerRight_μ_δ_assoc]
    congr 1
    symm
    rw [← MonoidalCategory.whisker_exchange_assoc, ← MonoidalCategory.whisker_exchange_assoc,
      MonoidalCategory.associator_inv_naturality_right_assoc, MonoidalCategory.whisker_exchange]
    rw [← MonoidalCategory.tensorHom_id (Pm ≫ Tm ⊗ₘ Pn ≫ Tn) ((Scheme.Modules.pullback c).obj L),
      ← MonoidalCategory.associator_inv_naturality_assoc]
    simp only [MonoidalCategory.tensorHom_def, MonoidalCategory.comp_whiskerRight, MonoidalCategory.whiskerLeft_comp,
      MonoidalCategory.whiskerLeft_id, Category.assoc, Category.comp_id, Category.id_comp]

end AlgebraicGeometry.MulMor
p2m_reactivate "P2MW.S_AlgebraicGeometry_Scheme_Modules_map_tensorPowAdd_hom_comp_pullbackTensorPowIso_tensorPowMapIso_hom.AlgebraicGeometry P2MW.S_AlgebraicGeometry_Scheme_Modules_map_tensorPowAdd_hom_comp_pullbackTensorPowIso_tensorPowMapIso_hom.AlgebraicGeometry.MulMor"
p2m_reactivate "P2MW.S_AlgebraicGeometry_Scheme_Modules_map_tensorPowAdd_hom_comp_pullbackTensorPowIso_tensorPowMapIso_hom.AlgebraicGeometry"

public theorem solution
    {X X' : Scheme.{u}} (c : X' ⟶ X) (L : X.Modules) (L' : X'.Modules) (e : (Scheme.Modules.pullback c).obj L ≅ L')
    (m n : ℕ) :
    (Scheme.Modules.pullback c).map (HodgeLean.Ported.FLT.AlgebraicGeometry.Scheme.Modules.tensorPowAdd L m n).hom ≫
        (HodgeLean.Ported.FLT.AlgebraicGeometry.Scheme.Modules.pullbackTensorPowIso c L (m + n) ≪≫ HodgeLean.Ported.FLT.AlgebraicGeometry.Scheme.Modules.tensorPowMapIso e (m + n)).hom =
      (Scheme.Modules.pullbackTensorObjIso c (L.tensorPow m) (L.tensorPow n)).hom ≫
        ((HodgeLean.Ported.FLT.AlgebraicGeometry.Scheme.Modules.pullbackTensorPowIso c L m ≪≫ HodgeLean.Ported.FLT.AlgebraicGeometry.Scheme.Modules.tensorPowMapIso e m).hom ⊗ₘ
          (HodgeLean.Ported.FLT.AlgebraicGeometry.Scheme.Modules.pullbackTensorPowIso c L n ≪≫ HodgeLean.Ported.FLT.AlgebraicGeometry.Scheme.Modules.tensorPowMapIso e n).hom) ≫
        (HodgeLean.Ported.FLT.AlgebraicGeometry.Scheme.Modules.tensorPowAdd L' m n).hom := by
  simp only [Iso.trans_hom]
  exact AlgebraicGeometry.MulMor.main c L L' e m n
