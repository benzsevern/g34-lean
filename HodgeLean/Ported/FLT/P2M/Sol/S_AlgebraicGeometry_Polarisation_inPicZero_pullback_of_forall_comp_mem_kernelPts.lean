/-
Ported from anthropics/fermats-last-theorem at commit 6e837e75, modified.
Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_AlgebraicGeometry_Polarisation_inPicZero_pullback_of_forall_comp_mem_kernelPts.lean
Copyright 2026 Anthropic, PBC. Licensed under the Apache License, Version 2.0;
see HodgeLean/Ported/FLT/LICENSE and HodgeLean/Ported/FLT/NOTICE.
Modifications: converted to the Lean module system, module paths relocated under
HodgeLean.Ported.FLT, and adapted to Lean v4.36.0 / Mathlib v4.36.0.
-/

module

public import Mathlib
public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_PolarisedAbelianScheme
public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_PolarisationRosati
public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_PolarisationPicZero
public import HodgeLean.Ported.NYLL.SchemeTheory.Modules.Tensor.TensorPowers
public import HodgeLean.Ported.NYLL.SchemeTheory.Cohomology.Cech.OrderedAffineCoverCech
public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_OModulePresheafOfModules
public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_OModulePresheafEulerChar
public import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Polarisation_mem_kernelPts_iff_nonempty_pullback_translate_iso
public import HodgeLean.Ported.FLT.P2M.Util

set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 400000

namespace P2MW.S_AlgebraicGeometry_Polarisation_inPicZero_pullback_of_forall_comp_mem_kernelPts

set_option autoImplicit false

p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation"

public theorem solution
    (k : Type) [Field k] [IsAlgClosed k] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of k))
    (L : RelativeGroupLaw k f)
    {Y : Scheme.{0}} (fY : Y ⟶ Spec (CommRingCat.of k)) (j : Y ⟶ A) [IsClosedImmersion j] (hjf : j ≫ f = fY)
    (LY : RelativeGroupLaw k fY)
    (hj : ∀ {T : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of k)) (P Q : SchemeHomOver t fY),
      (LY.mul t P Q).1 ≫ j =
        (L.mul t ⟨P.1 ≫ j, by rw [Category.assoc, hjf, P.2]⟩ ⟨Q.1 ≫ j, by rw [Category.assoc, hjf, Q.2]⟩).1)
    (𝓛 : A.Modules) (h𝓛 : Scheme.Modules.IsInvertible 𝓛)
    (hstab : ∀ y : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) fY,
      (⟨y.1 ≫ j, by rw [Category.assoc, hjf, y.2]⟩ : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f) ∈ kernelPts f L 𝓛) :
    InPicZero fY LY ((Scheme.Modules.pullback j).obj 𝓛) := by
  refine ⟨h𝓛.pullback j, fun y => ?_⟩

  let jy : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f := ⟨y.1 ≫ j, by rw [Category.assoc, hjf, y.2]⟩
  obtain ⟨e⟩ := (mem_kernelPts_iff_nonempty_pullback_translate_iso k f L 𝓛 jy).mp (hstab y)

  have hcomm : LY.translate y ≫ j = j ≫ L.translate jy := by

    have h1 := hj fY (RelativeGroupLaw.idPoint) ⟨fY ≫ y.1, by rw [Category.assoc, y.2, Category.comp_id]⟩

    have h2 := L.mul_natural f fY j hjf RelativeGroupLaw.idPoint
      ⟨f ≫ jy.1, by rw [Category.assoc, jy.2, Category.comp_id]⟩
    have h2' := congrArg Subtype.val h2
    rw [schemeHomOverComp_coe] at h2'
    unfold RelativeGroupLaw.translate
    rw [h1, h2']
    congr 2
    all_goals
      apply Subtype.ext
      simp only [schemeHomOverComp_coe, Category.assoc]
      first
        | rfl
        | (rw [← Category.assoc j f, hjf]; rfl)
        | (erw [Category.id_comp, Category.comp_id])
        | (rw [← Category.assoc j f, hjf])

  refine ⟨(Scheme.Modules.pullbackComp (LY.translate y) j).app 𝓛 ≪≫
    (Scheme.Modules.pullbackCongr hcomm).app 𝓛 ≪≫
    ((Scheme.Modules.pullbackComp j (L.translate jy)).app 𝓛).symm ≪≫
    (Scheme.Modules.pullback j).mapIso e⟩
