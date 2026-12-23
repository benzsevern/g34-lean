module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedCompactTotal
import all HodgeLean.Foundations.Program.G34Native.MarkedCompactTotalProofs
import HodgeLean.Foundations.Program.G34Native.MarkedMovingDiscFill
public import HodgeLean.Foundations.Program.G34Native.MarkedPuncturedCoverTransport
import all HodgeLean.Foundations.Program.G34Native.MarkedFullBaseCentredChartChecks

noncomputable section

open Filter Set Topology HodgeLean.Foundations.Program HodgeLean.Foundations.Library.Hurwitz

namespace HodgeLean.Foundations.Program.G34Native.MarkedCompactTotal

/-- The global sheets embed openly in the compact attachment quotient.
Source: `MarkedCompactTotalProofs.patch_punctured_attachment` and the quotient topology. -/
public theorem globalAttachment_openEmbedding :
    IsOpenEmbedding (fun x : MarkedFullBaseGlobalSheet.Total ↦ attach (.inl x)) := by
  let f : MarkedFullBaseGlobalSheet.Total → Total := fun x ↦ attach (.inl x)
  have hf : Function.Injective f := fun _ _ h ↦
    Sum.inl_injective (Quotient.exact h : pointLabel (.inl _) = pointLabel (.inl _))
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap
    (continuous_coinduced_rng.comp continuous_inl) hf ?_
  intro U hU
  apply isOpen_coinduced.mpr
  refine isOpen_sum_iff.mpr ⟨?_, isOpen_sigma_iff.mpr (fun a ↦ ?_)⟩
  · change IsOpen (f ⁻¹' (f '' U))
    rwa [Set.preimage_image_eq _ hf]
  · let q : pathComponent a.parameter × PowerDisc.Punctured →
          pathComponent a.parameter × PowerDisc.Disc :=
        fun z ↦ (z.1, ⟨z.2.val, z.2.property.2⟩)
    have hq : IsOpenEmbedding q := IsOpenEmbedding.id.prodMap puncturedDisc_openEmbedding
    have he : (Sigma.mk a ⁻¹' (Sum.inr ⁻¹' (attach ⁻¹' (f '' U)))) =
        q '' (seam a ⁻¹' U) := by
      ext x
      constructor
      · rintro ⟨y, hy, hxy⟩
        have hlabel : pointLabel (.inl y) = pointLabel (.inr ⟨a, x⟩) := Quotient.exact hxy
        by_cases hz : x.2.val = 0
        · simp only [pointLabel, dif_pos hz, Sum.inl_ne_inr] at hlabel
        · refine ⟨(x.1, ⟨x.2.val, hz, x.2.property⟩), ?_, rfl⟩
          simp only [pointLabel, dif_neg hz, Sum.inl.injEq] at hlabel
          change seam a (x.1, ⟨x.2.val, hz, x.2.property⟩) ∈ U
          rwa [← hlabel]
      · rintro ⟨z, hz, rfl⟩
        exact ⟨seam a z, hz, (patch_punctured_attachment a z).symm⟩
    rw [he]
    exact hq.isOpenMap _ (hU.preimage (continuous_seam a))

local notation "D" => MarkedFullBaseGlobalSheet.centreCover
local notation "Sheets" => MarkedFullBaseGlobalSheet.Total

private theorem centre_punctured_iff (z : boundary_punctured 17 × OnePoint ℂ) :
    z.2 ∈ (D z.1).puncturedBase ↔
      z.2 ∉ Set.range (fun j : Fin 20 ↦ (MarkedFullBaseChart.position z.1 j : OnePoint ℂ)) := by
  change z.2 ∉ Set.range (D z.1).branch ↔ _
  rw [MarkedFullBaseGlobalSheet.centre_branch]

private def configurationHomeomorph :
    MarkedFullBaseDescent.Configuration ≃ₜ PuncturedCoverConfiguration D where
  toFun x := ⟨x.val, (centre_punctured_iff x.val).mpr x.property⟩
  invFun x := ⟨x.val, (centre_punctured_iff x.val).mp x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_subtype_val.subtype_mk _
  continuous_invFun := continuous_subtype_val.subtype_mk _

private theorem exists_global_attachment (y : Total)
    (hy : (baseMap y).2 ∈ (D (baseMap y).1).puncturedBase) :
    ∃ x : Sheets, attach (.inl x) = y := by
  revert hy
  refine Quotient.inductionOn y (fun p hy ↦ ?_)
  rcases p with x | ⟨a, b, w⟩
  · exact ⟨x, rfl⟩
  · by_cases hw : w.val = 0
    · change (baseMap (patchMap a (b, w))).2 ∈
        (D (baseMap (patchMap a (b, w))).1).puncturedBase at hy
      rw [patch_zero_baseMap a b w hw] at hy
      exact ((centre_punctured_iff (b.val.val, (MarkedFullBaseChart.position b.val.val a.label :
        OnePoint ℂ))).mp hy ⟨a.label, rfl⟩).elim
    · let z : PowerDisc.Punctured := ⟨w.val, hw, w.property⟩
      exact ⟨seam a (b, z), (patch_punctured_attachment a (b, z)).symm⟩

private abbrev PuncturedFamilyTotal (F : TopologicalCoverFamily D) :=
  {z : F.Total // F.sphere z ∈ (D (F.projection z)).puncturedBase}

private theorem exists_puncturedFamilyHomeomorph
    (F : TopologicalCoverFamily D) (i : Total ≃ₜ F.Total)
    (hi : ∀ x, baseMap x = (F.projection (i x), F.sphere (i x))) :
    ∃ J : Sheets ≃ₜ PuncturedFamilyTotal F, ∀ x, (J x).val = i (attach (.inl x)) := by
  let g : Sheets → F.Total := fun x ↦ i (attach (.inl x))
  have hg : IsOpenEmbedding g := i.isOpenEmbedding.comp globalAttachment_openEmbedding
  have hcoords (x : Sheets) :
      (MarkedFullBaseGlobalSheet.projection x).val = (F.projection (g x), F.sphere (g x)) :=
    hi (attach (.inl x))
  let j : Sheets → PuncturedFamilyTotal F := fun x ↦ ⟨g x, by
    have h := (centre_punctured_iff (MarkedFullBaseGlobalSheet.projection x).val).mpr
      (MarkedFullBaseGlobalSheet.projection x).property
    rwa [hcoords x] at h⟩
  have hj : Continuous j := hg.continuous.subtype_mk _
  have hji : Function.Injective j := fun _ _ he ↦ hg.injective (congrArg Subtype.val he)
  have hjo : IsOpenMap j := by
    intro U hU
    have he : j '' U = Subtype.val ⁻¹' (g '' U) := by
      ext z
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x, hx, rfl⟩
      · rintro ⟨x, hx, hzx⟩
        exact ⟨x, hx, Subtype.ext hzx⟩
    rw [he]
    exact (hg.isOpenMap U hU).preimage continuous_subtype_val
  have hjs : Function.Surjective j := by
    intro z
    let y := i.symm z.val
    have hy : (baseMap y).2 ∈ (D (baseMap y).1).puncturedBase := by
      rw [hi y]
      change F.sphere (i y) ∈ (D (F.projection (i y))).puncturedBase
      simpa only [y, i.apply_symm_apply] using z.property
    obtain ⟨x, hx⟩ := exists_global_attachment y hy
    refine ⟨x, Subtype.ext ?_⟩
    change i (attach (.inl x)) = z.val
    rw [hx, i.apply_symm_apply]
  exact ⟨(Equiv.ofBijective j ⟨hji, hjs⟩).toHomeomorphOfContinuousOpen hj hjo,
    fun _ ↦ rfl⟩

/-- Identify the punctured family with the global sheets and transfer their covering map.
Source: `MarkedCompactTotalProofs.patch_zero_baseMap` and `IsCoveringMap.comp_homeomorph`. -/
public theorem puncturedConfigurationMap_isCoveringMap_of_compact_total
    (F : TopologicalCoverFamily D) (i : Total ≃ₜ F.Total)
    (hi : ∀ x, baseMap x = (F.projection (i x), F.sphere (i x)))
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection) :
    IsCoveringMap (puncturedConfigurationMap F) := by
  obtain ⟨J, hJ⟩ := exists_puncturedFamilyHomeomorph F i hi
  have hcomm : (configurationHomeomorph ∘ MarkedFullBaseGlobalSheet.projection) ∘ J.symm =
      puncturedConfigurationMap F := by
    funext z
    apply Subtype.ext
    change (MarkedFullBaseGlobalSheet.projection (J.symm z)).val =
      (F.projection z.val, F.sphere z.val)
    have he : (J (J.symm z)).val = z.val := congrArg Subtype.val (J.apply_symm_apply z)
    rw [hJ] at he
    have hc := hi (attach (.inl (J.symm z)))
    change (MarkedFullBaseGlobalSheet.projection (J.symm z)).val =
      (F.projection (i (attach (.inl (J.symm z)))), F.sphere (i (attach (.inl (J.symm z))))) at hc
    rwa [he] at hc
  rw [← hcomm]
  exact (hcover.homeomorph_comp configurationHomeomorph).comp_homeomorph J.symm

#print axioms globalAttachment_openEmbedding
#print axioms puncturedConfigurationMap_isCoveringMap_of_compact_total

end HodgeLean.Foundations.Program.G34Native.MarkedCompactTotal
