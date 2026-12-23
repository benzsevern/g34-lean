/-
Ported from anthropics/fermats-last-theorem at commit 6e837e75, modified.
Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_AlgebraicGeometry_Scheme_nonempty_orderedAffineCover_of_sup_eq_top.lean
Copyright 2026 Anthropic, PBC. Licensed under the Apache License, Version 2.0;
see HodgeLean/Ported/FLT/LICENSE and HodgeLean/Ported/FLT/NOTICE.
Modifications: converted to the Lean module system, module paths relocated under
HodgeLean.Ported.FLT, and adapted to Lean v4.36.0 / Mathlib v4.36.0.
-/

module

public import Mathlib
public import HodgeLean.Ported.NYLL.SchemeTheory.Cohomology.Cech.OrderedAffineCoverCech
public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_OModulePresheafOfModules
public import HodgeLean.Ported.FLT.P2M.Util

set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 400000

namespace P2MW.S_AlgebraicGeometry_Scheme_nonempty_orderedAffineCover_of_sup_eq_top

set_option autoImplicit false

universe u

open CategoryTheory AlgebraicGeometry

namespace K2SOL

theorem main
    {X : Scheme.{u}} (U V : X.Opens) (hUV : U ⊔ V = ⊤)
    (𝔛 : X.OrderedAffineCover) (𝔚 : ((U ⊓ V : X.Opens) : Scheme.{u}).OrderedAffineCover) :
    Nonempty ((U : Scheme.{u}).OrderedAffineCover) := by
  classical

  have hX : IsCompact (Set.univ : Set X) := by
    rw [← TopologicalSpace.Opens.coe_top, ← 𝔛.iSup_eq_top, TopologicalSpace.Opens.coe_iSup]
    exact isCompact_iUnion fun i => (𝔛.isAffineOpen i).isCompact

  have hK₁ : IsCompact ((V : Set X)ᶜ) :=
    hX.of_isClosed_subset V.isOpen.isClosed_compl (Set.subset_univ _)

  have hK₂ : IsCompact ((U ⊓ V : X.Opens) : Set X) := by
    have e : (U ⊓ V : X.Opens) = ⨆ i, (U ⊓ V).ι ''ᵁ 𝔚.U i := by
      rw [← Scheme.Hom.image_iSup, 𝔚.iSup_eq_top, Scheme.Opens.ι_image_top]
    rw [e, TopologicalSpace.Opens.coe_iSup]
    exact isCompact_iUnion fun i => ((𝔚.isAffineOpen i).image_of_isOpenImmersion _).isCompact

  have hUV' : (U : Set X) ∪ (V : Set X) = Set.univ := by
    rw [← TopologicalSpace.Opens.coe_sup, hUV, TopologicalSpace.Opens.coe_top]
  have hUeq : (U : Set X) = (V : Set X)ᶜ ∪ ((U ⊓ V : X.Opens) : Set X) := by
    ext x
    rw [TopologicalSpace.Opens.coe_inf, Set.mem_union, Set.mem_compl_iff, Set.mem_inter_iff]
    constructor
    · intro hx
      by_cases hv : x ∈ (V : Set X)
      · exact Or.inr ⟨hx, hv⟩
      · exact Or.inl hv
    · rintro (hv | ⟨hu, -⟩)
      · have hx : x ∈ (U : Set X) ∪ (V : Set X) := by rw [hUV']; exact Set.mem_univ x
        exact hx.resolve_right hv
      · exact hu
  have hUc : IsCompact (U : Set X) := by rw [hUeq]; exact hK₁.union hK₂

  let ι₀ : Type u := {W : X.Opens // IsAffineOpen W ∧ W ≤ U}
  have hcov : (U : Set X) ⊆ ⋃ i : ι₀, (i.1 : Set X) := by
    intro x hx
    obtain ⟨W, hW, hxW, hWU⟩ :=
      (TopologicalSpace.Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens) (show x ∈ U from hx)
    exact Set.mem_iUnion.mpr ⟨⟨W, hW, hWU⟩, hxW⟩
  obtain ⟨t, ht⟩ := hUc.elim_finite_subcover (fun i : ι₀ => (i.1 : Set X)) (fun i => i.1.isOpen) hcov

  let ι : Type u := {i : ι₀ // i ∈ t}
  letI : LinearOrder ι := LinearOrder.lift' (Fintype.equivFin ι) (Fintype.equivFin ι).injective
  refine ⟨{ ι := ι
            U := fun j => U.ι ⁻¹ᵁ j.1.1
            isAffineOpen := fun j => j.1.2.1.preimage_of_isOpenImmersion U.ι
              (by rw [Scheme.Opens.opensRange_ι]; exact j.1.2.2)
            iSup_eq_top := ?_ }⟩
  rw [eq_top_iff]
  rintro y -
  have hy : U.ι.base y ∈ (U : Set X) := by
    rw [← Scheme.Opens.range_ι]; exact ⟨y, rfl⟩
  obtain ⟨i, hi, hyi⟩ := Set.mem_iUnion₂.mp (ht hy)
  exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨i, hi⟩, hyi⟩

end K2SOL

public theorem solution
    {X : Scheme.{u}} (U V : X.Opens) (hUV : U ⊔ V = ⊤)
    (𝔛 : X.OrderedAffineCover) (𝔚 : ((U ⊓ V : X.Opens) : Scheme.{u}).OrderedAffineCover) :
    Nonempty ((U : Scheme.{u}).OrderedAffineCover) :=
  K2SOL.main U V hUV 𝔛 𝔚
