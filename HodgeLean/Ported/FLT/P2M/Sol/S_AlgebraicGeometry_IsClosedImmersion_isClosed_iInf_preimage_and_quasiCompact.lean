/-
Ported from anthropics/fermats-last-theorem at commit 6e837e75, modified.
Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_AlgebraicGeometry_IsClosedImmersion_isClosed_iInf_preimage_and_quasiCompact.lean
Copyright 2026 Anthropic, PBC. Licensed under the Apache License, Version 2.0;
see HodgeLean/Ported/FLT/LICENSE and HodgeLean/Ported/FLT/NOTICE.
Modifications: converted to the Lean module system, module paths relocated under
HodgeLean.Ported.FLT, and adapted to Lean v4.36.0 / Mathlib v4.36.0.
-/

module

public import Mathlib
public import HodgeLean.Ported.FLT.P2M.Util

set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 400000

namespace P2MW.S_AlgebraicGeometry_IsClosedImmersion_isClosed_iInf_preimage_and_quasiCompact

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u v

public theorem solution
    {B E P : Scheme.{u}} (m : E ⟶ P) (hm : IsClosedImmersion m) (πP : P ⟶ B)
    {ι : Type v} [Finite ι] (W : ι → P.Opens)
    (hW : IsClosed ((⨅ j, W j : P.Opens) : Set P)) (hW' : QuasiCompact ((⨅ j, W j).ι ≫ πP)) :
    IsClosed ((⨅ j, m ⁻¹ᵁ (W j) : E.Opens) : Set E) ∧
      QuasiCompact ((⨅ j, m ⁻¹ᵁ (W j)).ι ≫ m ≫ πP) := by
  classical
  haveI : Fintype ι := Fintype.ofFinite ι
  have coe_iInf : ∀ {Z : Scheme.{u}} (V : ι → Z.Opens),
      ((⨅ j, V j : Z.Opens) : Set Z) = ⋂ j, (V j : Set Z) := by
    intro Z V
    rw [← Finset.inf_univ_eq_iInf, TopologicalSpace.Opens.coe_finset_inf, Finset.inf_univ_eq_iInf,
      Set.iInf_eq_iInter]
    rfl
  have key : (⨅ j, m ⁻¹ᵁ (W j)) = m ⁻¹ᵁ (⨅ j, W j) := by
    apply TopologicalSpace.Opens.ext
    rw [coe_iInf, Scheme.Hom.coe_preimage, coe_iInf, Set.preimage_iInter]
    rfl
  rw [key]
  refine ⟨?_, ?_⟩
  · rw [Scheme.Hom.coe_preimage]
    exact hW.preimage m.continuous
  · have h : (m ⁻¹ᵁ (⨅ j, W j)).ι ≫ m ≫ πP = (m ∣_ (⨅ j, W j)) ≫ (⨅ j, W j).ι ≫ πP := by
      rw [← Category.assoc (m ∣_ _), morphismRestrict_ι, Category.assoc]
    rw [h]
    haveI := hm
    haveI := hW'
    infer_instance
