module

public import HodgeLean.Papers.G32.G32RepTransportProofs
public import HodgeLean.Foundations.Program.CompensationAssemblyContraction
public import HodgeLean.Foundations.Program.G34Native.MarkedSupplierProjectorsDefs
public import HodgeLean.Foundations.Program.G34Native.MarkedPlumbingDiagonalDataDefs

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.Adapters HodgeLean.RealDefs HodgeLean.Foundations
open HodgeLean.Foundations.Program.G34Native
open HodgeLean.Foundations.Program.G34Native.MarkedSupplierProjectors
open scoped TensorProduct

namespace HodgeLean.Papers.G34DeterminantWeightsProofs

theorem exteriorAlgebra_map_ιMulti_of_mapsTo_aux
    {M : Type*} [AddCommGroup M] [Module ℂ M]
    (W : Submodule ℂ M) [Module.Finite ℂ W]
    {n : ℕ} (hn : Module.finrank ℂ W = n)
    (f : Module.End ℂ M) (hf : ∀ x ∈ W, f x ∈ W) (a : Fin n → W) :
    ExteriorAlgebra.map f (ExteriorAlgebra.map W.subtype (exteriorPower.ιMulti ℂ n a)) =
      LinearMap.det (f.restrict hf) •
        ExteriorAlgebra.map W.subtype (exteriorPower.ιMulti ℂ n a) := by
  have hcomp : f ∘ₗ W.subtype = W.subtype ∘ₗ f.restrict hf := rfl
  rw [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map, hcomp,
    ← ExteriorAlgebra.map_comp_map, AlgHom.comp_apply,
    ← Program.cq_exteriorPower_map_coe n (f.restrict hf), rfd_exteriorPower_map_top hn, Submodule.coe_smul, map_smul]

set_option maxHeartbeats 400000 in
theorem marked_head_weil_det_aux
    (s : PrintedCoverIndex)
    (head : Module.End ℂ (ℂ ⊗[ℚ] HQ (markedPrintedGeometricPrymFamily.toPrymFamily.fiber s).X 1))
    (u : Module.End ℂ (markedPeriodFDRep s))
    (hu : u ∈ Subalgebra.centralizer ℂ (Set.range (markedPeriodFDRep s).ρ)) :
    letI := (torusCohomology_cupProductOf
      (markedPrintedGeometricPrymFamily.toPrymFamily.fiber s).X).finite
    let W := (markedPrintedGeometricPrymFamily.toPrymFamily.fiber s).W.Vs
    ∀ (e : W ≃ₗ[ℂ] rfd_mult (FDRep.of printedRepresentation) (markedPeriodFDRep s).ρ)
      (hmap : ∀ x ∈ W, head x ∈ W)
      (hact : e.toLinearMap ∘ₗ head.restrict hmap =
        rfd_multAct (FDRep.of printedRepresentation) (markedPeriodFDRep s).ρ u hu ∘ₗ
          e.toLinearMap)
      (hrank : Module.finrank ℂ W = 8),
      LinearMap.det (head.restrict hmap) =
        rfd_det (FDRep.of printedRepresentation) (markedPeriodFDRep s).ρ u hu ∧
      ∀ a : Fin 8 → W,
        ExteriorAlgebra.map head (ExteriorAlgebra.map W.subtype (exteriorPower.ιMulti ℂ 8 a)) =
          rfd_det (FDRep.of printedRepresentation) (markedPeriodFDRep s).ρ u hu •
            ExteriorAlgebra.map W.subtype (exteriorPower.ιMulti ℂ 8 a) := by
  intro W e hmap hact hrank
  have hconj : rfd_multAct (FDRep.of printedRepresentation) (markedPeriodFDRep s).ρ u hu =
      e.toLinearMap ∘ₗ head.restrict hmap ∘ₗ e.symm.toLinearMap := by
    apply LinearMap.ext
    intro x
    have hx := LinearMap.congr_fun hact (e.symm x)
    simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
      using hx.symm
  have hdet : LinearMap.det (head.restrict hmap) =
      rfd_det (FDRep.of printedRepresentation) (markedPeriodFDRep s).ρ u hu := by
    unfold rfd_det
    rw [hconj, LinearMap.det_conj]
  refine ⟨hdet, fun a => ?_⟩
  rw [← hdet]
  exact exteriorAlgebra_map_ιMulti_of_mapsTo_aux W hrank head hmap a

theorem complement_eigenwedge_weight_aux
    {S T M : Type*} [AddCommGroup S] [Module ℂ S] [Module.Finite ℂ S]
    [AddCommGroup T] [Module ℂ T] [Module.Finite ℂ T]
    [AddCommGroup M] [Module ℂ M]
    (e : (S × T) ≃ₗ[ℂ] M) (f : Module.End ℂ S) (g : Module.End ℂ T)
    (u : Module.End ℂ M) (hu : u = e.conj (LinearMap.prodMap f g))
    (hdet : LinearMap.det u = 1) {n : ℕ} (b : Module.Basis (Fin n) ℂ T) :
    let Z := ExteriorAlgebra.map (e.toLinearMap ∘ₗ LinearMap.inr ℂ S T)
      (exteriorPower.ιMulti ℂ n b)
    ExteriorAlgebra.map u Z = (LinearMap.det f)⁻¹ • Z := by
  intro Z
  have hcomp : u ∘ₗ (e.toLinearMap ∘ₗ LinearMap.inr ℂ S T) =
      (e.toLinearMap ∘ₗ LinearMap.inr ℂ S T) ∘ₗ g := by
    apply LinearMap.ext
    intro x
    simp only [hu, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.conj_apply_apply,
      LinearEquiv.symm_apply_apply, LinearMap.inr_apply, LinearMap.prodMap_apply, map_zero]
  have hprod : LinearMap.det f * LinearMap.det g = 1 := by
    simpa only [hu, LinearEquiv.conj_apply, LinearMap.comp_assoc,
      LinearMap.det_conj, LinearMap.det_prodMap] using hdet
  have hn : Module.finrank ℂ T = n := by
    simpa only [Fintype.card_fin] using Module.finrank_eq_card_basis b
  change ExteriorAlgebra.map u (ExteriorAlgebra.map (e.toLinearMap ∘ₗ LinearMap.inr ℂ S T)
    (exteriorPower.ιMulti ℂ n b)) = (LinearMap.det f)⁻¹ • Z
  rw [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map, hcomp,
    ← ExteriorAlgebra.map_comp_map, AlgHom.comp_apply, ← Program.cq_exteriorPower_map_coe n g,
    rfd_exteriorPower_map_top hn, Submodule.coe_smul, map_smul,
    eq_inv_of_mul_eq_one_right hprod]

set_option maxHeartbeats 400000 in
theorem marked_head_weil_det_transported_aux
    (e : Fin 17 → ℕ) (he : ∀ j, 0 < e j)
    (t : ↥(marked_smoothing_domain (smoothing_power_neighborhood marked_plumbing_neighborhood e))) :
    let P := (markedPlumbingTransportedPrymFamily e he).toPrymFamily.fiber t
    let s := markedPlumbingSlitIndex e he t
    letI := (torusCohomology_cupProductOf P.X).finite
    let W := P.W.Vs
    ∀ (head : Module.End ℂ (ℂ ⊗[ℚ] HQ P.X 1))
      (u : Module.End ℂ (markedPeriodFDRep s))
      (hu : u ∈ Subalgebra.centralizer ℂ (Set.range (markedPeriodFDRep s).ρ))
      (comparison : W ≃ₗ[ℂ] rfd_mult (FDRep.of printedRepresentation) (markedPeriodFDRep s).ρ)
      (hmap : ∀ x ∈ W, head x ∈ W)
      (hact : comparison.toLinearMap ∘ₗ head.restrict hmap =
        rfd_multAct (FDRep.of printedRepresentation) (markedPeriodFDRep s).ρ u hu ∘ₗ
          comparison.toLinearMap)
      (hrank : Module.finrank ℂ W = 8)
      (α : ℂˣ)
      (hα : rfd_det (FDRep.of printedRepresentation) (markedPeriodFDRep s).ρ u hu = (α : ℂ)),
      LinearMap.det (head.restrict hmap) =
        rfd_det (FDRep.of printedRepresentation) (markedPeriodFDRep s).ρ u hu ∧
      ∀ a : Fin 8 → W,
        ExteriorAlgebra.map head
            (ExteriorAlgebra.map W.subtype (exteriorPower.ιMulti ℂ 8 a)) =
          (α : ℂ) • ExteriorAlgebra.map W.subtype (exteriorPower.ιMulti ℂ 8 a) := by
  intro P s W head u hu comparison hmap hact hrank α hα
  have hconj : rfd_multAct (FDRep.of printedRepresentation) (markedPeriodFDRep s).ρ u hu =
      comparison.toLinearMap ∘ₗ head.restrict hmap ∘ₗ comparison.symm.toLinearMap := by
    apply LinearMap.ext
    intro x
    have hx := LinearMap.congr_fun hact (comparison.symm x)
    simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
      using hx.symm
  have hdet : LinearMap.det (head.restrict hmap) =
      rfd_det (FDRep.of printedRepresentation) (markedPeriodFDRep s).ρ u hu := by
    unfold rfd_det
    rw [hconj, LinearMap.det_conj]
  refine ⟨hdet, fun a => ?_⟩
  rw [← hα, ← hdet]
  exact exteriorAlgebra_map_ιMulti_of_mapsTo_aux W hrank head hmap a

set_option maxHeartbeats 400000 in
theorem complement_eigenwedge_weight_of_eq_aux
    {S T M : Type*} [AddCommGroup S] [Module ℂ S] [Module.Finite ℂ S]
    [AddCommGroup T] [Module ℂ T] [Module.Finite ℂ T]
    [AddCommGroup M] [Module ℂ M]
    (E : (S × T) ≃ₗ[ℂ] M) (f : Module.End ℂ S) (g : Module.End ℂ T)
    (u : Module.End ℂ M) (hu : u = E.conj (LinearMap.prodMap f g))
    (hdet : LinearMap.det u = 1) {n : ℕ} (b : Module.Basis (Fin n) ℂ T)
    (βj : ℂˣ) (hβ : LinearMap.det f = (βj : ℂ))
    (Zj : ExteriorAlgebra ℂ M)
    (hZj : Zj = ExteriorAlgebra.map (E.toLinearMap ∘ₗ LinearMap.inr ℂ S T)
      (exteriorPower.ιMulti ℂ n b)) :
    ExteriorAlgebra.map u Zj = ((βj : ℂ)⁻¹) • Zj := by
  rw [hZj, ← hβ]
  exact complement_eigenwedge_weight_aux E f g u hu hdet b

#print axioms marked_head_weil_det_transported_aux
#print axioms complement_eigenwedge_weight_of_eq_aux

end HodgeLean.Papers.G34DeterminantWeightsProofs
