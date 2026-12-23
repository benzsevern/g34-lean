module
-- shake: keep-all

public import HodgeLean.Papers.G34.G34DeterminantWeightsProofs
import Mathlib.Tactic.NormNum

@[expose] public section

/-!
Implication from stable exterior subspaces, an equivariant marked multiplicity comparison,
and a determinant-one splitting to the two weight clauses of the ordered-product consumer.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.Adapters HodgeLean.RealDefs HodgeLean.Foundations
open HodgeLean.Foundations.Program.G34Native
open HodgeLean.Foundations.Program.G34Native.MarkedSupplierProjectors
open scoped TensorProduct

namespace HodgeLean.Papers.G34DeterminantWeights

/-- Linear algebra helper. A stable subspace contributes its determinant on its top exterior power.
Source: top exterior power determinant formula, `rfd_exteriorPower_map_top`. -/
theorem exteriorAlgebra_map_ιMulti_of_mapsTo
    {M : Type*} [AddCommGroup M] [Module ℂ M]
    (W : Submodule ℂ M) [Module.Finite ℂ W]
    {n : ℕ} (hn : Module.finrank ℂ W = n)
    (f : Module.End ℂ M) (hf : ∀ x ∈ W, f x ∈ W) (a : Fin n → W) :
    ExteriorAlgebra.map f (ExteriorAlgebra.map W.subtype (exteriorPower.ιMulti ℂ n a)) =
      LinearMap.det (f.restrict hf) •
        ExteriorAlgebra.map W.subtype (exteriorPower.ιMulti ℂ n a) :=
  G34DeterminantWeightsProofs.exteriorAlgebra_map_ιMulti_of_mapsTo_aux W hn f hf a

example := @exteriorAlgebra_map_ιMulti_of_mapsTo

set_option maxHeartbeats 400000 in
/-- An equivariant identification with the printed multiplicity gives the marked head weight.
Source: G34 v1.5, §3 Definition 3.2, §4 character condition and Proposition 4.6,
and §9 Lemma 9.1 (checked against source). -/
theorem marked_head_weil_det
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
            ExteriorAlgebra.map W.subtype (exteriorPower.ιMulti ℂ 8 a) :=
  G34DeterminantWeightsProofs.marked_head_weil_det_aux s head u hu

set_option maxHeartbeats 400000 in
example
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
      (hrank : Module.finrank ℂ W = 8)
      (α : ℂˣ)
      (hα : rfd_det (FDRep.of printedRepresentation) (markedPeriodFDRep s).ρ u hu = (α : ℂ)),
      ∀ a : Fin 8 → W,
        ExteriorAlgebra.map head (ExteriorAlgebra.map W.subtype (exteriorPower.ιMulti ℂ 8 a)) =
          (α : ℂ) • ExteriorAlgebra.map W.subtype (exteriorPower.ιMulti ℂ 8 a) := by
  intro W e hmap hact hrank α hα a
  rw [← hα]
  exact (marked_head_weil_det s head u hu e hmap hact hrank).2 a

/-- Linear algebra helper. For a determinant-one block action, the complementary wedge has reciprocal selected weight.
Source: G34 v1.5, Proposition 4.6, Step 1 (checked against source). -/
theorem complement_eigenwedge_weight
    {S T M : Type*} [AddCommGroup S] [Module ℂ S] [Module.Finite ℂ S]
    [AddCommGroup T] [Module ℂ T] [Module.Finite ℂ T]
    [AddCommGroup M] [Module ℂ M]
    (e : (S × T) ≃ₗ[ℂ] M) (f : Module.End ℂ S) (g : Module.End ℂ T)
    (u : Module.End ℂ M) (hu : u = e.conj (LinearMap.prodMap f g))
    (hdet : LinearMap.det u = 1) {n : ℕ} (b : Module.Basis (Fin n) ℂ T) :
    let Z := ExteriorAlgebra.map (e.toLinearMap ∘ₗ LinearMap.inr ℂ S T)
      (exteriorPower.ιMulti ℂ n b)
    ExteriorAlgebra.map u Z = (LinearMap.det f)⁻¹ • Z :=
  G34DeterminantWeightsProofs.complement_eigenwedge_weight_aux e f g u hu hdet b

example := @complement_eigenwedge_weight

set_option maxHeartbeats 400000 in
/-- The head action on the transported slit fibre has the printed determinant weight.
Source: G34 v1.5, §3 Definition 3.2, §4 character condition and Proposition 4.6,
and §9 Lemma 9.1 (checked against source). -/
theorem marked_head_weil_det_transported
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
          (α : ℂ) • ExteriorAlgebra.map W.subtype (exteriorPower.ιMulti ℂ 8 a) :=
  G34DeterminantWeightsProofs.marked_head_weil_det_transported_aux e he t

set_option maxHeartbeats 400000 in
example := @marked_head_weil_det_transported

set_option maxHeartbeats 400000 in
/-- A specified complement wedge has the reciprocal selected weight.
Source: G34 v1.5, §4 Proposition 4.6, Step 1 (checked against source). -/
theorem complement_eigenwedge_weight_of_eq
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
    ExteriorAlgebra.map u Zj = ((βj : ℂ)⁻¹) • Zj :=
  G34DeterminantWeightsProofs.complement_eigenwedge_weight_of_eq_aux E f g u hu hdet b βj hβ Zj hZj

set_option maxHeartbeats 400000 in
example := @complement_eigenwedge_weight_of_eq

#print axioms exteriorAlgebra_map_ιMulti_of_mapsTo
#print axioms marked_head_weil_det
#print axioms complement_eigenwedge_weight

#print axioms marked_head_weil_det_transported
#print axioms complement_eigenwedge_weight_of_eq

end HodgeLean.Papers.G34DeterminantWeights
