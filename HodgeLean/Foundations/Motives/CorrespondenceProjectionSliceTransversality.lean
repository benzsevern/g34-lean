module

public import HodgeLean.Foundations.Motives.CorrespondenceProjectionSliceModelFormula
public import HodgeLean.Foundations.Motives.CorrespondenceProjectionRadialTransversality

@[expose] public section

/-! # Transversality of the actual projection-normal slice map -/
noncomputable section
open AlgebraicTopology.Singular HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The identity vertical derivative in an actual ambient product chart
supplies a nonzero determinant for the original compressed slice map.
Source: Fulton, Intersection Theory, §7.1; Griffiths--Harris, §0.4. -/
theorem projection_slice_normal_derivative
    {M N Z : Type} [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace Z]
    (H : Z ≃ₜ (M × N)) (n r p r' : ℕ)
    (l : OpenPartialHomeomorph M (Fin n → ℂ))
    (e : OpenPartialHomeomorph N ((Fin r → ℂ) × (Fin p → ℂ)))
    (C : OpenPartialHomeomorph Z ((Fin r' → ℂ) × (Fin (n + p) → ℂ)))
    (S : Set N) (hS : ∀ y ∈ e.source, y ∈ S ↔ (e y).2 = 0)
    (x : N) (V : Set (Fin p → ℂ))
    (hV : ∀ v ∈ V, ((e x).1, v) ∈ e.target)
    (ρ : ℝ) (hρ : 0 < ρ) (hball : Metric.ball (0 : Fin p → ℂ) ρ ⊆ V)
    (a : M) (ha : (a, (0 : Fin p → ℂ)) ∈ (projectionSliceSourceChart n p l).source)
    (htrans : HasFDerivAt
      (fun v => (C ((H.toOpenPartialHomeomorph.trans (projectionProductChart n r p l e)).symm
        ((e x).1, v + Fin.append (l a) (0 : Fin p → ℂ)))).2)
      (ContinuousLinearMap.id ℂ (Fin (n + p) → ℂ)) 0) :
    ∃ B : Matrix (Fin (n + p)) (Fin (n + p)) ℂ, B.det ≠ 0 ∧
      HasFDerivAt (fun v =>
        let z := chartModelEmbedding (n + p) (projectionSliceSourceChart n p l) (a, 0) ha v
        (C (H.symm (z.1, compressedNormalDiskMap r p e S hS x V hV ρ hρ hball z.2))).2)
        (B.mulVecLin.toContinuousLinearMap : (Fin (n + p) → ℂ) →L[ℂ] (Fin (n + p) → ℂ)) 0 := by
  obtain ⟨B, hB, hd⟩ := projection_radial_transverse_normal_derivative n p r r'
    (H.toOpenPartialHomeomorph.trans (projectionProductChart n r p l e)) C
    (e x).1 (l a) ρ (chartRadius (n + p) (projectionSliceSourceChart n p l) (a, 0) ha)
    hρ (chartRadius_pos _ _ _ _) htrans
  refine ⟨B, hB, ?_⟩
  apply hd.congr_of_eventuallyEq
  apply Filter.Eventually.of_forall
  intro v
  dsimp only
  rw [projectionSliceSourceChart_model_formula n r p l e S hS x V hV ρ hρ hball a ha v]
  simp only [add_zero]
  rfl

end HodgeLean.Foundations.Motives
