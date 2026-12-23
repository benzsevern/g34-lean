module
-- shake: keep-all

public import HodgeLean.Foundations.Library.Abelian.OrderedProductNormalization

/-! # Degree-one action on a retracted abelian factor -/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry
open HodgeLean.Adapters HodgeLean.RealDefs
open scoped CategoryTheory.MonObj TensorProduct

namespace HodgeLean.Foundations

theorem projectionPullback_lefschetz_intertwines_aux
    {J A : AbelianQuotient.Variety} (pol : HQ J.X 2)
    (inc : AbelianQuotient.Hom A J) (proj : AbelianQuotient.Hom J A)
    (degree : ℕ) (hpos : 0 < degree)
    (hret : inc.hom ≫ proj.hom = 𝟙 A.X ^ degree) :
    ∃ act : Module.End ℂ (ℂ ⊗[ℚ] HQ J.X 1) → Module.End ℂ (ℂ ⊗[ℚ] HQ A.X 1),
      ∀ u ∈ Program.g32p_lefschetz J.X pol,
        u ∘ₗ (homPullback proj.hom 1).baseChange ℂ =
          (homPullback proj.hom 1).baseChange ℂ ∘ₗ act u := by
  let p := (homPullback proj.hom 1).baseChange ℂ
  let i := (homPullback inc.hom 1).baseChange ℂ
  let d : ℂ := degree
  have hd : d ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hpos)
  have hip : i ∘ₗ p = d • LinearMap.id := by
    change (homPullback inc.hom 1).baseChange ℂ ∘ₗ
      (homPullback proj.hom 1).baseChange ℂ = _
    rw [← LinearMap.baseChange_comp, ← spec_homPullback_comp, hret]
    simpa only [Category.id_comp, spec_homPullback_id, LinearMap.baseChange_id, d] using
      normalizedProjection_one A A (𝟙 A.X) degree
  refine ⟨fun u => d⁻¹ • (i ∘ₗ u ∘ₗ p), fun u hu => ?_⟩
  have hcomm := hu.2.1 (proj.hom ≫ inc.hom) (by infer_instance)
  rw [spec_homPullback_comp, LinearMap.baseChange_comp] at hcomm
  change u ∘ₗ (p ∘ₗ i) = (p ∘ₗ i) ∘ₗ u at hcomm
  change u ∘ₗ p = p ∘ₗ (d⁻¹ • (i ∘ₗ u ∘ₗ p))
  apply LinearMap.ext
  intro x
  have hcomm_x := LinearMap.congr_fun hcomm (p x)
  have hip_x := LinearMap.congr_fun hip x
  simp only [LinearMap.comp_apply] at hcomm_x
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply] at hip_x
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, map_smul, ← hcomm_x, hip_x,
    smul_smul, inv_mul_cancel₀ hd, one_smul]

#print axioms projectionPullback_lefschetz_intertwines_aux

end HodgeLean.Foundations
