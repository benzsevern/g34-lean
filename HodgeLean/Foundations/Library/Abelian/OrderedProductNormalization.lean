module

public import HodgeLean.Foundations.Library.Abelian.OrderedProductMarking
public import HodgeLean.Adapters.AbelianHomPullback

@[expose] public section

/-! # Integral normalization of ordered product pullbacks -/
noncomputable section
open CategoryTheory AlgebraicGeometry HodgeLean.RealDefs HodgeLean.Adapters
open scoped TensorProduct CategoryTheory.MonObj
namespace HodgeLean.Foundations
open Program

/-- Postcomposition by integral multiplication scales the complex degree-one pullback.
Source: Birkenhake–Lange, §§1.2–1.3; functoriality of H¹. -/
theorem normalizedProjection_one (J A : AbelianQuotient.Variety)
    (q : J.X ⟶ A.X) (n : ℕ) :
    (homPullback (q ≫ 𝟙 A.X ^ n) 1).baseChange ℂ =
      (n : ℂ) • (homPullback q 1).baseChange ℂ := by
  rw [spec_homPullback_comp, ← zpow_natCast, spec_homPullback_zpow,
    spec_homPullback_id, Int.cast_natCast, LinearMap.comp_smul,
    LinearMap.comp_id, LinearMap.baseChange_smul]
  apply LinearMap.ext
  intro v
  simp only [LinearMap.smul_apply]
  rw [← algebraMap_smul ℂ (n : ℚ), map_natCast]

/-- A multiplication normalization preserves the intertwining of the same projection.
Source: G34 v1.5, Proposition 4.6, step 2; `normalizedProjection_one`. -/
theorem normalizedProjection_intertwines (J A : AbelianQuotient.Variety)
    (q : J.X ⟶ A.X) (n : ℕ)
    (u : Module.End ℂ (ℂ ⊗[ℚ] HQ J.X 1))
    (a : Module.End ℂ (ℂ ⊗[ℚ] HQ A.X 1))
    (h : u ∘ₗ (homPullback q 1).baseChange ℂ =
      (homPullback q 1).baseChange ℂ ∘ₗ a) :
    u ∘ₗ (homPullback (q ≫ 𝟙 A.X ^ n) 1).baseChange ℂ =
      (homPullback (q ≫ 𝟙 A.X ^ n) 1).baseChange ℂ ∘ₗ a := by
  rw [normalizedProjection_one]
  apply LinearMap.ext
  intro v
  simpa only [LinearMap.comp_apply, LinearMap.smul_apply, map_smul] using
    congrArg (fun z => (n : ℂ) • z) (LinearMap.congr_fun h v)

#print axioms normalizedProjection_one
#print axioms normalizedProjection_intertwines
end HodgeLean.Foundations
