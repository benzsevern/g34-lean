module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedPhiIntertwineProofs
import HodgeLean.Foundations.Program.G34Native.MarkedSmoothingFieldComparison

/-! Implication from a flat comparison and one based model marking to actual loop
transport in the limit-data check. -/

@[expose] public section

noncomputable section
open CategoryTheory
open scoped Matrix TensorProduct

namespace HodgeLean.Foundations.Program.G34Native

/-- A flat comparison carries the model loop matrices from one marking
to the complexified rational transport at the same reference.
Source: G34 v1.5, Lemma 8.2 and Appendix A; naturality of parallel transport
with the reference convention of `markedPrintedGeometricPrymFamily_based_coherence`. -/
theorem based_inverse_action_of_flat_comparison
    {B ι : Type*} [TopologicalSpace B] [Fintype ι] [DecidableEq ι]
    (L : d1_LocalSystem B) (M : FundamentalGroupoid B ⥤ ModuleCat ℂ)
    (b₀ : B) (A : FundamentalGroup B b₀ → Matrix ι ι ℂ)
    (m : (ι → ℂ) ≃ₗ[ℂ] M.obj (FundamentalGroupoid.mk b₀))
    (F : ∀ b : B, M.obj (FundamentalGroupoid.mk b) →ₗ[ℂ] L.cFiber b)
    (hflat : ∀ {b d : B} (p : Path.Homotopic.Quotient b d),
      (L.transport p).toLinearMap.baseChange ℂ ∘ₗ F b =
        F d ∘ₗ (M.map (show FundamentalGroupoid.mk b ⟶ FundamentalGroupoid.mk d from p)).hom)
    (hmodel : ∀ g : FundamentalGroup B b₀,
      (M.map (FundamentalGroup.toPath g)).hom ∘ₗ m.toLinearMap =
        m.toLinearMap ∘ₗ Matrix.toLin' (A g)) :
    ∀ g : FundamentalGroup B b₀,
      (L.transport (FundamentalGroup.toPath g)).toLinearMap.baseChange ℂ ∘ₗ
          (F b₀ ∘ₗ m.toLinearMap) =
        (F b₀ ∘ₗ m.toLinearMap) ∘ₗ Matrix.toLin' (A g) :=
  based_inverse_action_of_flat_comparison_aux L M b₀ A m F hflat hmodel

example
    {B ι : Type*} [TopologicalSpace B] [Fintype ι] [DecidableEq ι]
    (L : d1_LocalSystem B) (M : FundamentalGroupoid B ⥤ ModuleCat ℂ)
    (b₀ : B) (A : FundamentalGroup B b₀ → Matrix ι ι ℂ)
    (m : (ι → ℂ) ≃ₗ[ℂ] M.obj (FundamentalGroupoid.mk b₀))
    (F : ∀ b : B, M.obj (FundamentalGroupoid.mk b) →ₗ[ℂ] L.cFiber b)
    (hflat : ∀ {b d : B} (p : Path.Homotopic.Quotient b d),
      (L.transport p).toLinearMap.baseChange ℂ ∘ₗ F b =
        F d ∘ₗ (M.map (show FundamentalGroupoid.mk b ⟶ FundamentalGroupoid.mk d from p)).hom)
    (hmodel : ∀ g : FundamentalGroup B b₀,
      (M.map (FundamentalGroup.toPath g)).hom ∘ₗ m.toLinearMap =
        m.toLinearMap ∘ₗ Matrix.toLin' (A g))
    (g : FundamentalGroup B b₀) (v : ι → ℂ) :
    (L.transport (FundamentalGroup.toPath g)).toLinearMap.baseChange ℂ (F b₀ (m v)) =
      F b₀ (m (Matrix.toLin' (A g) v)) := by
  exact LinearMap.congr_fun (based_inverse_action_of_flat_comparison L M b₀ A m F hflat hmodel g) v

-- In reference coordinates, test the flat square on the vector 1.
example
    {B : Type*} [TopologicalSpace B]
    (L : d1_LocalSystem B) (M : FundamentalGroupoid B ⥤ ModuleCat ℂ)
    (b₀ : B) (g : FundamentalGroup B b₀)
    (m : ℂ ≃ₗ[ℂ] M.obj (FundamentalGroupoid.mk b₀))
    (a : ℂ ≃ₗ[ℂ] L.cFiber b₀)
    (hactual : (L.transport (FundamentalGroup.toPath g)).toLinearMap.baseChange ℂ
      (a 1) = a 2)
    (hmodel : (M.map (FundamentalGroup.toPath g)).hom (m 1) = m (1 / 2)) :
    ∃ F : M.obj (FundamentalGroupoid.mk b₀) →ₗ[ℂ] L.cFiber b₀,
      F ∘ₗ m.toLinearMap = a.toLinearMap ∧
      (L.transport (FundamentalGroup.toPath g)).toLinearMap.baseChange ℂ ∘ₗ F ≠
        F ∘ₗ (M.map (FundamentalGroup.toPath g)).hom := by
  let F := a.toLinearMap ∘ₗ m.symm.toLinearMap
  have hmark (z : ℂ) : F (m z) = a z := by simp [F]
  refine ⟨F, LinearMap.ext hmark, ?_⟩
  intro hflat
  have h := LinearMap.congr_fun hflat (m 1)
  change (L.transport (FundamentalGroup.toPath g)).toLinearMap.baseChange ℂ
    (F (m 1)) = F ((M.map (FundamentalGroup.toPath g)).hom (m 1)) at h
  rw [hmark, hactual, hmodel, hmark] at h
  have hbad : (2 : ℂ) = 1 / 2 := a.injective h
  norm_num at hbad

local notation "Shear" => (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℚ)

example {G : Type*} [Group G] (ρ : G →* Matrix (Fin 2) (Fin 2) ℚ)
    (g : G) (hg : ρ g = 1 + Shear) :
    ρ ((g⁻¹) ^ 2)⁻¹ = 1 + (2 : ℤ) • Shear ∧
      ρ ((g⁻¹) ^ 2) - 1 ≠ 0 := by
  have hN : Shear * Shear = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  have hinc : ρ ((g⁻¹) ^ 2) - 1 = (-2 : ℤ) • Shear :=
    oriented_pow_sub_one_of_sq_zero ρ g Shear hg hN 2 true
  have hsq : (ρ ((g⁻¹) ^ 2) - 1) * (ρ ((g⁻¹) ^ 2) - 1) = 0 := by
    rw [hinc, smul_mul_assoc, mul_smul_comm, hN, smul_zero, smul_zero]
  have hinvSub : ρ ((g⁻¹) ^ 2)⁻¹ - 1 = -(ρ ((g⁻¹) ^ 2) - 1) := by
    simpa only [↓reduceIte, Nat.cast_one, mul_one, neg_one_zsmul,
      pow_one] using
      oriented_pow_sub_one_of_sq_zero ρ ((g⁻¹) ^ 2) (ρ ((g⁻¹) ^ 2) - 1)
        (by abel) hsq 1 true
  have hinv : ρ ((g⁻¹) ^ 2)⁻¹ = 1 - (ρ ((g⁻¹) ^ 2) - 1) := by
    rw [← sub_add_cancel (ρ ((g⁻¹) ^ 2)⁻¹) 1, hinvSub]
    abel
  constructor
  · rw [hinv, hinc]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.one_apply, Matrix.smul_apply, zsmul_eq_mul]
  · rw [hinc]
    intro hzero
    have hentry := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℚ ↦ M 0 1) hzero
    norm_num [Matrix.smul_apply, zsmul_eq_mul] at hentry

end HodgeLean.Foundations.Program.G34Native
