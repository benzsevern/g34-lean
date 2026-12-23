module

public import HodgeLean.Foundations.HermitianClassC7

@[expose] public section

/-! Binary norm rescaling with variable determinant representative. -/

noncomputable section
namespace HodgeLean.Foundations.HermitianClass
open HermitianForm

/-- Rescale a diagonal Hermitian plane to any specified representative of its determinant class.
Source: van Geemen, LNM 1594, §5.4; the determinant quotient by the norm subgroup. -/
theorem weil_rescale_binary (W : Type*) [AddCommGroup W]
    [Module (QuadraticAlgebra ℚ (-3) 0) W] (c t : ℚ) (hc : c ≠ 0) (ht : t ≠ 0)
    (e : W ≃ₗ[QuadraticAlgebra ℚ (-3) 0]
      (QuadraticAlgebra ℚ (-3) 0 × QuadraticAlgebra ℚ (-3) 0))
    (h : W →ₗ⋆[QuadraticAlgebra ℚ (-3) 0] W →ₗ[QuadraticAlgebra ℚ (-3) 0]
      QuadraticAlgebra ℚ (-3) 0)
    (he : ∀ y z, h y z = star (e y).1 * (e z).1 +
      star (e y).2 * algebraMap ℚ _ c * (e z).2)
    (hclass :
      ((Units.mk0 c hc : ℚˣ) : ℚˣ ⧸ normSubgroup (QuadraticAlgebra ℚ (-3) 0)) =
      ((Units.mk0 t ht : ℚˣ) :
        ℚˣ ⧸ normSubgroup (QuadraticAlgebra ℚ (-3) 0))) :
    ∃ e' : W ≃ₗ[QuadraticAlgebra ℚ (-3) 0]
        (QuadraticAlgebra ℚ (-3) 0 × QuadraticAlgebra ℚ (-3) 0),
      ∀ y z, h y z = star (e' y).1 * (e' z).1 +
        star (e' y).2 * algebraMap ℚ _ t * (e' z).2 := by
  let K := QuadraticAlgebra ℚ (-3) 0
  let uc : ℚˣ := Units.mk0 c hc
  let un : ℚˣ := Units.mk0 t ht
  have hmem : uc / un ∈ normSubgroup K := by
    exact QuotientGroup.eq_iff_div_mem.mp hclass
  obtain ⟨z, hz⟩ := mem_normSubgroup_iff.mp hmem
  have hz0 : z ≠ 0 := by
    intro hzero
    rw [hzero, QuadraticAlgebra.norm_zero] at hz
    have hunit : ((uc / un : ℚˣ) : ℚ) ≠ 0 := Units.ne_zero _
    exact hunit hz.symm
  let ez : K ≃ₗ[K] K :=
    { toFun := fun t ↦ z * t
      invFun := fun t ↦ z⁻¹ * t
      left_inv := fun t ↦ by simp [hz0]
      right_inv := fun t ↦ by simp [hz0]
      map_add' := fun x y ↦ by ring
      map_smul' := fun r x ↦ by change z * (r * x) = r * (z * x); ring }
  let ep := (LinearEquiv.refl K K).prodCongr ez
  let e' := e.trans ep
  refine ⟨e', fun y w ↦ ?_⟩
  rw [he y w]
  have hnorm : algebraMap ℚ K c = algebraMap ℚ K t * algebraMap ℚ K (QuadraticAlgebra.norm z) := by
    have hrat : c = t * QuadraticAlgebra.norm z := by
      rw [hz]
      change c = t * (c / t)
      field_simp
    calc
      algebraMap ℚ K c = algebraMap ℚ K (t * QuadraticAlgebra.norm z) :=
        congrArg (algebraMap ℚ K) hrat
      _ = algebraMap ℚ K t * algebraMap ℚ K (QuadraticAlgebra.norm z) := by
        exact map_mul _ _ _
  simp [e', ep, ez]
  change star (e y).2 * algebraMap ℚ K c * (e w).2 = _
  rw [hnorm, QuadraticAlgebra.algebraMap_norm_eq_mul_star]
  simp only [eq_ratCast]
  ring

#print axioms weil_rescale_binary


end HodgeLean.Foundations.HermitianClass
