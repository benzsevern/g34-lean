module

public import HodgeLean.Foundations.Program.LimitMixedHodgeTop2
public import HodgeLean.Foundations.Program.PeriodDomainGeometryDefs

@[expose] public section

/-!
# Linear algebra for the compact dual

Filtration-raising endomorphisms are nilpotent, and isometries carry bilinear orthogonal
complements to orthogonal complements.
-/

noncomputable section

open Module Set
open scoped TensorProduct

namespace HodgeLean.Foundations.Program

variable {V : Type*} [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V]

omit [Module.Finite ℚ V] in
theorem PeriodDomainGeometryGeo_pow_maps
    (C : d1b_Flag V) (X : Module.End ℂ (ℂ ⊗[ℚ] V))
    (hX : ∀ q, ∀ x ∈ C q, X x ∈ C (q + 1)) (k : ℕ) (q : ℤ) :
    ∀ x ∈ C q, (X ^ k) x ∈ C (q + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
      intro x hx
      rw [pow_succ', Module.End.mul_apply]
      convert hX (q + k) ((X ^ k) x) (ih x hx) using 2
      push_cast
      ring

omit [Module.Finite ℚ V] in
/-- Raising a finite exhaustive separated filtration is nilpotent. -/
theorem PeriodDomainGeometryGeo_isNilpotent_of_raises
    {n : ℤ} {Q : LinearMap.BilinForm ℚ V}
    (C : d1b_Flag V) (hC : d1b_IsIsotropicFlag n Q C)
    (X : Module.End ℂ (ℂ ⊗[ℚ] V))
    (hX : ∀ q, ∀ x ∈ C q, X x ∈ C (q + 1)) : IsNilpotent X := by
  obtain ⟨a, ha⟩ := hC.exhaustive
  obtain ⟨c, hc⟩ := hC.separated
  let k : ℕ := (c - a).toNat + 1
  refine ⟨k, LinearMap.ext fun x => ?_⟩
  have hk : c ≤ a + (k : ℤ) := by
    by_cases hac : a ≤ c
    · simp [k, Int.toNat_of_nonneg (sub_nonneg.mpr hac)]
      omega
    · have : c - a ≤ 0 := by omega
      simp [k, Int.toNat_of_nonpos this]
      omega
  have hx : x ∈ C a := by rw [ha]; trivial
  have hm := PeriodDomainGeometryGeo_pow_maps C X hX k a x hx
  have := hC.antitone hk hm
  rw [hc] at this
  exact this

omit [Module.Finite ℚ V] in
/-- An isometry carries bilinear orthogonal complements to orthogonal complements. -/
theorem PeriodDomainGeometryGeo_map_orthogonal
    (B : LinearMap.BilinForm ℂ (ℂ ⊗[ℚ] V))
    (e : (ℂ ⊗[ℚ] V) ≃ₗ[ℂ] (ℂ ⊗[ℚ] V))
    (he : ∀ x y, B (e x) (e y) = B x y) (W : Submodule ℂ (ℂ ⊗[ℚ] V)) :
    (B.orthogonal W).map e.toLinearMap = B.orthogonal (W.map e.toLinearMap) := by
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    rw [LinearMap.BilinForm.mem_orthogonal_iff]
    rintro _ ⟨y, hy, rfl⟩
    change B (e y) (e x) = 0
    rw [he y x]
    exact (LinearMap.BilinForm.mem_orthogonal_iff.mp hx) y hy
  · intro x hx
    obtain ⟨z, rfl⟩ := e.surjective x
    refine ⟨z, ?_, rfl⟩
    change z ∈ B.orthogonal W
    rw [LinearMap.BilinForm.mem_orthogonal_iff]
    intro y hy
    change B y z = 0
    rw [← he y z]
    exact (LinearMap.BilinForm.mem_orthogonal_iff.mp hx) (e y) ⟨y, hy, rfl⟩

end HodgeLean.Foundations.Program
