module

public import HodgeLean.Papers.WeilModuliInterfaces
public import Mathlib.Analysis.Matrix.Order

@[expose] public section




/-! # G32 Theorem A, stage 1: the Weil-moduli interface: proofs -/

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace Set
open scoped CategoryTheory.MonObj Manifold ContDiff ComplexOrder Matrix MatrixOrder
  Matrix.Norms.L2Operator
open HodgeLean.RealDefs HodgeLean.Foundations HodgeLean.Foundations.WeilPower
open HodgeLean.Foundations.Symplectic HodgeLean.Adapters

namespace HodgeLean.Papers

theorem g32m_periodSet_isOpen_aux : IsOpen g32m_periodSet := by
  have hnorm (A : Matrix (Fin 3) (Fin 3) ℂ) :
      (1 - Aᴴ * A).PosDef ↔ ‖A‖ < 1 := by
    constructor
    · intro h
      have hs : IsStrictlyPositive (1 - Aᴴ * A) := h.isStrictlyPositive
      obtain ⟨r, hr, hrle⟩ : ∃ r > 0, algebraMap ℝ _ r ≤ 1 - Aᴴ * A :=
        (CFC.exists_pos_algebraMap_le_iff (1 - Aᴴ * A) hs.isSelfAdjoint).2
          (fun x hx => hs.spectrum_pos (𝕜 := ℝ) hx)
      have hsum : algebraMap ℝ _ r + Aᴴ * A ≤ 1 := by
        rwa [le_sub_iff_add_le] at hrle
      have hle : Aᴴ * A ≤ algebraMap ℝ _ (1 - r) := by
        rw [map_sub, map_one, le_sub_iff_add_le]
        simpa [add_comm] using hsum
      have hr1 : 0 ≤ 1 - r := by
        have har : 0 ≤ algebraMap ℝ (Matrix (Fin 3) (Fin 3) ℂ) (1 - r) :=
          (star_mul_self_nonneg A).trans hle
        exact (algebraMap_le_algebraMap (β := Matrix (Fin 3) (Fin 3) ℂ)).mp <| by
          simpa only [map_sub, map_one, map_zero] using har
      have hn : ‖Aᴴ * A‖ ≤ 1 - r :=
        (CStarAlgebra.norm_le_iff_le_algebraMap (Aᴴ * A) hr1
          (star_mul_self_nonneg A)).2 hle
      change ‖star A * A‖ ≤ 1 - r at hn
      rw [CStarRing.norm_star_mul_self] at hn
      nlinarith [norm_nonneg A]
    · intro h
      have hn : ‖Aᴴ * A‖ < 1 := by
        change ‖star A * A‖ < 1
        rw [CStarRing.norm_star_mul_self]
        nlinarith [norm_nonneg A]
      have hnon : 0 ≤ 1 - Aᴴ * A := sub_nonneg.mpr <|
        (CStarAlgebra.norm_le_one_iff_of_nonneg (Aᴴ * A)
          (star_mul_self_nonneg A)).mp hn.le
      exact Matrix.isStrictlyPositive_iff_posDef.mp
        ((IsUnit.one_sub_of_norm_lt_one hn).isStrictlyPositive hnon)
  rw [show g32m_periodSet = {z | ‖g32m_toMat z‖ < 1} by
    ext z
    exact hnorm (g32m_toMat z)]
  exact isOpen_lt
    (continuous_norm.comp <| continuous_matrix fun i j => continuous_apply _)
    continuous_const

theorem g32m_domain_coe_aux : (g32m_Domain : Set (Fin 9 → ℂ)) = g32m_periodSet := by
  exact g32m_periodSet_isOpen_aux.interior_eq

theorem g32m_zero_mem_aux : (0 : Fin 9 → ℂ) ∈ g32m_Domain := by
  change (0 : Fin 9 → ℂ) ∈ (g32m_Domain : Set (Fin 9 → ℂ))
  rw [g32m_domain_coe_aux]
  change (1 - (g32m_toMat 0)ᴴ * g32m_toMat 0).PosDef
  have hz : g32m_toMat (0 : Fin 9 → ℂ) = 0 := by ext; simp [g32m_toMat]
  rw [hz]
  simpa using (Matrix.PosDef.one : (1 : Matrix (Fin 3) (Fin 3) ℂ).PosDef)

end HodgeLean.Papers
