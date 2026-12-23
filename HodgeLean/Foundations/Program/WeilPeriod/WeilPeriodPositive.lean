module

public import HodgeLean.Foundations.Program.WeilPeriod.WeilPeriodRiemann

@[expose] public section

/-! Positivity of trace forms from their finite Gram matrices. -/
noncomputable section
open scoped TensorProduct Matrix ComplexOrder
namespace HodgeLean.Foundations.Program

/-- A positive definite Hermitian Gram matrix gives positivity on the spanned Hodge plane.
Source: the Riemann bilinear relations, Birkenhake–Lange, §2.1. -/
theorem weil_period_positive_of_gram {ι κ : Type} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ]
    (d : ι → ℤ) (f : κ → ℂ ⊗[ℤ] weil_period_Lattice ι)
    (M : Matrix κ κ ℂ) (hM : M.PosDef) (c : ℝ) (hc : 0 < c)
    (hgram : ∀ i j, Complex.I * (weil_period_E d).baseChange ℂ (f i)
      (b2_conj _ (f j)) = (c : ℂ) * M j i)
    (x : ℂ ⊗[ℤ] weil_period_Lattice ι)
    (hx : x ∈ Submodule.span ℂ (Set.range f)) (hx0 : x ≠ 0) :
    0 < (Complex.I * (weil_period_E d).baseChange ℂ x (b2_conj _ x)).re := by
  obtain ⟨g, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hx
  have hg : g ≠ 0 := by
    intro h
    apply hx0
    simp [h]
  have heq : Complex.I * (weil_period_E d).baseChange ℂ (∑ i, g i • f i)
      (b2_conj _ (∑ i, g i • f i)) = (c : ℂ) * (star g ⬝ᵥ (M *ᵥ g)) := by
    calc
      _ = ∑ i, ∑ j, g i * star (g j) *
          (Complex.I * (weil_period_E d).baseChange ℂ (f i) (b2_conj _ (f j))) := by
        simp only [map_sum, b2a_conj_smul, map_smul, LinearMap.sum_apply,
          LinearMap.smul_apply, smul_eq_mul, Finset.sum_apply, Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        simp only [starRingEnd_apply]
        ring
      _ = _ := by
        simp_rw [hgram]
        rw [Finset.sum_comm]
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Pi.star_apply]
        apply Finset.sum_congr rfl
        intro j _
        apply Finset.sum_congr rfl
        intro i _
        ring
  rw [heq]
  have hp := (Complex.pos_iff.mp (hM.dotProduct_mulVec_pos hg)).1
  simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    using mul_pos hc hp

/-- Positive definite diagonal blocks give a positive definite block matrix.
Source: the orthogonal direct sum of positive Hermitian forms. -/
theorem weil_period_positive_blocks {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ)
    (hA : A.PosDef) (hB : B.PosDef) : (Matrix.fromBlocks A 0 0 B).PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · exact Matrix.IsHermitian.fromBlocks hA.isHermitian (by simp) hB.isHermitian
  · intro g hg
    have hab : (g ∘ Sum.inl) ≠ 0 ∨ (g ∘ Sum.inr) ≠ 0 := by
      by_contra h
      push_neg at h
      apply hg
      funext i
      cases i with
      | inl j => exact congrFun h.1 j
      | inr j => exact congrFun h.2 j
    have heq : star g ⬝ᵥ ((Matrix.fromBlocks A 0 0 B) *ᵥ g) =
        star (g ∘ Sum.inl) ⬝ᵥ (A *ᵥ (g ∘ Sum.inl)) +
          star (g ∘ Sum.inr) ⬝ᵥ (B *ᵥ (g ∘ Sum.inr)) := by
      simp [Matrix.fromBlocks_mulVec, dotProduct, Fintype.sum_sum_type]
    rw [heq]
    cases hab with
    | inl ha =>
      exact add_pos_of_pos_of_nonneg (hA.dotProduct_mulVec_pos ha)
        (hB.posSemidef.dotProduct_mulVec_nonneg _)
    | inr hb =>
      exact add_pos_of_nonneg_of_pos (hA.posSemidef.dotProduct_mulVec_nonneg _)
        (hB.dotProduct_mulVec_pos hb)

#print axioms weil_period_positive_of_gram
#print axioms weil_period_positive_blocks
end HodgeLean.Foundations.Program
