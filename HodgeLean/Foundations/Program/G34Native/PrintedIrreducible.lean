module

public import HodgeLean.Foundations.Program.G34Native.PrintedRootSpanning

@[expose] public section

/-! # Irreducibility of the actual printed reflection representation -/
set_option maxHeartbeats 400000
noncomputable section
open HodgeLean.Papers
open scoped ComplexOrder
namespace HodgeLean.Foundations.Program.G34Native

/-- The printed matrix action on the specified six-dimensional complex vector space.
Source: G34 v1.5, Appendix A. -/
def printedRepresentation : Representation ℂ PrintedReflectionGroup (Fin 6 → ℂ) :=
  Matrix.toLinAlgEquiv'.toMonoidHom.comp printedMatrix

/-- The action remains the actual matrix multiplication.
Source: the definition `printedRepresentation`. -/
theorem printedRepresentation_apply (g : PrintedReflectionGroup) (x : Fin 6 → ℂ) :
    printedRepresentation g x = (printedMatrix g).mulVec x := rfl

/-- Subtracting a reflection extracts the component along its printed root.
Source: G34 v1.5, Appendix A, the reflection formula. -/
theorem printedRepresentation_difference (i : Fin 10) (x : Fin 6 → ℂ) :
    x - printedRepresentation (printedGenerator i) x =
      ((2 / g34h_rootNorm skelg34_omega i) *
        (∑ k, g34h_root (-1 - skelg34_omega) i k * x k)) •
          g34h_root skelg34_omega i := by
  rw [printedRepresentation_apply, printedGenerator_matrix, g34h_refl,
    Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
    Matrix.vecMulVec_mulVec]
  funext k
  simp only [sub_sub_cancel, Pi.smul_apply, op_smul_eq_smul, smul_eq_mul, dotProduct]
  ring

/-- The printed root norms are nonzero.
Source: G34 v1.5, Appendix A; `g34h_rootNorm_eq_aux`. -/
theorem printedRootNorm_nonzero (i : Fin 10) : g34h_rootNorm skelg34_omega i ≠ 0 := by
  rw [g34h_rootNorm_eq_aux _ g34h_omega_sq_add]
  fin_cases i <;> norm_num

/-- A stable subspace containing a vector with nonzero root pairing contains that root.
Source: the rank-one reflection formula in G34 v1.5, Appendix A. -/
theorem printedRoot_mem_of_pairing (W : Subrepresentation printedRepresentation)
    (i : Fin 10) {x : Fin 6 → ℂ} (hx : x ∈ W.toSubmodule)
    (hp : (∑ k, g34h_root (-1 - skelg34_omega) i k * x k) ≠ 0) :
    g34h_root skelg34_omega i ∈ W.toSubmodule := by
  have hc : (2 / g34h_rootNorm skelg34_omega i) *
      (∑ k, g34h_root (-1 - skelg34_omega) i k * x k) ≠ 0 :=
    mul_ne_zero (div_ne_zero (by norm_num) (printedRootNorm_nonzero i)) hp
  have hm := W.toSubmodule.sub_mem hx (W.apply_mem_toSubmodule (printedGenerator i) hx)
  rw [printedRepresentation_difference] at hm
  have := W.toSubmodule.smul_mem
    (((2 / g34h_rootNorm skelg34_omega i) *
      (∑ k, g34h_root (-1 - skelg34_omega) i k * x k))⁻¹) hm
  simpa only [smul_smul, inv_mul_cancel₀ hc, one_smul] using this

/-- Containing any one printed root forces a stable subspace to contain all ten roots.
Source: `printedRootPair_nonzero` and the rank-one reflection formula. -/
theorem printedRoot_mem_all (W : Subrepresentation printedRepresentation)
    (i : Fin 10) (hi : g34h_root skelg34_omega i ∈ W.toSubmodule) :
    ∀ j, g34h_root skelg34_omega j ∈ W.toSubmodule := by
  have h0 := printedRoot_mem_of_pairing W 0 hi (printedRootPair_nonzero i).1
  intro j
  exact printedRoot_mem_of_pairing W j h0 (printedRootPair_nonzero j).2

/-- The conjugated root is the pointwise complex conjugate of the printed root.
Source: G34 v1.5, Appendix A, ω̄ = -1 - ω. -/
theorem printedRoot_conjugate (i : Fin 10) :
    star (g34h_root skelg34_omega i) = g34h_root (-1 - skelg34_omega) i := by
  have hw : star skelg34_omega = -1 - skelg34_omega := by
    change starRingEnd ℂ skelg34_omega = _
    simp [skelg34_omega, map_div₀]
    rw [map_ofNat]
    ring
  funext k
  fin_cases i <;> fin_cases k <;> simp [g34h_root, hw]

/-- A vector annihilated by all ten root pairings is zero.
Source: `printedRoot_expansion` and positive definiteness of the standard Hermitian form. -/
theorem printedRoot_pairings_separate (x : Fin 6 → ℂ)
    (hx : ∀ i, (∑ k, g34h_root (-1 - skelg34_omega) i k * x k) = 0) : x = 0 := by
  have hd : ∀ i, star x ⬝ᵥ g34h_root skelg34_omega i = 0 := by
    intro i
    rw [Matrix.star_dotProduct, printedRoot_conjugate]
    change star (∑ k, g34h_root (-1 - skelg34_omega) i k * x k) = 0
    rw [hx, star_zero]
  apply dotProduct_star_self_eq_zero.mp
  conv_lhs => rhs; rw [printedRoot_expansion x]
  simp only [dotProduct_add, dotProduct_smul, hd, smul_zero, add_zero]

/-- The actual six-dimensional printed matrix representation is irreducible.
Source: G34 v1.5, Appendix A; the spanning and pairing certificates above. -/
theorem printedRepresentation_irreducible : printedRepresentation.IsIrreducible := by
  refine { exists_pair_ne := ⟨⊥, ⊤, ?_⟩, eq_bot_or_eq_top := fun W ↦ ?_ }
  · intro h
    have hm : (fun _ : Fin 6 ↦ (1 : ℂ)) ∈
        (⊥ : Subrepresentation printedRepresentation).toSubmodule := by
      rw [h]
      trivial
    have hz := (Submodule.mem_bot ℂ).mp hm
    have := congrFun hz 0
    norm_num at this
  · by_cases hW : ∀ i, g34h_root skelg34_omega i ∉ W.toSubmodule
    · left
      apply Subrepresentation.ext
      apply (Submodule.eq_bot_iff _).mpr
      intro x hx
      apply printedRoot_pairings_separate
      intro i
      by_contra hn
      exact hW i (printedRoot_mem_of_pairing W i hx hn)
    · push Not at hW
      obtain ⟨i, hi⟩ := hW
      have hall := printedRoot_mem_all W i hi
      right
      apply Subrepresentation.ext
      apply eq_top_iff.mpr
      intro x _
      rw [printedRoot_expansion x]
      exact W.toSubmodule.add_mem
        (W.toSubmodule.add_mem
          (W.toSubmodule.add_mem
            (W.toSubmodule.add_mem
              (W.toSubmodule.add_mem (W.toSubmodule.smul_mem _ (hall 0))
                (W.toSubmodule.smul_mem _ (hall 1)))
              (W.toSubmodule.smul_mem _ (hall 2)))
            (W.toSubmodule.smul_mem _ (hall 6)))
          (W.toSubmodule.smul_mem _ (hall 8)))
        (W.toSubmodule.smul_mem _ (hall 9))

#print axioms printedRepresentation_irreducible
end HodgeLean.Foundations.Program.G34Native
