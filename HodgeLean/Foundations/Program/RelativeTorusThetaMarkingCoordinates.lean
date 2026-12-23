module

public import HodgeLean.Foundations.Program.RelativeTorusThetaDefs

@[expose] public section

noncomputable section

open scoped BigOperators TensorProduct

namespace HodgeLean.Foundations.Program.RelativeTorusThetaMarkingCoordinates

set_option maxHeartbeats 400000 in
/-- Extend an integral marking to complex coordinates and evaluate the alternating
pairing and conjugation in its complexified basis.
Source: Birkenhake–Lange, Complex Abelian Varieties, 2nd ed., §4.1. -/
theorem theta_marking_coordinates {g : ℕ} {Λ : Type*} [AddCommGroup Λ]
    (degree : Fin g → ℕ) (Q₀ : LinearMap.BilinForm ℤ Λ)
    (marking : ((Fin g → ℤ) × (Fin g → ℤ)) ≃ₗ[ℤ] Λ)
    (hpair : ∀ m n m' n',
      Q₀ (marking (m, n)) (marking (m', n')) =
        ∑ i, (degree i : ℤ) * (m i * n' i - n i * m' i)) :
    ∃ S : ((Fin g → ℂ) × (Fin g → ℂ)) ≃ₗ[ℂ] (ℂ ⊗[ℤ] Λ),
      (∀ x y, S (x, y) =
        (∑ i, x i • b2_incl Λ (marking (Pi.single i 1, 0))) +
          ∑ i, y i • b2_incl Λ (marking (0, Pi.single i 1))) ∧
      (∀ x y, b2_conj Λ (S (x, y)) =
        S (fun i ↦ starRingEnd ℂ (x i), fun i ↦ starRingEnd ℂ (y i))) ∧
      (∀ x y x' y', Q₀.baseChange ℂ (S (x, y)) (S (x', y')) =
        ∑ i, ((degree i : ℂ) * x i * y' i - y i * ((degree i : ℂ) * x' i))) := by
  classical
  let d (i : Fin g) : ℂ := degree i
  let V := ℂ ⊗[ℤ] Λ
  let U₀ := Fin g → ℂ
  let eℤ := LinearEquiv.sumPiEquivProdPi ℤ (Fin g) (Fin g) (fun _ ↦ ℤ)
  let eℂ := LinearEquiv.sumPiEquivProdPi ℂ (Fin g) (Fin g) (fun _ ↦ ℂ)
  let basis := (Pi.basisFun ℤ (Fin g ⊕ Fin g)).map (eℤ.trans (marking))
  let basisC : Module.Basis (Fin g ⊕ Fin g) ℂ (ℂ ⊗[ℤ] Λ) := basis.baseChange ℂ
  let S : (U₀ × U₀) ≃ₗ[ℂ] V := eℂ.symm.trans basisC.equivFun.symm
  let a (i : Fin g) : Λ := marking (Pi.single i 1, 0)
  let c (i : Fin g) : Λ := marking (0, Pi.single i 1)
  let A (x : U₀) : V := ∑ i, x i • b2_incl Λ (a i)
  let C (y : U₀) : V := ∑ i, y i • b2_incl Λ (c i)
  have hba (i : Fin g) : basis (.inl i) = a i := by
    apply congrArg marking
    ext j <;> simp [basis, eℤ, a, Pi.basisFun_apply, Pi.single_apply]
  have hbc (i : Fin g) : basis (.inr i) = c i := by
    apply congrArg marking
    ext j <;> simp [basis, eℤ, c, Pi.basisFun_apply, Pi.single_apply]
  have hS (x y : U₀) : S (x, y) = A x + C y := by
    simp only [S, LinearEquiv.trans_apply, Module.Basis.equivFun_symm_apply,
      Fintype.sum_sum_type, basisC, Module.Basis.baseChange_apply, hba, hbc]
    rfl
  have hconj (x y : U₀) :
      b2_conj Λ (S (x, y)) = S (fun i ↦ starRingEnd ℂ (x i), fun i ↦ starRingEnd ℂ (y i)) := by
    rw [hS, hS]
    have hIncl (l : Λ) : b2_conj Λ (b2_incl Λ l) = b2_incl Λ l := b2a_conj_incl l
    simp only [A, C, map_add, map_sum, b2a_conj_smul, hIncl]
  have haa (i j : Fin g) : Q₀ (a i) (a j) = 0 := by
    simp only [a, hpair, Pi.zero_apply, mul_zero, zero_mul, sub_zero, Finset.sum_const_zero]
  have hcc (i j : Fin g) : Q₀ (c i) (c j) = 0 := by
    simp only [c, hpair, Pi.zero_apply, mul_zero, zero_mul, sub_zero, Finset.sum_const_zero]
  have hac (i j : Fin g) : Q₀ (a i) (c j) = if i = j then (degree i : ℤ) else 0 := by
    by_cases h : i = j
    · subst j
      simp [a, c, hpair, Pi.single_apply, Finset.sum_ite_eq']
    · rw [if_neg h]
      simp only [a, c, hpair, Pi.zero_apply, zero_mul, sub_zero]
      apply Finset.sum_eq_zero
      intro k _
      by_cases hk : k = i
      · subst k
        rw [Pi.single_eq_of_ne h, mul_zero, mul_zero]
      · rw [Pi.single_eq_of_ne hk, zero_mul, mul_zero]
  have halt (x : Λ) : Q₀ x x = 0 := by
    obtain ⟨⟨m, n⟩, rfl⟩ := (marking).surjective x
    simp only [hpair, mul_comm (m _), sub_self, mul_zero, Finset.sum_const_zero]
  have hca (i j : Fin g) : Q₀ (c i) (a j) = -(if j = i then (degree j : ℤ) else 0) := by
    rw [← hac j i]
    have hh := halt (a j + c i)
    simp only [map_add, LinearMap.add_apply, halt, zero_add, add_zero] at hh
    omega
  have hca' (i j : Fin g) : Q₀ (c i) (a j) = if j = i then -(degree j : ℤ) else 0 := by
    rw [hca]
    split <;> simp only [neg_zero]
  let q := Q₀.baseChange ℂ
  have hqIncl (v w : Λ) :
      q (b2_incl Λ v) (b2_incl Λ w) = (Q₀ v w : ℂ) := by
    change Q₀.baseChange ℂ ((1 : ℂ) ⊗ₜ[ℤ] v) ((1 : ℂ) ⊗ₜ[ℤ] w) = _
    rw [LinearMap.BilinForm.baseChange_tmul, mul_one, ← Int.cast_smul_eq_zsmul ℂ, smul_eq_mul,
      mul_one]
  have expand (e f : Fin g → Λ) (x y : U₀) :
      q (∑ i, x i • b2_incl Λ (e i)) (∑ j, y j • b2_incl Λ (f j)) =
        ∑ i, ∑ j, x i * (y j * (Q₀ (e i) (f j) : ℂ)) := by
    rw [congrArg (fun T : (ℂ ⊗[ℤ] Λ) →ₗ[ℂ] ℂ ↦
      T (∑ j, y j • b2_incl Λ (f j))) (map_sum q _ _), LinearMap.sum_apply]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul, map_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_smul, smul_eq_mul, hqIncl]
  have hAA (x x' : U₀) : q (A x) (A x') = 0 := by
    simp only [A, expand, haa, Int.cast_zero, mul_zero, Finset.sum_const_zero]
  have hCC (y y' : U₀) : q (C y) (C y') = 0 := by
    simp only [C, expand, hcc, Int.cast_zero, mul_zero, Finset.sum_const_zero]
  have hAC (x y' : U₀) : q (A x) (C y') = ∑ i, d i * x i * y' i := by
    rw [show q (A x) (C y') = _ from expand a c x y']
    apply Finset.sum_congr rfl
    intro i _
    simp only [hac, Int.cast_ite, Int.cast_natCast, Int.cast_zero, mul_ite, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    ring
  have hCA (y x' : U₀) : q (C y) (A x') = -(∑ i, y i * (d i * x' i)) := by
    rw [show q (C y) (A x') = _ from expand c a y x', ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [hca', Int.cast_ite, Int.cast_neg, Int.cast_natCast, Int.cast_zero, mul_ite,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    ring
  have hq (x y x' y' : U₀) : q (S (x, y)) (S (x', y')) =
      ∑ i, (d i * x i * y' i - y i * (d i * x' i)) := by
    rw [hS, hS, Finset.sum_sub_distrib]
    simp only [map_add, LinearMap.add_apply, hAA, hCC, hAC, hCA, zero_add, add_zero]
    ring
  exact ⟨S, hS, hconj, hq⟩

#print axioms theta_marking_coordinates

end HodgeLean.Foundations.Program.RelativeTorusThetaMarkingCoordinates
