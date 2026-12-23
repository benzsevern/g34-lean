module

public import HodgeLean.Foundations.Program.ThetaFrameRankUpperDefs
public import HodgeLean.Foundations.Program.ThetaFrameClassical
public import HodgeLean.Foundations.Program.ThetaFrameFourierTranslate

/-! # Proofs for the upper bound on theta sections from a symplectic frame -/

@[expose] public noncomputable section

open scoped TensorProduct

namespace HodgeLean.Foundations.Program.ThetaFrameRankUpperProofs

/-- Statement: translating a `ℤ^ι`-periodic entire function by any complex vector `v`
multiplies its `n`-th Fourier coefficient by `exp (2πi n·v)`. -/
theorem torusFourierCoeff_translate_aux {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : (ι → ℂ) → ℂ) (hg : Differentiable ℂ g) (hper : ∀ j w, g (w + Pi.single j 1) = g w)
    (v : ι → ℂ) (n : ι → ℤ) :
    torusFourierCoeff (fun w ↦ g (w + v)) n =
      Complex.exp (2 * Real.pi * Complex.I * ∑ i, (n i : ℂ) * v i) * torusFourierCoeff g n :=
  torusFourierCoeff_translate_of_periodic g hg hper v n

/-- Statement: a `ℤ^ι`-periodic entire function whose Fourier coefficients all vanish is
zero. -/
theorem torusFourierCoeff_eq_zero_aux {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : (ι → ℂ) → ℂ) (hg : Differentiable ℂ g) (hper : ∀ j w, g (w + Pi.single j 1) = g w)
    (h0 : ∀ n, torusFourierCoeff g n = 0) : g = 0 :=
  torusFourierCoeff_eq_zero_of_periodic g hg hper h0

/-- The Fourier coefficients of a continuous function are integrable data: the integrand is
integrable on the unit cube.
Source: elementary (continuous functions on a compact set). -/
theorem integrableOn_coeff {ι : Type*} [Fintype ι] (g : (ι → ℂ) → ℂ) (hg : Continuous g)
    (n : ι → ℤ) :
    MeasureTheory.IntegrableOn (fun x : ι → ℝ ↦ g (fun i ↦ (x i : ℂ)) *
      Complex.exp (-(2 * Real.pi * Complex.I * ∑ i, (n i : ℂ) * (x i : ℂ))))
      (Set.Icc (0 : ι → ℝ) 1) := by
  have h1 : Continuous fun x : ι → ℝ ↦ g (fun i ↦ (x i : ℂ)) :=
    hg.comp (continuous_pi fun i ↦ Complex.continuous_ofReal.comp (continuous_apply i))
  have h2 : Continuous fun x : ι → ℝ ↦
      Complex.exp (-(2 * Real.pi * Complex.I * ∑ i, (n i : ℂ) * (x i : ℂ))) := by
    fun_prop
  exact (h1.mul h2).continuousOn.integrableOn_compact isCompact_Icc

/-- Fourier coefficients are additive on continuous functions.
Source: elementary. -/
theorem coeff_add {ι : Type*} [Fintype ι] (g h : (ι → ℂ) → ℂ) (hg : Continuous g)
    (hh : Continuous h) (n : ι → ℤ) :
    torusFourierCoeff (g + h) n = torusFourierCoeff g n + torusFourierCoeff h n := by
  unfold torusFourierCoeff
  rw [← MeasureTheory.integral_add (integrableOn_coeff g hg n) (integrableOn_coeff h hh n)]
  congr 1
  funext x
  simp only [Pi.add_apply]
  ring

/-- Fourier coefficients are homogeneous.
Source: elementary. -/
theorem coeff_smul {ι : Type*} [Fintype ι] (c : ℂ) (g : (ι → ℂ) → ℂ) (n : ι → ℤ) :
    torusFourierCoeff (c • g) n = c * torusFourierCoeff g n := by
  unfold torusFourierCoeff
  rw [← MeasureTheory.integral_const_mul]
  congr 1
  funext x
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

/-- Multiplying by a character `exp (2πi m·w)` shifts the Fourier coefficients by `m`.
Source: elementary. -/
theorem coeff_mul_exp {ι : Type*} [Fintype ι] (g : (ι → ℂ) → ℂ) (c : ℂ) (m n : ι → ℤ) :
    torusFourierCoeff (fun w ↦ c * Complex.exp (2 * Real.pi * Complex.I *
      ∑ i, (m i : ℂ) * w i) * g w) n = c * torusFourierCoeff g (n - m) := by
  unfold torusFourierCoeff
  rw [← MeasureTheory.integral_const_mul]
  congr 1
  funext x
  have hexp : Complex.exp (-(2 * Real.pi * Complex.I *
      ∑ i, (((n - m) i : ℤ) : ℂ) * (x i : ℂ))) =
      Complex.exp (2 * Real.pi * Complex.I * ∑ i, (m i : ℂ) * (x i : ℂ)) *
        Complex.exp (-(2 * Real.pi * Complex.I * ∑ i, (n i : ℂ) * (x i : ℂ))) := by
    rw [← Complex.exp_add]
    congr 1
    simp only [Pi.sub_apply, Int.cast_sub, sub_mul, Finset.sum_sub_distrib]
    ring
  rw [hexp]
  ring

/-- The character of a level-`N` quasi-period as a coefficient shift.
Source: elementary. -/
theorem sum_single_mul {ι : Type*} [Fintype ι] [DecidableEq ι] (j : ι) (a : ℤ) (w : ι → ℂ) :
    ∑ i, ((Pi.single j a : ι → ℤ) i : ℂ) * w i = a * w j := by
  rw [Finset.sum_eq_single j]
  · simp only [Pi.single_eq_same]
  · intro i _ hij
    simp only [Pi.single_eq_of_ne hij, Int.cast_zero, zero_mul]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

/-- The Fourier coefficients `a` of a classical theta function satisfy
`exp (2πi n·τ j) · a n = C j · a (n - N j e_j)`.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), §3.2, proof of
Thm. 3.2.7, citation not checked against the text. -/
theorem coeff_recursion {ι : Type*} [Fintype ι] [DecidableEq ι] (τ : ι → ι → ℂ) (N : ι → ℤ)
    (C : ι → ℂ) (g : (ι → ℂ) → ℂ) (hg : g ∈ classicalThetaSpace τ N C) (j : ι) (n : ι → ℤ) :
    Complex.exp (2 * Real.pi * Complex.I * ∑ i, (n i : ℂ) * τ j i) * torusFourierCoeff g n =
      C j * torusFourierCoeff g (n - Pi.single j (N j)) := by
  rw [← torusFourierCoeff_translate_aux g hg.1 hg.2.1 (τ j) n, ← coeff_mul_exp]
  congr 1
  funext w
  rw [hg.2.2 j w, sum_single_mul, mul_assoc (2 * (Real.pi : ℂ) * Complex.I)]

/-- Every integer vector is a residue vector plus a combination of the `N j e_j`.
Source: elementary (Euclidean division). -/
theorem residue_decomp {ι : Type*} [Fintype ι] [DecidableEq ι] (N : ι → ℤ) (n : ι → ℤ) :
    n = (fun j ↦ n j % N j) + ∑ j, (n j / N j) • (Pi.single j (N j) : ι → ℤ) := by
  funext i
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single i]
  · rw [Pi.single_eq_same, Int.emod_def]
    ring
  · intro j _ hji
    rw [Pi.single_eq_of_ne' hji, mul_zero]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- Statement: classical theta functions of level `N` (all `N j ≠ 0`) are determined by their
Fourier coefficients on the residues `∏ j, Fin |N j|`. -/
theorem classicalThetaSpace_coeff_injective_aux {ι : Type*} [Fintype ι] [DecidableEq ι]
    (τ : ι → ι → ℂ) (N : ι → ℤ) (C : ι → ℂ) (hN : ∀ j, N j ≠ 0) :
    ∃ L : classicalThetaSpace τ N C →ₗ[ℂ] (((j : ι) → Fin (N j).natAbs) → ℂ),
      Function.Injective L := by
  classical
  let L : classicalThetaSpace τ N C →ₗ[ℂ] (((j : ι) → Fin (N j).natAbs) → ℂ) :=
    { toFun := fun g r ↦ torusFourierCoeff g.val (fun j ↦ ((r j : ℕ) : ℤ))
      map_add' := fun g h ↦ by
        funext r
        exact coeff_add g.val h.val g.property.1.continuous h.property.1.continuous _
      map_smul' := fun c g ↦ by
        funext r
        exact coeff_smul c g.val _ }
  refine ⟨L, ?_⟩
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro g hg
  have hres : ∀ r : (j : ι) → Fin (N j).natAbs,
      torusFourierCoeff g.val (fun j ↦ ((r j : ℕ) : ℤ)) = 0 := fun r ↦ congrFun hg r
  have hrec := coeff_recursion τ N C g.val g.property
  have hall : ∀ n, torusFourierCoeff g.val n = 0 := by
    by_cases hC : ∃ j, C j = 0
    · obtain ⟨j, hj⟩ := hC
      intro n
      have h := hrec j n
      rw [hj, zero_mul] at h
      exact (mul_eq_zero.mp h).resolve_left (Complex.exp_ne_zero _)
    · simp only [not_exists] at hC
      let A : Set (ι → ℤ) := {n | torusFourierCoeff g.val n = 0}
      have hp : ∀ j, ∀ n ∈ A, n + Pi.single j (N j) ∈ A := by
        intro j n hn
        have h := hrec j (n + Pi.single j (N j))
        rw [add_sub_cancel_right] at h
        change torusFourierCoeff g.val n = 0 at hn
        rw [hn, mul_zero] at h
        exact (mul_eq_zero.mp h).resolve_left (Complex.exp_ne_zero _)
      have hm : ∀ j, ∀ n ∈ A, n - Pi.single j (N j) ∈ A := by
        intro j n hn
        have h := hrec j n
        change torusFourierCoeff g.val n = 0 at hn
        rw [hn, mul_zero] at h
        exact (mul_eq_zero.mp h.symm).resolve_left (hC j)
      intro n
      rw [residue_decomp N n]
      refine ThetaFrameFourierUniqueness.stable_sum A (fun j ↦ Pi.single j (N j)) hp hm
        (fun j ↦ n j / N j) _ ?_
      have hlt : ∀ j, (n j % N j).toNat < (N j).natAbs := by
        intro j
        have h1 := Int.emod_nonneg (n j) (hN j)
        have h2 := Int.emod_lt (n j) (hN j)
        omega
      have := hres (fun j ↦ ⟨(n j % N j).toNat, hlt j⟩)
      change torusFourierCoeff g.val (fun j ↦ n j % N j) = 0
      convert this using 2
      funext j
      exact (Int.toNat_of_nonneg (Int.emod_nonneg (n j) (hN j))).symm
  apply Subtype.ext
  exact torusFourierCoeff_eq_zero_aux g.val g.property.1 g.property.2.1 hall

/-- Statement: the `k`-th power theta sections of a Riemann form with a symplectic frame of
type `D` embed linearly into the classical theta functions of level `k D`. -/
theorem b5_sections_classicalTheta_aux {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Λ : Type*) [AddCommGroup Λ] [Module.Finite ℤ Λ] [Module.Free ℤ Λ]
    (F : Submodule ℂ (ℂ ⊗[ℤ] Λ)) (hF : b2_IsWeightOne Λ F)
    (Q : LinearMap.BilinForm ℤ Λ) (hQ : b2_IsRiemannForm Λ F Q)
    (b : Module.Basis (ι × Fin 2) ℤ Λ) (D : ι → ℤ)
    (hb₀ : ∀ l j, Q l (b (j, 0)) = -(D j * b.repr l (j, 1)))
    (hb₁ : ∀ l j, Q l (b (j, 1)) = D j * b.repr l (j, 0))
    (k : ℕ) (hk : 0 < k) (hD : ∀ j, D j ≠ 0) :
    ∃ (τ : ι → ι → ℂ) (C : ι → ℂ)
      (L : b5_sections Λ F hF Q k →ₗ[ℂ] classicalThetaSpace τ (fun j ↦ (k : ℤ) * D j) C),
      Function.Injective L := by
  clear hb₀ hk hD
  exact b5_sections_classicalTheta_of_frame Λ F hF Q hQ b D hb₁ k

/-- Proofs for the upper bound on the dimension of the `k`-th power theta sections of a
Riemann form with a symplectic frame of type `D`. -/
theorem b5_sections_finrank_le_of_frame_aux {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Λ : Type*) [AddCommGroup Λ] [Module.Finite ℤ Λ] [Module.Free ℤ Λ]
    (F : Submodule ℂ (ℂ ⊗[ℤ] Λ)) (hF : b2_IsWeightOne Λ F)
    (Q : LinearMap.BilinForm ℤ Λ) (hQ : b2_IsRiemannForm Λ F Q)
    (b : Module.Basis (ι × Fin 2) ℤ Λ) (D : ι → ℤ)
    (hb₀ : ∀ l j, Q l (b (j, 0)) = -(D j * b.repr l (j, 1)))
    (hb₁ : ∀ l j, Q l (b (j, 1)) = D j * b.repr l (j, 0))
    (k : ℕ) (hk : 0 < k) :
    Module.finrank ℂ (b5_sections Λ F hF Q k) ≤ k ^ Fintype.card ι * ∏ i, (D i).natAbs := by
  classical
  have hD : ∀ j, D j ≠ 0 := b5_frame_divisor_ne_zero Λ F hF Q hQ b D hb₀
  have hN : ∀ j, (k : ℤ) * D j ≠ 0 := fun j ↦ mul_ne_zero (by exact_mod_cast hk.ne') (hD j)
  obtain ⟨τ, C, L, hL⟩ := b5_sections_classicalTheta_aux Λ F hF Q hQ b D hb₀ hb₁ k hk hD
  obtain ⟨L', hL'⟩ := classicalThetaSpace_coeff_injective_aux τ (fun j ↦ (k : ℤ) * D j) C hN
  have : Module.Finite ℂ (classicalThetaSpace τ (fun j ↦ (k : ℤ) * D j) C) :=
    Module.Finite.of_injective L' hL'
  calc Module.finrank ℂ (b5_sections Λ F hF Q k)
      ≤ Module.finrank ℂ (classicalThetaSpace τ (fun j ↦ (k : ℤ) * D j) C) :=
        LinearMap.finrank_le_finrank_of_injective hL
    _ ≤ Module.finrank ℂ (((j : ι) → Fin ((k : ℤ) * D j).natAbs) → ℂ) :=
        LinearMap.finrank_le_finrank_of_injective hL'
    _ = k ^ Fintype.card ι * ∏ i, (D i).natAbs := by
        rw [Module.finrank_fintype_fun_eq_card, Fintype.card_pi]
        simp only [Fintype.card_fin, Int.natAbs_mul, Int.natAbs_natCast]
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]

end HodgeLean.Foundations.Program.ThetaFrameRankUpperProofs
