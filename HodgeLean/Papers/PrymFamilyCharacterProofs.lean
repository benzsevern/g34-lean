module

public import HodgeLean.Adapters.TorusCohomology
public import HodgeLean.Foundations.ComplexFractionalAngle
public import HodgeLean.Foundations.Program.G32GroupDefs
public import HodgeLean.Foundations.Program.G32RootOfUnity
public import HodgeLean.Papers.G32MatrixAlgebra
public import HodgeLean.Papers.G32MatrixResults
public import HodgeLean.Papers.PrymFamilyInterfaces
public import HodgeLean.Papers.QS3ClassData
public import HodgeLean.Papers.WeilIsogenyInterfaces
public import HodgeLean.RealDefs.F1569

@[expose] public section



/-! # G32 Theorem A, stage 2: the Hurwitz family and its Prym factor: proofs -/

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace Set
open scoped CategoryTheory.MonObj
open HodgeLean.RealDefs HodgeLean.Foundations HodgeLean.Foundations.WeilPower
open HodgeLean.Foundations.Symplectic HodgeLean.Adapters

namespace HodgeLean.Papers

open Polynomial

local notation "C" => Polynomial.C

theorem g32h_root_ne_one {K : Type*} [Field K] [CharZero K] (w : K)
    (hw : w ^ 2 + w + 1 = 0) : w - 1 ≠ 0 := by
  intro h
  have : w = 1 := sub_eq_zero.mp h
  rw [this] at hw
  norm_num at hw

theorem g32h_r1_rank {K : Type*} [Field K] [CharZero K] (w : K)
    (hw : w ^ 2 + w + 1 = 0) : (g32R1 w - 1).rank = 1 := by
  have hn := g32h_root_ne_one w hw
  have hp : w ^ 2 = -w - 1 := by linear_combination hw
  let u : Fin 4 → K := fun i => (g32R1 w - 1) i 0
  let v : Fin 4 → K := fun j => 3 * (g32R1 w - 1) 0 j / (w - 1)
  have heq : g32R1 w - 1 = Matrix.vecMulVec u v := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [u, v, g32R1, Matrix.vecMulVec_apply] <;>
      field_simp [hn] <;> ring_nf <;> simp only [hp] <;> ring
  let f : Fin 1 → Fin 4 := fun _ => 0
  have hdet : ((g32R1 w - 1).submatrix f f).det ≠ 0 := by
    have hz : (w + 2) / 3 - 1 ≠ 0 := by
      intro h
      apply hn
      field_simp at h
      linear_combination h
    simpa [f, g32R1] using hz
  have hsub := Matrix.rank_submatrix_le (g32R1 w - 1) f f
  rw [Matrix.rank_of_det_ne_zero hdet] at hsub
  rw [heq]
  apply le_antisymm (Matrix.rank_vecMulVec_le u v)
  rw [heq] at hsub
  simpa using hsub

theorem g32h_r2_rank {K : Type*} [Field K] [CharZero K] (w : K)
    (hw : w ^ 2 + w + 1 = 0) : (g32R2 w - 1).rank = 1 := by
  have hn : w + 2 ≠ 0 := by
    intro h
    have : w = -2 := by linear_combination h
    rw [this] at hw
    norm_num at hw
  have hp : w ^ 2 = -w - 1 := by linear_combination hw
  let u : Fin 4 → K := fun i => (g32R2 w - 1) i 0
  let v : Fin 4 → K := fun j => -3 * (g32R2 w - 1) 0 j / (w + 2)
  have heq : g32R2 w - 1 = Matrix.vecMulVec u v := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [u, v, g32R2, Matrix.vecMulVec_apply] <;>
      field_simp [hn] <;> ring_nf <;> simp only [hp] <;> ring
  let f : Fin 1 → Fin 4 := fun _ => 0
  have hdet : ((g32R2 w - 1).submatrix f f).det ≠ 0 := by
    have hz : (1 - w) / 3 - 1 ≠ 0 := by
      intro h
      apply hn
      field_simp at h
      linear_combination -h
    simpa [f, g32R2] using hz
  have hsub := Matrix.rank_submatrix_le (g32R2 w - 1) f f
  rw [Matrix.rank_of_det_ne_zero hdet] at hsub
  rw [heq]
  apply le_antisymm (Matrix.rank_vecMulVec_le u v)
  rw [heq] at hsub
  simpa using hsub

theorem g32h_x_sq_rank {K : Type*} [Field K] [CharZero K] (w : K)
    (hw : w ^ 2 + w + 1 = 0) : (g32X w * g32X w - 1).rank = 2 := by
  classical
  have hp : w ^ 2 = -w - 1 := by linear_combination hw
  let B : Matrix (Fin 4) (Fin 4) K :=
    !![0, 0, 0, 0; 0, -1, w, 0; 0, -w - 1, -1, 0; 0, 0, 0, -2]
  have hB : g32X w * g32X w - 1 = B := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [B, g32X, Matrix.mul_apply, Fin.sum_univ_four] <;>
      field_simp <;> ring_nf <;> simp only [hp] <;> ring
  rw [hB]
  apply le_antisymm
  · rw [Matrix.rank_eq_finrank_span_cols]
    let s : Finset (Fin 4 → K) := {B.col 1, B.col 3}
    calc
      Module.finrank K (Submodule.span K (Set.range B.col)) ≤
          Module.finrank K (Submodule.span K (s : Set (Fin 4 → K))) := by
        apply Submodule.finrank_mono
        apply Submodule.span_le.2
        rintro x ⟨j, rfl⟩
        by_cases h0 : j = 0
        · subst j
          have hz : B.col 0 = 0 := by
            funext i
            fin_cases i <;> simp [B, Matrix.col]
          rw [hz]
          exact Submodule.zero_mem _
        by_cases h1 : j = 1
        · subst j
          exact Submodule.subset_span (by simp [s])
        by_cases h2 : j = 2
        · subst j
          have hc : B.col 2 = (-w) • B.col 1 := by
            funext i
            fin_cases i <;> simp [B, Matrix.col] <;> try ring
            linear_combination hw
          rw [hc]
          exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp [s]))
        · have h3 : j = 3 := Fin.eq_of_val_eq (by omega)
          subst j
          exact Submodule.subset_span (by simp [s])
      _ ≤ s.card := finrank_span_finset_le_card s
      _ ≤ 2 := by simpa [s] using Finset.card_le_two (a := B.col 1) (b := B.col 3)
  · let f : Fin 2 → Fin 4 := ![1, 3]
    have hdet : (B.submatrix f f).det ≠ 0 := by
      simp [B, f, Matrix.det_fin_two, Matrix.submatrix]
    have hsub := Matrix.rank_submatrix_le B f f
    rw [Matrix.rank_of_det_ne_zero hdet] at hsub
    simpa using hsub

theorem g32h_multCW_classRep_aux {K : Type*} [Field K] [CharZero K] (w : K)
    (hw : w ^ 2 + w + 1 = 0) : g32h_multCW (g32h_classRep w) = 6 := by
  simp only [g32h_multCW, Fin.sum_univ_succ]
  norm_num [g32h_classRep, g32h_r1_rank w hw, g32h_r2_rank w hw,
    g32h_x_sq_rank w hw]

theorem g32h_roots_four (a b c d : ℂ) :
    ((X - C a) * (X - C b) * (X - C c) * (X - C d)).roots = {a, b, c, d} := by
  have : (X - C a) * (X - C b) * (X - C c) * (X - C d) =
      (Multiset.map (fun x => X - C x) ({a, b, c, d} : Multiset ℂ)).prod := by
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.prod_cons,
      Multiset.map_singleton, Multiset.prod_singleton]
    ring
  rw [this, Polynomial.roots_multiset_prod_X_sub_C]

theorem g32h_r1_inv {K : Type*} [Field K] [CharZero K] (w : K) (hw : w ^ 2 + w + 1 = 0) :
    (g32R1 w)⁻¹ = (g32R1 (w ^ 2)).transpose := by
  apply Matrix.inv_eq_right_inv
  ext i j
  fin_cases i <;> fin_cases j <;> simp [g32R1, Matrix.mul_apply, Fin.sum_univ_four] <;>
    papers3b_omega_ring papers3b_omega_pow w hw

theorem g32h_r2_inv {K : Type*} [Field K] [CharZero K] (w : K) (hw : w ^ 2 + w + 1 = 0) :
    (g32R2 w)⁻¹ = (g32R2 (w ^ 2)).transpose := by
  apply Matrix.inv_eq_right_inv
  ext i j
  fin_cases i <;> fin_cases j <;> simp [g32R2, Matrix.mul_apply, Fin.sum_univ_four] <;>
    papers3b_omega_ring papers3b_omega_pow w hw

theorem g32h_sq_root {K : Type*} [Field K] (w : K) (hw : w ^ 2 + w + 1 = 0) :
    (w ^ 2) ^ 2 + w ^ 2 + 1 = 0 := by
  linear_combination (w ^ 2 - w + 1) * hw

theorem g32h_angle_neg_one : g32h_angle (-1) = 1 / 2 := by
  have hpi := Real.pi_pos
  rw [g32h_angle, Complex.arg_neg_one, (toIcoMod_eq_self _).2]
  · field_simp
  · constructor <;> linarith

theorem g32h_sqrt_three_sq : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
  norm_num

theorem g32h_angle_omega :
    g32h_angle ((-1 / 2 : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I) = 1 / 3 := by
  have hpi := Real.pi_pos
  have h : ((-1 / 2 : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I) =
      Complex.cos ((2 * Real.pi / 3 : ℝ) : ℂ) + Complex.sin ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I := by
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin,
      show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.sin_pi_sub,
      Real.cos_pi_div_three, Real.sin_pi_div_three]
    push_cast
    ring
  rw [g32h_angle, h, Complex.arg_cos_add_sin_mul_I ⟨by linarith, by linarith⟩,
    (toIcoMod_eq_self _).2]
  · field_simp
  · constructor <;> linarith

theorem g32h_angle_omega_sq :
    g32h_angle ((-1 / 2 : ℂ) - ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I) = 2 / 3 := by
  have hpi := Real.pi_pos
  have h : ((-1 / 2 : ℂ) - ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I) =
      Complex.cos ((-(2 * Real.pi / 3) : ℝ) : ℂ) +
        Complex.sin ((-(2 * Real.pi / 3) : ℝ) : ℂ) * Complex.I := by
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg,
      show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.sin_pi_sub,
      Real.cos_pi_div_three, Real.sin_pi_div_three]
    push_cast
    ring
  rw [g32h_angle, h, Complex.arg_cos_add_sin_mul_I ⟨by linarith, by linarith⟩,
    ← toIcoMod_add_right, (toIcoMod_eq_self _).2]
  · field_simp
    ring
  · constructor <;> linarith

theorem g32h_angle_add_angle_sq (w : ℂ) (hw : w ^ 2 + w + 1 = 0) :
    g32h_angle w + g32h_angle (w ^ 2) = 1 := by
  set a : ℂ := (-1 / 2 : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I
  set b : ℂ := (-1 / 2 : ℂ) - ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I
  have h3 := g32h_sqrt_three_sq
  have hab : (w - a) * (w - b) = 0 := by
    simp only [a, b]
    push_cast
    linear_combination hw - (((Real.sqrt 3 : ℝ) : ℂ) ^ 2 / 4) * Complex.I_sq + (1 / 4 : ℂ) * h3
  rcases mul_eq_zero.mp hab with h | h
  · have hw' : w = a := sub_eq_zero.mp h
    have h2 : w ^ 2 = b := by
      rw [hw']
      simp only [a, b]
      push_cast
      linear_combination (((Real.sqrt 3 : ℝ) : ℂ) ^ 2 / 4) * Complex.I_sq - (1 / 4 : ℂ) * h3
    rw [h2, hw', g32h_angle_omega, g32h_angle_omega_sq]
    norm_num
  · have hw' : w = b := sub_eq_zero.mp h
    have h2 : w ^ 2 = a := by
      rw [hw']
      simp only [a, b]
      push_cast
      linear_combination (((Real.sqrt 3 : ℝ) : ℂ) ^ 2 / 4) * Complex.I_sq - (1 / 4 : ℂ) * h3
    rw [h2, hw', g32h_angle_omega, g32h_angle_omega_sq]
    norm_num

theorem g32h_holoCW_classRep_aux (w : ℂ) (hw : w ^ 2 + w + 1 = 0) :
    g32h_holoCW (g32h_classRep w) = 3 := by
  have h1 : g32h_age (g32R1 w)⁻¹ = g32h_angle (w ^ 2) := by
    rw [g32h_age, g32h_r1_inv w hw, Matrix.charpoly_transpose,
      papers_g32_r1_charpoly (w ^ 2) (g32h_sq_root w hw),
      show (X - C (w ^ 2)) * (X - 1) ^ 3 = (X - C (w ^ 2)) * (X - C 1) * (X - C 1) * (X - C 1) by
        simp only [map_one]; ring, g32h_roots_four]
    simp [g32h_angle]
  have h2 : g32h_age (g32R2 w)⁻¹ = g32h_angle w := by
    rw [g32h_age, g32h_r2_inv w hw, Matrix.charpoly_transpose,
      papers_g32_r2_charpoly (w ^ 2) (g32h_sq_root w hw),
      show (w ^ 2) ^ 2 = w by linear_combination (w ^ 2 - w) * hw,
      show (X - C w) * (X - 1) ^ 3 = (X - C w) * (X - C 1) * (X - C 1) * (X - C 1) by
        simp only [map_one]; ring, g32h_roots_four]
    simp [g32h_angle]
  have h3 : g32h_age (g32X w * g32X w)⁻¹ = 1 := by
    have hx := papers_g32_x_sq w hw
    have hinv : (g32X w * g32X w)⁻¹ = g32X w * g32X w := by
      apply Matrix.inv_eq_right_inv
      rw [show g32X w * g32X w * (g32X w * g32X w) = g32X w ^ 4 by noncomm_ring, hx.2]
    rw [g32h_age, hinv, hx.1,
      show ((X - 1) ^ 2 * (X + 1) ^ 2 : ℂ[X]) =
        (X - C 1) * (X - C 1) * (X - C (-1)) * (X - C (-1)) by
        simp only [map_one, map_neg]; ring, g32h_roots_four]
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.sum_cons,
      Multiset.map_singleton, Multiset.sum_singleton, g32h_angle_neg_one]
    simp [g32h_angle]
    norm_num
  have hs := g32h_angle_add_angle_sq w hw
  simp only [g32h_holoCW, Fin.sum_univ_succ]
  norm_num [g32h_classRep, h1, h2, h3]
  linear_combination 6 * hs

/-- Reduce a polynomial identity in `ω` and `i` modulo `ω² + ω + 1` and `i² + 1`. -/
macro "g32h_ring " h:term : tactic =>
  `(tactic| (ring_nf; all_goals (try simp only [($h).1, ($h).2.1, ($h).2.2.1, ($h).2.2.2.1, ($h).2.2.2.2, Complex.I_sq, Complex.I_pow_four]); all_goals ring_nf; all_goals (try simp only [($h).1, ($h).2.1, ($h).2.2.1, ($h).2.2.2.1, ($h).2.2.2.2, Complex.I_sq, Complex.I_pow_four]); all_goals ring_nf))

theorem g32h_multCW_of_nielsen_aux (g : Fin 13 → Matrix (Fin 4) (Fin 4) ℂ)
    (hg : g32h_Nielsen g) : g32h_multCW g = 6 := by
  obtain ⟨⟨σ, hσ⟩, -, -⟩ := hg
  have hr : ∀ j, (g j - 1).rank = (g32h_classRep g32h_omega (σ j) - 1).rank := by
    intro j
    obtain ⟨k, -, k', -, hkk, hj⟩ := hσ j
    have hdet : k.det * k'.det = 1 := by rw [← Matrix.det_mul, hkk, Matrix.det_one]
    rw [hj, show k * g32h_classRep g32h_omega (σ j) * k' - 1 =
        k * (g32h_classRep g32h_omega (σ j) - 1) * k' by
      rw [mul_sub, sub_mul, mul_one, hkk]]
    rw [Matrix.rank_mul_eq_left_of_isUnit_det _ _ (isUnit_iff_exists_inv.mpr ⟨k.det, by rw [mul_comm]; exact hdet⟩),
      Matrix.rank_mul_eq_right_of_isUnit_det _ _ (isUnit_iff_exists_inv.mpr ⟨_, hdet⟩)]
  rw [← g32h_multCW_classRep_aux g32h_omega g32h_omega_sq_add]
  unfold g32h_multCW
  simp only [hr]
  rw [Equiv.sum_comp σ (fun j => ((g32h_classRep g32h_omega j - 1).rank : ℤ))]

theorem g32h_holoCW_of_nielsen_aux (g : Fin 13 → Matrix (Fin 4) (Fin 4) ℂ)
    (hg : g32h_Nielsen g) : g32h_holoCW g = 3 := by
  obtain ⟨⟨σ, hσ⟩, -, -⟩ := hg
  have ha : ∀ j, g32h_age (g j)⁻¹ = g32h_age (g32h_classRep g32h_omega (σ j))⁻¹ := by
    intro j
    obtain ⟨k, -, k', -, hkk, hj⟩ := hσ j
    have hkk' : k' * k = 1 := mul_eq_one_comm.mp hkk
    let u : (Matrix (Fin 4) (Fin 4) ℂ)ˣ := ⟨k, k', hkk, hkk'⟩
    have hinv : (g j)⁻¹ = (u : Matrix (Fin 4) (Fin 4) ℂ) *
        (g32h_classRep g32h_omega (σ j))⁻¹ * (u : Matrix (Fin 4) (Fin 4) ℂ)⁻¹ := by
      show (g j)⁻¹ = k * (g32h_classRep g32h_omega (σ j))⁻¹ * k⁻¹
      rw [hj, Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.inv_eq_left_inv hkk, mul_assoc]
    rw [g32h_age, g32h_age, hinv, Matrix.charpoly_units_conj]
  rw [← g32h_holoCW_classRep_aux g32h_omega g32h_omega_sq_add]
  unfold g32h_holoCW
  simp only [ha]
  rw [Equiv.sum_comp σ (fun j => g32h_age (g32h_classRep g32h_omega j)⁻¹)]

theorem g32h_fiber_polarized_aux (P : g32h_PrymFamily) :
    ∀ s, g32t_PolarizedWeil (P.fiber s) := by
  intro s
  have hm := g32h_multCW_of_nielsen_aux (P.tuple s) (P.tuple_nielsen s)
  have hdim : dim (P.fiber s).X.left = 6 := by
    have h := P.dim_eq s
    rw [hm] at h
    exact_mod_cast h
  have hp := g32h_holoCW_of_nielsen_aux (P.tuple s) (P.tuple_nielsen s)
  have hh : g32h_h10 (P.fiber s) = 3 ∧ g32h_h01 (P.fiber s) = 3 := by
    rcases P.hodge s with h | h
    · rw [hm, hp] at h
      norm_num at h ⊢
      constructor
      · exact_mod_cast h.1
      · exact_mod_cast h.2
    · rw [hm, hp] at h
      norm_num at h ⊢
      constructor
      · exact_mod_cast h.2
      · exact_mod_cast h.1
  have hweil :
      letI := (torusCohomology_cupProductOf (P.fiber s).X).finite
      (P.fiber s).W.IsWeilType :=
    (isWeilType_iff_finrank_eq _ _ _ _ (P.fiber s).W).2 (hh.1.trans hh.2.symm)
  exact ⟨hdim, hweil, P.nondegenerate s, P.rosati s, P.positive s⟩

theorem g32h_h10_eq_three_aux (P : g32h_PrymFamily) (s : P.S) :
    g32h_h10 (P.fiber s) = 3 ∧ g32h_h01 (P.fiber s) = 3 := by
  have hm := g32h_multCW_of_nielsen_aux (P.tuple s) (P.tuple_nielsen s)
  have hp := g32h_holoCW_of_nielsen_aux (P.tuple s) (P.tuple_nielsen s)
  rcases P.hodge s with h | h
  · rw [hm, hp] at h
    norm_num at h ⊢
    constructor
    · exact_mod_cast h.1
    · exact_mod_cast h.2
  · rw [hm, hp] at h
    norm_num at h ⊢
    constructor
    · exact_mod_cast h.2
    · exact_mod_cast h.1

end HodgeLean.Papers
