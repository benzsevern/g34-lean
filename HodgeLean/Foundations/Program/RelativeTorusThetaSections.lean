module

public import HodgeLean.Foundations.Program.RelativeTorusThetaSectionsProofs
import HodgeLean.Foundations.Program.TorusAlgebraizationB51Basic

/-! # Relative theta sections

Implication from normalized period data to fibre polarizations and from normalized factors to Fourier spanning.
The local coordinate construction is the consumer.
-/

@[expose] public section

noncomputable section

open Manifold
open scoped BigOperators ContDiff TensorProduct Topology

namespace HodgeLean.Foundations.Program

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {B : Type} [TopologicalSpace B] [ChartedSpace E B]

namespace RelativeTorusThetaSections

/-- Translate and change the trivialization of the Appell–Humbert cube.
Source: Birkenhake–Lange, Complex Abelian Varieties, 2nd ed., Theorem 2.2.3 and §3.1. -/
theorem appell_humbert_normalized
    {g : ℕ} (L : b2_LatticeLocalSystem B) (F : ∀ b, Submodule ℂ (L.cFiber b))
    (Q : ∀ b, LinearMap.BilinForm ℤ (L.fiber b)) {U : TopologicalSpace.Opens B}
    (P : b2_NormalizedThetaPeriods (E := E) L F Q g U) (b : U)
    (hw : b2_IsWeightOne (L.fiber b) (F b))
    (hq : b2_IsRiemannForm (L.fiber b) (F b) (Q b)) :
    let e := (P.coord b).symm.trans (b2_coord ((L.cFiber b) ⧸ F b))
    ∃ (translation : Fin g → ℂ) (multiplier : (Fin g → ℂ) → ℂ),
      Differentiable ℂ multiplier ∧ (∀ z, multiplier z ≠ 0) ∧
      ∀ s : b5_sections (L.fiber b) (F b) hw (Q b) 3,
        IsNormalizedThetaSection (P.degree) (P.omega b)
          (fun z ↦ s.val (e (z + translation)) / multiplier z) :=
  appell_humbert_normalized_aux L F Q P b hw hq

example
    {g : ℕ} (L : b2_LatticeLocalSystem B) (F : ∀ b, Submodule ℂ (L.cFiber b))
    (Q : ∀ b, LinearMap.BilinForm ℤ (L.fiber b)) {U : TopologicalSpace.Opens B}
    (P : b2_NormalizedThetaPeriods (E := E) L F Q g U) (b : U)
    (hw : b2_IsWeightOne (L.fiber b) (F b))
    (hq : b2_IsRiemannForm (L.fiber b) (F b) (Q b)) :
    let e := (P.coord b).symm.trans (b2_coord ((L.cFiber b) ⧸ F b))
    ∃ (translation : Fin g → ℂ) (multiplier : (Fin g → ℂ) → ℂ),
      Differentiable ℂ multiplier ∧ (∀ z, multiplier z ≠ 0) ∧
      ∀ s : b5_sections (L.fiber b) (F b) hw (Q b) 3,
        IsNormalizedThetaSection (P.degree) (P.omega b)
          (fun z ↦ s.val (e (z + translation)) / multiplier z) :=
  appell_humbert_normalized L F Q P b hw hq

/-- Expand a section with normalized cubed factors by its residue-class coefficients.
Source: Birkenhake–Lange, Complex Abelian Varieties, 2nd ed., Ch. 3. -/
theorem normalized_theta_fourier_span
    {g : ℕ} (d : Fin g → ℕ) (hd : ∀ i, 0 < d i)
    (Ω : Matrix (Fin g) (Fin g) ℂ)
    (hsymm : ∀ i j, Ω i j = Ω j i)
    (hpos : ∀ x : Fin g → ℝ, x ≠ 0 → 0 < ∑ i, ∑ j, x i * (Ω i j).im * x j)
    (f : (Fin g → ℂ) → ℂ) (hf : IsNormalizedThetaSection d Ω f) :
    ∃ coeff : (∀ i, Fin (3 * d i)) → ℂ,
      ∀ z, f z = ∑ a, coeff a * b2_levelThreeTheta d Ω z a :=
  normalized_theta_fourier_span_aux d hd Ω hsymm hpos f hf

example
    {g : ℕ} (d : Fin g → ℕ) (hd : ∀ i, 0 < d i)
    (Ω : Matrix (Fin g) (Fin g) ℂ)
    (hsymm : ∀ i j, Ω i j = Ω j i)
    (hpos : ∀ x : Fin g → ℝ, x ≠ 0 → 0 < ∑ i, ∑ j, x i * (Ω i j).im * x j)
    (f : (Fin g → ℂ) → ℂ) (hf : IsNormalizedThetaSection d Ω f) :
    ∃ coeff : (∀ i, Fin (3 * d i)) → ℂ,
      ∀ z, f z = ∑ a, coeff a * b2_levelThreeTheta d Ω z a :=
  normalized_theta_fourier_span d hd Ω hsymm hpos f hf

/-- Recover the fibre Hodge decomposition and the Riemann form from normalized periods.
Source: Birkenhake–Lange, Complex Abelian Varieties, 2nd ed., §4.2. -/
theorem normalized_periods_riemann_form
    {g : ℕ} (L : b2_LatticeLocalSystem B) (F : ∀ b, Submodule ℂ (L.cFiber b))
    (Q : ∀ b, LinearMap.BilinForm ℤ (L.fiber b)) {U : TopologicalSpace.Opens B}
    (P : b2_NormalizedThetaPeriods (E := E) L F Q g U) (b : U) :
    b2_IsWeightOne (L.fiber b) (F b) ∧ b2_IsRiemannForm (L.fiber b) (F b) (Q b) :=
  normalized_periods_riemann_form_aux L F Q P b

example
    {g : ℕ} (L : b2_LatticeLocalSystem B) (F : ∀ b, Submodule ℂ (L.cFiber b))
    (Q : ∀ b, LinearMap.BilinForm ℤ (L.fiber b)) {U : TopologicalSpace.Opens B}
    (P : b2_NormalizedThetaPeriods (E := E) L F Q g U) (b : U) :
    b2_IsWeightOne (L.fiber b) (F b) ∧ b2_IsRiemannForm (L.fiber b) (F b) (Q b) :=
  normalized_periods_riemann_form L F Q P b

/-- In the square coordinate the second generator is `i`. Translate along
that generator to absorb its chosen semicharacter, then evaluate at `i/2`. -/
example :
    let hw := b2_std_isWeightOne_aux
    let l : Fin 2 → ℤ := Pi.single 1 1
    let v := b5_lattice (Fin 2 → ℤ) b2_stdF l
    let t : ℂ := -Complex.log (b5_chi (Fin 2 → ℤ) b2_stdForm l : ℂ) / Real.pi
    let gauge (z : ℂ) := Complex.exp (3 * Real.pi * z ^ 2 / 2)
    b5_factor (Fin 2 → ℤ) b2_stdF hw b2_stdForm l ((1 / 2 + t) • v) ^ 3 *
        gauge (Complex.I / 2) / gauge (Complex.I / 2 + Complex.I) =
      Complex.exp (6 * Real.pi) ∧
    Complex.exp (-3 * Real.pi * Complex.I * (Complex.I + 2 * (Complex.I / 2))) =
      Complex.exp (6 * Real.pi) := by
  let hw := b2_std_isWeightOne_aux
  let w := b2_conj (Fin 2 → ℤ) b2a_stdVec
  let lattice := b5_lattice (Fin 2 → ℤ) b2_stdF
  let lift := b5_lift (Fin 2 → ℤ) b2_stdF hw
  let H := b5_H (Fin 2 → ℤ) b2_stdF hw b2_stdForm
  let c (l : Fin 2 → ℤ) : ℂ := ((l 0 : ℂ) + Complex.I * (l 1 : ℂ)) / 2
  have hlift (l : Fin 2 → ℤ) : lift (lattice l) = c l • w := by
    have hmem := b5_lift_mem_conj (Fin 2 → ℤ) b2_stdF hw (lattice l)
    change lift (lattice l) ∈ b2_conjSubmodule _ (ℂ ∙ b2a_stdVec) at hmem
    rw [b2a_conjSubmodule_span_singleton] at hmem
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hmem
    change a • w = lift (lattice l) at ha
    have hmem' := b5_conj_lift_mem (Fin 2 → ℤ) b2_stdF hw (lattice l)
    obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp hmem'
    change b • b2a_stdVec = b2_conj _ (lift (lattice l)) at hb
    have h := b5_lift_lattice_decomposition (Fin 2 → ℤ) b2_stdF hw l
    change (1 : ℂ) ⊗ₜ[ℤ] l = b2_conj _ (lift (lattice l)) + lift (lattice l) at h
    rw [← hb, ← ha] at h
    have hv := congrArg b2a_pi h
    rw [map_add, map_smul, map_smul, b2a_stdVec_pi] at hv
    change b2a_pi ((1 : ℂ) ⊗ₜ[ℤ] l) = b • ![1, Complex.I] + a • b2a_pi (b2_conj _ b2a_stdVec) at hv
    rw [b2a_stdVec_conj_pi] at hv
    have h₀ := congrFun hv 0
    have h₁ := congrFun hv 1
    simp only [b2a_pi_tmul, mul_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one] at h₀ h₁
    rw [← ha, show a = c l by
      dsimp only [c]
      linear_combination -(1 / 2 : ℂ) * h₀ - (Complex.I / 2) * h₁ -
        ((b - a) / 2) * Complex.I_sq]
  have hpair : b2_stdForm.baseChange ℂ w (b2_conj _ w) = 2 * Complex.I := by
    change b2_stdForm.baseChange ℂ (b2_conj _ b2a_stdVec)
      (b2_conj _ (b2_conj _ b2a_stdVec)) = _
    rw [b2v_conj_conj, b2a_stdVec_conj]
    simp only [map_add, LinearMap.add_apply, LinearMap.BilinForm.baseChange_tmul,
      b2a_stdForm_apply]
    simp [Pi.single_apply]
    <;> ring
  have hdiag (l : Fin 2 → ℤ) : H (lattice l) (lattice l) = 4 * c l * star (c l) := by
    change -2 * Complex.I * b2_stdForm.baseChange ℂ (lift (lattice l))
      (b2_conj _ (lift (lattice l))) = _
    rw [hlift, b2a_conj_smul, map_smul, map_smul, LinearMap.smul_apply, hpair]
    simp only [smul_eq_mul, ← Complex.star_def]
    linear_combination -4 * c l * star (c l) * Complex.I_sq
  let l : Fin 2 → ℤ := Pi.single 1 1
  let v := lattice l
  let χ : ℂ := b5_chi (Fin 2 → ℤ) b2_stdForm l
  let t : ℂ := -Complex.log χ / Real.pi
  have hᵢ : H v v = 1 := by
    change H (lattice l) (lattice l) = 1
    rw [hdiag, show c l = Complex.I / 2 by norm_num [c, l, Pi.single_apply],
      star_div₀, Complex.star_def, Complex.conj_I, map_ofNat]
    linear_combination -Complex.I_sq
  have hlinear (a : ℂ) : H v (a • v) = a * H v v := by
    change -2 * Complex.I * b2_stdForm.baseChange ℂ (lift (a • v))
      (b2_conj _ (lift v)) = a * (-2 * Complex.I *
        b2_stdForm.baseChange ℂ (lift v) (b2_conj _ (lift v)))
    rw [map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul]
    ring
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hfactor : b5_factor (Fin 2 → ℤ) b2_stdF hw b2_stdForm l ((1 / 2 + t) • v) =
      Complex.exp Real.pi := by
    change χ * Complex.exp (Real.pi * H v ((1 / 2 + t) • v) +
      (Real.pi / 2) * H v v) = _
    rw [hlinear, hᵢ]
    rw [show (Real.pi : ℂ) * ((1 / 2 + t) * 1) + (Real.pi / 2) * 1 =
      Real.pi - Complex.log χ by
        dsimp only [t]
        field_simp
        <;> ring]
    rw [Complex.exp_sub, Complex.exp_log (b5_chi _ _ _).coe_ne_zero,
      mul_comm χ, div_mul_cancel₀ _ (b5_chi _ _ _).coe_ne_zero]
  dsimp only
  change b5_factor (Fin 2 → ℤ) b2_stdF hw b2_stdForm l ((1 / 2 + t) • v) ^ 3 * _ / _ = _ ∧ _
  rw [hfactor, ← Complex.exp_nat_mul, ← Complex.exp_add, ← Complex.exp_sub]
  constructor
  · congr 1
    linear_combination (-3 * (Real.pi : ℂ)) * Complex.I_sq
  · congr 1
    linear_combination (-6 * (Real.pi : ℂ)) * Complex.I_sq

end RelativeTorusThetaSections

end HodgeLean.Foundations.Program
