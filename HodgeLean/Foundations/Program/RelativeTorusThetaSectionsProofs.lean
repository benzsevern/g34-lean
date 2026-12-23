module

public import HodgeLean.Foundations.Program.RelativeTorusThetaSectionsDefs
public import HodgeLean.Foundations.Program.TorusAlgebraizationDefs
import HodgeLean.Foundations.Program.TorusAlgebraization
import HodgeLean.Foundations.Program.RelativeTorusThetaCoefficientShift
import HodgeLean.Foundations.Program.RelativeTorusThetaMarkingCoordinates
import HodgeLean.Foundations.AnalyticDivisorAlgebraic2

@[expose] public section

noncomputable section

open Manifold
open scoped BigOperators ContDiff TensorProduct Topology

namespace HodgeLean.Foundations.Program

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {B : Type} [TopologicalSpace B] [ChartedSpace E B]

namespace RelativeTorusThetaSections

private theorem character_log_exp {g : ℕ} (χ : (Fin g → ℤ) → ℂ) (χ₀ : χ 0 = 1)
    (χadd : ∀ x y, χ (x + y) = χ x * χ y) (χnz : ∀ x, χ x ≠ 0) :
    ∀ x, Complex.exp (∑ i, (x i : ℂ) * Complex.log (χ (Pi.single i 1))) = χ x := by
  classical
  let L (x : Fin g → ℤ) : ℂ := ∑ i, (x i : ℂ) * Complex.log (χ (Pi.single i 1))
  let φ : (Fin g → ℤ) →+ Additive ℂˣ :=
    { toFun := fun x ↦ Additive.ofMul (Units.mk0 (χ x) (χnz x))
      map_zero' := by
        change Units.mk0 (χ 0) (χnz 0) = 1
        exact Units.ext (by simpa only [Units.val_mk0, Units.val_one] using χ₀)
      map_add' := fun x y ↦ by
        change Units.mk0 (χ (x + y)) (χnz _) = Units.mk0 (χ x) (χnz _) * Units.mk0 (χ y) (χnz _)
        exact Units.ext (by simpa only [Units.val_mk0, Units.val_mul] using χadd x y) }
  let ψ : (Fin g → ℤ) →+ Additive ℂˣ :=
    { toFun := fun x ↦ Additive.ofMul (Units.mk0 (Complex.exp (L x)) (Complex.exp_ne_zero _))
      map_zero' := by
        change Units.mk0 (Complex.exp (L 0)) (Complex.exp_ne_zero _) = 1
        apply Units.ext
        simp only [Units.val_mk0, Units.val_one, L, Pi.zero_apply, Int.cast_zero, zero_mul,
          Finset.sum_const_zero, Complex.exp_zero]
      map_add' := fun x y ↦ by
        change Units.mk0 (Complex.exp (L (x + y))) (Complex.exp_ne_zero _) =
          Units.mk0 (Complex.exp (L x)) (Complex.exp_ne_zero _) *
            Units.mk0 (Complex.exp (L y)) (Complex.exp_ne_zero _)
        apply Units.ext
        simp only [Units.val_mk0, Units.val_mul, L, Pi.add_apply, Int.cast_add, add_mul,
          Finset.sum_add_distrib, Complex.exp_add] }
  have he : ψ = φ := by
    apply AddMonoidHom.toIntLinearMap_injective
    apply (Pi.basisFun ℤ (Fin g)).ext
    intro i
    change (Additive.ofMul (Units.mk0 (Complex.exp (L ((Pi.basisFun ℤ (Fin g)) i))) (Complex.exp_ne_zero _)) :
      Additive ℂˣ) = Additive.ofMul (Units.mk0 (χ ((Pi.basisFun ℤ (Fin g)) i)) (χnz _))
    congr 1
    apply Units.ext
    simp only [Pi.basisFun_apply, L, Units.val_mk0, Pi.single_apply, apply_ite Int.cast,
      Int.cast_one, Int.cast_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, Complex.exp_log (χnz _)]
  intro x
  exact congrArg (fun (c : (Fin g → ℤ) →+ Additive ℂˣ) ↦ (c x).toMul.val) he

set_option maxHeartbeats 400000 in
theorem appell_humbert_normalized_aux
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
          (fun z ↦ s.val (e (z + translation)) / multiplier z) := by
  classical
  let Λ := L.fiber b
  let F₀ := F b
  let Q₀ := Q b
  let W := Fin g → ℂ
  let d (i : Fin g) : ℂ := P.degree i
  let e := (P.coord b).symm.trans (b2_coord ((L.cFiber b) ⧸ F b))
  let mark := P.marking b
  let a (m : Fin g → ℤ) := mark (m, 0)
  let c (n : Fin g → ℤ) := mark (0, n)
  let α (m : Fin g → ℤ) : W := fun i ↦ d i * (m i : ℂ)
  let Ω := P.omega b
  let Ωmap : W →ₗ[ℂ] W := Fintype.linearCombination ℂ (fun j i ↦ Ω i j)
  let β (n : Fin g → ℤ) : W := Ωmap (fun i ↦ (n i : ℂ))
  let u (i : Fin g) : W := Pi.single i 1
  let m₁ (i : Fin g) : Fin g → ℤ := Pi.single i 1
  let H (x y : W) := b5_H Λ F₀ hw Q₀ (e x) (e y)
  let bar (x : W) : W := fun i ↦ star (x i)
  have hβ (n : Fin g → ℤ) (i : Fin g) : β n i = ∑ j, Ω i j * (n j : ℂ) := by
    rw [show β n = ∑ j, (n j : ℂ) • (fun k : Fin g ↦ Ω k j) from
      Fintype.linearCombination_apply ℂ _ _]
    rw [Finset.sum_apply]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm (n j : ℂ) (Ω i j)
  have ha (m : Fin g → ℤ) : e (α m) = b5_lattice Λ F₀ (a m) := by
    change b2_coord _ ((P.coord b).symm (α m)) = b2_coord _ (b2_latticeMap Λ F₀ (a m))
    congr 1
    apply (P.coord b).injective
    rw [LinearEquiv.apply_symm_apply]
    funext i
    exact (by simpa only [a, α, d, mark, Pi.zero_apply, Int.cast_zero, mul_zero,
      Finset.sum_const_zero, add_zero] using (P.periods b m 0 i).symm)
  have hc (n : Fin g → ℤ) : e (β n) = b5_lattice Λ F₀ (c n) := by
    change b2_coord _ ((P.coord b).symm (β n)) = b2_coord _ (b2_latticeMap Λ F₀ (c n))
    congr 1
    apply (P.coord b).injective
    rw [LinearEquiv.apply_symm_apply]
    funext i
    rw [hβ]
    simpa only [c, mark, Ω, Pi.zero_apply, Int.cast_zero, mul_zero, zero_add] using
      (P.periods b 0 n i).symm
  have hαi (i : Fin g) : α (m₁ i) = d i • u i := by
    funext j
    change d j * ((m₁ i j : ℤ) : ℂ) = d i * u i j
    unfold m₁ u
    by_cases h : j = i
    · subst j
      simp only [Pi.single_eq_same, Int.cast_one]
    · simp only [Pi.single_eq_of_ne h, Int.cast_zero, mul_zero]
  have hQa (m m' : Fin g → ℤ) : Q₀ (a m) (a m') = 0 := by
    simpa only [Pi.zero_apply, mul_zero, zero_mul, sub_zero, Finset.sum_const_zero] using P.pairing b m 0 m' 0
  have hQc (n n' : Fin g → ℤ) : Q₀ (c n) (c n') = 0 := by
    simpa only [Pi.zero_apply, mul_zero, zero_mul, sub_zero, Finset.sum_const_zero] using P.pairing b 0 n 0 n'
  have hQac (i : Fin g) (n : Fin g → ℤ) : Q₀ (a (m₁ i)) (c n) = (P.degree i : ℤ) * n i := by
    simp [a, c, Q₀, mark, P.pairing, m₁, Pi.single_apply, ite_mul, mul_ite, Finset.sum_ite_eq']
  have hHerm (x y : W) : star (H y x) = H x y := b5_hermitian Λ F₀ hw Q₀ hq _ _
  have hHa (x y z : W) : H (x + y) z = H x z + H y z := by
    unfold H
    rw [map_add, (b52_H_real_bilinear Λ F₀ hw Q₀).add_left]
  have hHb (x y z : W) : H x (y + z) = H x y + H x z := by
    unfold H
    rw [map_add, b5_H_add_right]
  have hHs (q : ℂ) (x y : W) : H (q • x) y = star q * H x y := by
    unfold H
    rw [map_smul, b52_H_smul_left]
  have hHt (q : ℂ) (x y : W) : H x (q • y) = q * H x y := by
    unfold H
    rw [map_smul, b52_H_smul_right]
  have hHi (i j : Fin g) : (H (u i) (u j)).im = 0 := by
    have hh : (H (α (m₁ i)) (α (m₁ j))).im = (Q₀ (a (m₁ i)) (a (m₁ j)) : ℝ) := by
      simpa only [H, ha] using b5_imaginary_lattice Λ F₀ hw Q₀ hq (a (m₁ i)) (a (m₁ j))
    rw [hαi i, hαi j, hHs, hHt, hQa, Int.cast_zero] at hh
    simp only [d, star_natCast, Complex.mul_im, Complex.natCast_re, Complex.natCast_im,
      zero_mul, mul_zero, add_zero] at hh
    have hi : (P.degree i : ℝ) ≠ 0 := by exact_mod_cast (P.degree_pos i).ne'
    have hj : (P.degree j : ℝ) ≠ 0 := by exact_mod_cast (P.degree_pos j).ne'
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left hi)).resolve_left hj
  have hHij (i : Fin g) (n : Fin g → ℤ) : (H (u i) (β n)).im = n i := by
    have hh : (H (α (m₁ i)) (β n)).im = (Q₀ (a (m₁ i)) (c n) : ℝ) := by
      simpa only [H, ha, hc] using b5_imaginary_lattice Λ F₀ hw Q₀ hq (a (m₁ i)) (c n)
    rw [hαi, hHs, hQac] at hh
    simp only [d, star_natCast, Complex.mul_im, Complex.natCast_re, Complex.natCast_im,
      zero_mul, add_zero, Int.cast_mul, Int.cast_natCast] at hh
    have hi : (P.degree i : ℝ) ≠ 0 := by exact_mod_cast (P.degree_pos i).ne'
    exact mul_left_cancel₀ hi hh
  let B : LinearMap.BilinForm ℂ W :=
    LinearMap.mk₂ ℂ (fun x y ↦ H (bar x) y)
      (fun x y z ↦ by
        have h : bar (x + y) = bar x + bar y := funext fun i ↦ star_add _ _
        rw [h, hHa])
      (fun q x y ↦ by
        have h : bar (q • x) = star q • bar x := funext fun i ↦ by
          change star (q * x i) = star q * star (x i)
          rw [star_mul, mul_comm]
        rw [h, hHs, star_star]
        rfl)
      (fun _ y z ↦ hHb _ y z)
      (fun q _ _ ↦ hHt q _ _)
  have hbar_u (i : Fin g) : bar (u i) = u i := by
    funext j
    simp [bar, u, Pi.single_apply]
  have hbar_α (m : Fin g → ℤ) : bar (α m) = α m := by
    funext i
    simp only [bar, α, d, star_mul, star_intCast, star_natCast]
    ring
  have hH_B (x y : W) : H x y = B (bar x) y := by
    change H x y = H (bar (bar x)) y
    rw [show bar (bar x) = x from funext fun i ↦ star_star _]
  have hBsym : ∀ x y, B x y = B y x := by
    have he : B = B.flip := by
      apply (Pi.basisFun ℂ (Fin g)).ext
      intro i
      apply (Pi.basisFun ℂ (Fin g)).ext
      intro j
      simp only [Pi.basisFun_apply, LinearMap.flip_apply]
      change H (bar (u i)) (u j) = H (bar (u j)) (u i)
      rw [hbar_u, hbar_u, ← hHerm (u j) (u i)]
      apply Complex.ext
      · exact Complex.conj_re _
      · simp only [Complex.star_def, Complex.conj_im, hHi, neg_zero]
    exact fun x y ↦ congrArg (fun f : LinearMap.BilinForm ℂ W ↦ f x y) he
  let dot (n : Fin g → ℤ) : W →ₗ[ℂ] ℂ :=
    Fintype.linearCombination ℂ (fun i ↦ (n i : ℂ))
  have hdot (n : Fin g → ℤ) (z : W) : dot n z = ∑ i, (n i : ℂ) * z i := by
    change (∑ i, z i * (n i : ℂ)) = _
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm (z i) (n i : ℂ)
  have hDα (m : Fin g → ℤ) (z : W) : H (α m) z - B (α m) z = 0 := by
    rw [hH_B, hbar_α, sub_self]
  have hDβ (n : Fin g → ℤ) (z : W) :
      H (β n) z - B (β n) z = -2 * Complex.I * dot n z := by
    have hh : B (bar (β n)) - B (β n) = (-2 * Complex.I) • dot n := by
      apply (Pi.basisFun ℂ (Fin g)).ext
      intro i
      simp only [Pi.basisFun_apply, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
      change B (bar (β n)) (u i) - B (β n) (u i) = -2 * Complex.I * dot n (u i)
      rw [← hH_B, hBsym (β n), show B (u i) (β n) = H (u i) (β n) by
        change H (bar (u i)) (β n) = _
        rw [hbar_u], ← hHerm (β n) (u i), hdot]
      rw [show (∑ j, (n j : ℂ) * u i j) = (n i : ℂ) by
        simp [u, Pi.single_apply, mul_ite, Finset.sum_ite_eq']]
      apply Complex.ext <;>
        simp only [Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.sub_re, Complex.sub_im,
          Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
          Complex.intCast_re, Complex.intCast_im, Complex.re_ofNat, Complex.im_ofNat, hHij] <;> ring
    rw [hH_B]
    exact congrArg (fun f : W →ₗ[ℂ] ℂ ↦ f z) hh
  let χ (l : Λ) : ℂ := (b5_chi Λ Q₀ l : ℂ) ^ 3
  have χnz (l : Λ) : χ l ≠ 0 := pow_ne_zero _ (b5_chi Λ Q₀ l).coe_ne_zero
  have χzero : χ 0 = 1 := by simp [χ, b5_chi, b5_refinement]
  have χadd (l m : Λ) (hlm : Q₀ l m = 0) : χ (l + m) = χ l * χ m := by
    simp only [χ, b5_semicharacter Λ F₀ hw Q₀ hq, hlm, Int.cast_zero, mul_zero,
      Circle.exp_zero, mul_one, Circle.coe_mul, mul_pow]
  have hχa : ∀ m, Complex.exp (∑ i, (m i : ℂ) * Complex.log (χ (a (m₁ i)))) = χ (a m) := by
    apply character_log_exp (χ ∘ a)
    · change χ (mark 0) = 1
      rw [map_zero]
      exact χzero
    · intro x y
      change χ (mark (x + y, 0)) = χ (a x) * χ (a y)
      rw [show ((x + y, 0) : (Fin g → ℤ) × (Fin g → ℤ)) = (x, 0) + (y, 0) by simp, map_add]
      exact χadd _ _ (hQa x y)
    · exact fun _ ↦ χnz _
  have hχc : ∀ n, Complex.exp (∑ i, (n i : ℂ) * Complex.log (χ (c (m₁ i)))) = χ (c n) := by
    apply character_log_exp (χ ∘ c)
    · change χ (mark 0) = 1
      rw [map_zero]
      exact χzero
    · intro x y
      change χ (mark (0, x + y)) = χ (c x) * χ (c y)
      rw [show ((0, x + y) : (Fin g → ℤ) × (Fin g → ℤ)) = (0, x) + (0, y) by simp, map_add]
      exact χadd _ _ (hQc x y)
    · exact fun _ ↦ χnz _
  let la (i : Fin g) := Complex.log (χ (a (m₁ i)))
  let lc (i : Fin g) := Complex.log (χ (c (m₁ i)))
  let L₁ : W →ₗ[ℂ] ℂ := Fintype.linearCombination ℂ (fun i ↦ la i / d i)
  let t : W := fun i ↦ (lc i - L₁ (Ωmap (u i))) / (6 * Real.pi * Complex.I)
  have hd (i : Fin g) : d i ≠ 0 := by
    change (P.degree i : ℂ) ≠ 0
    exact_mod_cast (P.degree_pos i).ne'
  have hLa (m : Fin g → ℤ) : L₁ (α m) = ∑ i, (m i : ℂ) * la i := by
    change (∑ i, (d i * (m i : ℂ)) * (la i / d i)) = _
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    field_simp [hd i]
    <;> ring
  have hπ : (6 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    exact mul_ne_zero (mul_ne_zero (by norm_num) hp) Complex.I_ne_zero
  have ht (n : Fin g → ℤ) :
      (6 * Real.pi * Complex.I : ℂ) * dot n t = (∑ i, (n i : ℂ) * lc i) - L₁ (β n) := by
    have hβ' : L₁ (β n) = ∑ i, (n i : ℂ) * L₁ (Ωmap (u i)) := by
      have hf : (fun i ↦ (n i : ℂ)) = ∑ i, (n i : ℂ) • u i := by
        simpa only [u, Pi.basisFun_apply, Pi.basisFun_repr] using
          ((Pi.basisFun ℂ (Fin g)).sum_repr (fun i ↦ (n i : ℂ))).symm
      unfold β
      rw [hf, map_sum, map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by simp only [map_smul, smul_eq_mul]
    rw [hdot, hβ', Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by
      unfold t
      field_simp
      <;> ring
  let ρ (z : W) := (3 * Real.pi / 2 : ℂ) * B z z + 3 * Real.pi * B z t + L₁ z
  let G (z : W) := Complex.exp (ρ z)
  have hBdiff : Differentiable ℂ (fun z : W ↦ B z z) := by
    let Bc := B.toContinuousBilinearMap
    exact Bc.differentiable.clm_apply differentiable_id
  have hρ : Differentiable ℂ ρ := by
    have hBt : Differentiable ℂ (fun z : W ↦ B z t) :=
      (B.flip t).toContinuousLinearMap.differentiable
    exact ((hBdiff.const_mul _).add (hBt.const_mul _)).add L₁.toContinuousLinearMap.differentiable
  have hG : Differentiable ℂ G := hρ.cexp
  have hGnz (z : W) : G z ≠ 0 := Complex.exp_ne_zero _
  have hratio (l : Λ) (w z : W) (s : ℂ) (he : e w = b5_lattice Λ F₀ l)
      (hs : Complex.exp s = χ l) :
      b5_factor Λ F₀ hw Q₀ l (e (z + t)) ^ 3 * G z / G (z + w) =
        Complex.exp (s + 3 * Real.pi * (H w (z+t) - B w (z+t)) +
          (3 * Real.pi / 2) * (H w w - B w w) - L₁ w) := by
    unfold b5_factor G
    have hχ : Complex.exp s = (b5_chi Λ Q₀ l : ℂ) ^ 3 := hs
    rw [mul_pow, ← hχ, ← he, ← Complex.exp_nat_mul]
    change Complex.exp s * Complex.exp (3 * (Real.pi * H w (z + t) +
      (Real.pi / 2) * H w w)) * Complex.exp (ρ z) / Complex.exp (ρ (z + w)) = _
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_sub]
    congr 1
    simp only [ρ, map_add, LinearMap.add_apply, hBsym z w]
    ring
  refine ⟨t, G, hG, hGnz, fun s ↦ ?_⟩
  have hsection (l : Λ) (w z : W) (h : e w = b5_lattice Λ F₀ l) :
      s.val (e (z + w + t)) =
        b5_factor Λ F₀ hw Q₀ l (e (z + t)) ^ 3 * s.val (e (z + t)) := by
    rw [add_right_comm z w t, map_add e, h]
    exact s.property.2 l (e (z + t))
  have he : Differentiable ℂ (fun z : W ↦ e z) := by
    let ec : W ≃L[ℂ] b5_V Λ F₀ := e.toContinuousLinearEquiv
    exact ec.toContinuousLinearMap.differentiable
  have ht' : Differentiable ℂ (fun z : W ↦ z + t) := differentiable_id.add_const t
  have hs' : Differentiable ℂ (fun z : W ↦ s.val (e (z + t))) :=
    s.property.1.comp (he.comp ht')
  have hinv : Differentiable ℂ (fun z : W ↦ (G z)⁻¹) := fun z ↦
    (differentiableAt_inv (hGnz z)).comp z (hG z)
  have hdiv : Differentiable ℂ (fun z : W ↦ s.val (e (z + t)) / G z) := by
    simp only [div_eq_mul_inv]
    exact fun z ↦ (hs' z).mul (hinv z)
  refine ⟨hdiv, ?_, ?_⟩
  · intro m z
    change s.val (e (z + α m + t)) / G (z + α m) = s.val (e (z + t)) / G z
    rw [hsection _ _ _ (ha m)]
    have hh := hratio (a m) (α m) z _ (ha m) (hχa m)
    rw [hDα, hDα, hLa] at hh
    simp only [mul_zero, add_zero] at hh
    change _ = Complex.exp ((∑ i, (m i : ℂ) * la i) - ∑ i, (m i : ℂ) * la i) at hh
    rw [sub_self, Complex.exp_zero] at hh
    have hpow : b5_factor Λ F₀ hw Q₀ (a m) (e (z + t)) ^ 3 * G z = G (z + α m) := by
      simpa only [one_mul] using (div_eq_iff (hGnz _)).mp hh
    apply (div_eq_div_iff (hGnz _) (hGnz _)).mpr
    calc
      _ = s.val (e (z + t)) * (b5_factor Λ F₀ hw Q₀ (a m) (e (z + t)) ^ 3 * G z) := by ring
      _ = _ := by rw [hpow]
  · intro n z
    have he : (fun i ↦ z i + ∑ j, Ω i j * (n j : ℂ)) = z + β n :=
      funext fun i ↦ congrArg (z i + ·) (hβ n i).symm
    rw [he]
    change s.val (e (z + β n + t)) / G (z + β n) =
      Complex.exp (-3 * Real.pi * Complex.I *
        ((∑ i, ∑ j, (n i : ℂ) * Ω i j * (n j : ℂ)) + 2 * ∑ i, (n i : ℂ) * z i)) *
        (s.val (e (z + t)) / G z)
    rw [hsection _ _ _ (hc n)]
    have hh := hratio (c n) (β n) z _ (hc n) (hχc n)
    rw [hDβ, hDβ, (dot n).map_add z t] at hh
    have hdotβ : dot n (β n) = ∑ i, ∑ j, (n i : ℂ) * Ω i j * (n j : ℂ) := by
      simp only [hdot, hβ, Finset.mul_sum, mul_assoc]
    have hexp :
        ((∑ i, (n i : ℂ) * lc i) + 3 * Real.pi * (-2 * Complex.I * (dot n z + dot n t)) +
          (3 * Real.pi / 2) * (-2 * Complex.I * dot n (β n)) - L₁ (β n)) =
        -3 * Real.pi * Complex.I *
          ((∑ i, ∑ j, (n i : ℂ) * Ω i j * (n j : ℂ)) + 2 * ∑ i, (n i : ℂ) * z i) := by
      rw [hdotβ, hdot n z]
      linear_combination -(ht n)
    change _ = Complex.exp ((∑ i, (n i : ℂ) * lc i) +
      3 * Real.pi * (-2 * Complex.I * (dot n z + dot n t)) +
      (3 * Real.pi / 2) * (-2 * Complex.I * dot n (β n)) - L₁ (β n)) at hh
    rw [hexp] at hh
    calc
      _ = (b5_factor Λ F₀ hw Q₀ (c n) (e (z + t)) ^ 3 * G z / G (z + β n)) *
          (s.val (e (z + t)) / G z) := by
        field_simp [hGnz z, hGnz (z + β n)]
        <;> ring
      _ = _ := by rw [hh]

private theorem thetaCoeff_mulChar {g : ℕ} (f : (Fin g → ℝ) → ℂ)
    (c : ℂ) (k n : Fin g → ℤ) :
    dct_coeff (fun x ↦ c * (dct_char (-n) x * f x)) k = c * dct_coeff f (k + n) := by
  unfold dct_coeff
  rw [← MeasureTheory.integral_const_mul]
  congr 1
  funext x
  have hadd : dct_char (-(k + n)) x = dct_char (-k) x * dct_char (-n) x := by
    unfold dct_char
    rw [← Complex.exp_add, ← mul_add, ← Finset.sum_add_distrib]
    congr 2
    exact Finset.sum_congr rfl fun i _ ↦ by
      simp only [Pi.neg_apply, Pi.add_apply, Int.cast_neg, Int.cast_add]
      ring
  rw [hadd]
  ring

private def thetaResidues {g : ℕ} (N : Fin g → ℕ) (hN : ∀ i, 0 < N i) :
    ((∀ i, Fin (N i)) × (Fin g → ℤ)) ≃ (Fin g → ℤ) where
  toFun p i := (p.1 i).val + (N i : ℤ) * p.2 i
  invFun k := (fun i ↦ ⟨(k i % (N i : ℤ)).toNat, by
    have hpos : (0 : ℤ) < N i := by exact_mod_cast hN i
    have h := Int.emod_lt_of_pos (k i) hpos
    omega⟩, fun i ↦ k i / (N i : ℤ))
  left_inv := by
    rintro ⟨a, n⟩
    have hN' (i : Fin g) : (0 : ℤ) < N i := by exact_mod_cast hN i
    have ha₀ (i : Fin g) : (0 : ℤ) ≤ (a i).val := by positivity
    have ha (i : Fin g) : ((a i).val : ℤ) < N i := by exact_mod_cast (a i).isLt
    have hr (i : Fin g) : (((a i).val : ℤ) + (N i : ℤ) * n i) % (N i : ℤ) =
        (a i).val := by
      rw [Int.add_mul_emod_self_left, Int.emod_eq_of_lt (ha₀ i) (ha i)]
    have hq (i : Fin g) : (((a i).val : ℤ) + (N i : ℤ) * n i) / (N i : ℤ) = n i := by
      rw [Int.add_mul_ediv_left _ _ (ne_of_gt (hN' i)), Int.ediv_eq_zero_of_lt (ha₀ i) (ha i),
        zero_add]
    exact Prod.ext (funext fun i ↦ Fin.ext (by simpa only [hr, Int.toNat_natCast]))
      (funext hq)
  right_inv k := by
    funext i
    change ((k i % (N i : ℤ)).toNat : ℤ) + (N i : ℤ) * (k i / (N i : ℤ)) = k i
    have hi : (N i : ℤ) ≠ 0 := by exact_mod_cast (hN i).ne'
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hi), Int.emod_add_mul_ediv]

set_option maxHeartbeats 400000 in
theorem normalized_theta_fourier_span_aux
    {g : ℕ} (d : Fin g → ℕ) (hd : ∀ i, 0 < d i)
    (Ω : Matrix (Fin g) (Fin g) ℂ)
    (hsymm : ∀ i j, Ω i j = Ω j i)
    (hpos : ∀ x : Fin g → ℝ, x ≠ 0 → 0 < ∑ i, ∑ j, x i * (Ω i j).im * x j)
    (f : (Fin g → ℂ) → ℂ) (hf : IsNormalizedThetaSection d Ω f) :
    ∃ coeff : (∀ i, Fin (3 * d i)) → ℂ,
      ∀ z, f z = ∑ a, coeff a * b2_levelThreeTheta d Ω z a := by
  classical
  clear hpos
  rcases hf with ⟨hf, hper, hΩ⟩
  let N : Fin g → ℕ := fun i ↦ 3 * d i
  let residues := thetaResidues N (fun i ↦ Nat.mul_pos (by decide) (hd i))
  let lift (x : Fin g → ℝ) : Fin g → ℂ := fun i ↦ (d i : ℂ) * (x i : ℂ)
  let slice (z : Fin g → ℂ) (x : Fin g → ℝ) := f (lift x + z)
  let C := dct_coeff (slice 0)
  let τ : ℂ := 2 * Real.pi * Complex.I
  let σ : ℂ := 3 * Real.pi * Complex.I
  let pair (x z : Fin g → ℂ) := ∑ i, x i * z i
  let W (n : Fin g → ℂ) : Fin g → ℂ := fun i ↦ ∑ j, Ω i j * n j
  let A (k : Fin g → ℤ) : Fin g → ℂ := fun i ↦ (k i : ℂ) / (d i : ℂ)
  have hez (z : Fin g → ℂ) (k : Fin g → ℤ) :
      dct_coeff (slice z) k = Complex.exp (τ * pair (A k) z) * C k := by
    have hexp : Complex.exp (-τ * pair (A k) z) * dct_coeff (slice z) k = C k := by
      have h := normalized_theta_coeff_shift d hd f hf hper k z
      have hχ : -τ * pair (A k) z = -2 * Real.pi * Complex.I *
          ∑ i, (k i : ℂ) * z i / (d i : ℂ) := by
        unfold τ pair A
        simp only [neg_mul, div_mul_eq_mul_div]
      rw [hχ]
      have hex (a : ℂ) : dct_coeff (fun x ↦ a * slice z x) k =
          a * dct_coeff (slice z) k := by
        unfold dct_coeff
        rw [← MeasureTheory.integral_const_mul]
        congr 1
        funext x
        ring
      simp only [C, slice, lift, Pi.add_apply, Pi.zero_apply, add_zero] at hex ⊢
      rw [← hex]
      exact h
    rw [← hexp, ← mul_assoc, ← Complex.exp_add]
    simp only [neg_mul, add_neg_cancel, Complex.exp_zero, one_mul]
  have hshift (k n : Fin g → ℤ) :
      C (k + fun i ↦ (N i : ℤ) * n i) =
        Complex.exp (σ * pair (fun i ↦ (n i : ℂ)) (W (fun i ↦ (n i : ℂ))) +
          τ * pair (A k) (W (fun i ↦ (n i : ℂ)))) * C k := by
    let nC : Fin g → ℂ := fun i ↦ (n i : ℂ)
    let ν : Fin g → ℤ := fun i ↦ (N i : ℤ) * n i
    let w := W nC
    have hslice (x : Fin g → ℝ) :
        slice w x =
          Complex.exp (-σ * pair nC w) * (dct_char (-ν) x * slice 0 x) := by
      unfold slice
      simp only [add_zero]
      rw [show f (lift x + w) = _ from hΩ n (lift x)]
      rw [← mul_assoc, dct_char, ← Complex.exp_add]
      congr 2
      have hq : pair nC w = ∑ i, ∑ j, (n i : ℂ) * Ω i j * (n j : ℂ) := by
        simp only [pair, w, W, nC, Finset.mul_sum, mul_assoc]
      have hl :
          (∑ i, ((-ν) i : ℂ) * (x i : ℂ)) = -3 * pair nC (lift x) := by
        simp only [pair, nC, ν, N, lift, Pi.neg_apply, Int.cast_neg, Int.cast_mul,
          Int.cast_natCast, Nat.cast_mul, Nat.cast_ofNat, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring
      rw [← hq, hl]
      unfold σ pair nC
      ring
    have h₁ : dct_coeff (slice w) k = Complex.exp (-σ * pair nC w) * C (k + ν) := by
      rw [show slice w = _ from funext hslice]
      exact thetaCoeff_mulChar (slice 0) _ k ν
    have h₂ := (hez w k).symm.trans h₁
    have hh := congrArg (Complex.exp (σ * pair nC w) * ·) h₂
    rw [← mul_assoc, ← Complex.exp_add, ← mul_assoc, ← Complex.exp_add] at hh
    simpa only [neg_mul, add_neg_cancel, Complex.exp_zero, one_mul] using hh.symm
  have hsum (z : Fin g → ℂ) : Summable (dct_coeff (slice z)) ∧
      (∑' k, dct_coeff (slice z) k) = f z := by
    have hp : dct_Periodic (slice z) := by
      intro m x
      have he : lift (x + fun i ↦ (m i : ℝ)) + z =
          (lift x + z) + fun i ↦ (d i : ℂ) * (m i : ℂ) := by
        funext i
        simp only [lift, Pi.add_apply, Complex.ofReal_add, Complex.ofReal_intCast]
        ring
      exact (congrArg f he).trans (hper m _)
    have hlift : ContDiff ℝ ∞ lift := by
      apply contDiff_pi.mpr
      intro i
      let K : ℝ →L[ℝ] ℂ := (d i : ℂ) • Complex.ofRealCLM
      exact K.contDiff.comp (contDiff_apply ℝ (fun _ : Fin g ↦ ℝ) i)
    have hf' : ContDiff ℂ ∞ f := contDiff_iff_contDiffAt.mpr fun x ↦
      (AnalyticDivisorAlgebraic2.spec_analyticOnNhd_of_differentiableOn_fin
        isOpen_univ hf.differentiableOn x (Set.mem_univ _)).contDiffAt
    have hc : ContDiff ℝ ∞ (slice z) :=
      (hf'.restrict_scalars ℝ).comp (hlift.add contDiff_const)
    obtain ⟨M, hM⟩ := dct_coeff_decay hp hc (Fintype.card (Fin g) + 1)
    have hs := dct_summable_of_decay hM
    refine ⟨hs, ?_⟩
    have hzero : slice z 0 = f z := by
      have hl : lift 0 = 0 := funext fun i ↦ by
        simp only [lift, Pi.zero_apply, Complex.ofReal_zero, mul_zero]
      change f (lift 0 + z) = f z
      rw [hl, zero_add]
    simpa only [dct_char, Pi.zero_apply, Complex.ofReal_zero, mul_zero, Finset.sum_const_zero,
      Complex.exp_zero, mul_one, hzero] using (dct_hasSum_coeff hp hc.continuous hs 0).tsum_eq
  let r (a : ∀ i, Fin (N i)) : Fin g → ℂ :=
    fun i ↦ (a i).val / (3 * (d i : ℂ))
  let E₀ (a : ∀ i, Fin (N i)) := σ * pair (r a) (W (r a))
  refine ⟨fun a ↦ Complex.exp (-E₀ a) * C (fun i ↦ (a i).val), fun z ↦ ?_⟩
  have hterm (a : ∀ i, Fin (N i)) (n : Fin g → ℤ) :
      dct_coeff (slice z) (residues (a, n)) =
        (Complex.exp (-E₀ a) * C (fun i ↦ (a i).val)) *
          Complex.exp (σ * (pair ((fun i ↦ (n i : ℂ)) + r a)
            (W ((fun i ↦ (n i : ℂ)) + r a)) +
            2 * pair ((fun i ↦ (n i : ℂ)) + r a) z)) := by
    let nC : Fin g → ℂ := fun i ↦ (n i : ℂ)
    let k : Fin g → ℤ := fun i ↦ (a i).val
    have hD (i : Fin g) : (d i : ℂ) ≠ 0 := by exact_mod_cast (hd i).ne'
    have hAk : A k = (3 : ℂ) • r a := by
      funext i
      simp only [A, k, r, Int.cast_natCast, Pi.smul_apply, smul_eq_mul]
      field_simp <;> ring
    have hAn : A (residues (a, n)) = (3 : ℂ) • (nC + r a) := by
      funext i
      change ((((a i).val : ℤ) + (N i : ℤ) * n i : ℤ) : ℂ) / (d i : ℂ) =
        3 * ((n i : ℂ) + (a i).val / (3 * (d i : ℂ)))
      simp only [N, Int.cast_add, Int.cast_mul, Int.cast_natCast, Nat.cast_mul, Nat.cast_ofNat]
      field_simp [hD i] <;> ring
    have hpair₁ (x y q : Fin g → ℂ) : pair (x + y) q = pair x q + pair y q := by
      simp only [pair, Pi.add_apply, add_mul, Finset.sum_add_distrib]
    have hpair₂ (x y q : Fin g → ℂ) : pair q (x + y) = pair q x + pair q y := by
      simp only [pair, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    have hsmul (c : ℂ) (x y : Fin g → ℂ) : pair (c • x) y = c * pair x y := by
      simp only [pair, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
    have hW (x y : Fin g → ℂ) : W (x + y) = W x + W y := by
      funext i
      simp only [W, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    have hsym (x y : Fin g → ℂ) : pair x (W y) = pair y (W x) := by
      simp only [pair, W, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hsymm j i]
      ring
    rw [hez, hAn, show residues (a, n) = k + fun i ↦ (N i : ℤ) * n i from rfl,
      hshift, hAk, hsmul, hsmul]
    rw [← mul_assoc, ← Complex.exp_add]
    have hExp : τ * (3 * pair (nC + r a) z) +
        (σ * pair nC (W nC) + τ * (3 * pair (r a) (W nC))) =
        -E₀ a + σ * (pair (nC + r a) (W (nC + r a)) + 2 * pair (nC + r a) z) := by
      simp only [hW, hpair₁, hpair₂, hsym nC (r a), E₀, τ, σ]
      ring
    rw [hExp, Complex.exp_add]
    ring
  obtain ⟨hs, heval⟩ := hsum z
  let coef (p : (∀ i, Fin (N i)) × (Fin g → ℤ)) := dct_coeff (slice z) (residues p)
  have hs' : Summable coef := (residues.summable_iff).mpr hs
  have hev : f z = ∑ a : ∀ i, Fin (N i), ∑' n, coef (a, n) := by
    calc
      f z = ∑' k, dct_coeff (slice z) k := heval.symm
      _ = ∑' p, coef p := (residues.tsum_eq (dct_coeff (slice z))).symm
      _ = _ := hs'.tsum_prod.trans (tsum_fintype _)
  rw [hev]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [b2_levelThreeTheta, ← tsum_mul_left]
  apply tsum_congr
  intro n
  rw [show coef (a, n) = _ from hterm a n]
  let x : Fin g → ℂ := fun i ↦ (n i : ℂ) + (a i).val / (3 * (d i : ℂ))
  have hx : ((fun i ↦ (n i : ℂ)) + r a : Fin g → ℂ) = x := rfl
  have hQuad : pair x (W x) = ∑ i, ∑ j, x i * Ω i j * x j := by
    simp only [pair, W, Finset.mul_sum, mul_assoc]
  rw [hx, hQuad]

private theorem theta_cross_symm {g : ℕ} {K : Type*} [CommSemiring K]
    (Ω : Fin g → Fin g → K) (hs : ∀ i j, Ω i j = Ω j i)
    (x y : Fin g → K) :
    (∑ i, ∑ j, x i * Ω i j * y j) = ∑ i, ∑ j, y i * Ω i j * x j := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hs j i]
  ring

set_option maxHeartbeats 400000 in
theorem normalized_periods_riemann_form_aux
    {g : ℕ} (L : b2_LatticeLocalSystem B) (F : ∀ b, Submodule ℂ (L.cFiber b))
    (Q : ∀ b, LinearMap.BilinForm ℤ (L.fiber b)) {U : TopologicalSpace.Opens B}
    (P : b2_NormalizedThetaPeriods (E := E) L F Q g U) (b : U) :
    b2_IsWeightOne (L.fiber b) (F b) ∧ b2_IsRiemannForm (L.fiber b) (F b) (Q b) := by
  classical
  let Λ := L.fiber b
  let V := L.cFiber b
  let F₀ := F b
  let Q₀ := Q b
  let d (i : Fin g) : ℂ := P.degree i
  let Ω := P.omega b
  let U₀ := Fin g → ℂ
  let a (i : Fin g) : Λ := P.marking b (Pi.single i 1, 0)
  let c (i : Fin g) : Λ := P.marking b (0, Pi.single i 1)
  let A (x : U₀) : V := ∑ i, x i • b2_incl Λ (a i)
  let C (y : U₀) : V := ∑ i, y i • b2_incl Λ (c i)
  obtain ⟨S, hS, hconj, hq⟩ :=
    RelativeTorusThetaMarkingCoordinates.theta_marking_coordinates
      P.degree (Q b) (P.marking b) (P.pairing b)
  change (∀ x y, S (x, y) = A x + C y) at hS
  let M (y : U₀) (i : Fin g) := ∑ j, Ω i j * y j
  have hpa (i j : Fin g) :
      P.coord b (b2_latticeMap Λ F₀ (a i)) j = if j = i then d i else 0 := by
    rw [P.periods]
    by_cases hi : j = i <;> simp [a, d, Pi.single_apply, hi]
  have hpc (i j : Fin g) : P.coord b (b2_latticeMap Λ F₀ (c i)) j = Ω j i := by
    rw [P.periods]
    simp [c, Ω, Pi.single_apply, Finset.sum_ite_eq']
  have hper (x y : U₀) (i : Fin g) :
      P.coord b (F₀.mkQ (S (x, y))) i = d i * x i + M y i := by
    rw [hS]
    simp only [A, C, M, map_add, map_sum, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_apply]
    change (∑ j, x j * P.coord b (b2_latticeMap Λ F₀ (a j)) i) +
      (∑ j, y j * P.coord b (b2_latticeMap Λ F₀ (c j)) i) = _
    simp only [hpa, hpc, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    congr 1
    · ring
    · exact Finset.sum_congr rfl (fun _ _ ↦ mul_comm _ _)
  have hF (x y : U₀) (h : S (x, y) ∈ F₀) (i : Fin g) : d i * x i = -M y i := by
    have hzero : F₀.mkQ (S (x, y)) = 0 :=
      (Submodule.Quotient.mk_eq_zero F₀).mpr h
    have hi := hper x y i
    rw [hzero, map_zero, Pi.zero_apply] at hi
    linear_combination hi.symm
  have halt (x : Λ) : Q₀ x x = 0 := by
    obtain ⟨⟨m, n⟩, rfl⟩ := (P.marking b).surjective x
    exact (P.pairing b m n m n).trans (by
      simp only [mul_comm (m _), sub_self, mul_zero, Finset.sum_const_zero])
  let q := Q₀.baseChange ℂ
  have hiso : ∀ u ∈ F₀, ∀ v ∈ F₀, q u v = 0 := by
    intro u hu v hv
    obtain ⟨⟨x, y⟩, rfl⟩ := S.surjective u
    obtain ⟨⟨x', y'⟩, rfl⟩ := S.surjective v
    rw [hq]
    change (∑ i, (d i * x i * y' i - y i * (d i * x' i))) = 0
    rw [Finset.sum_sub_distrib]
    have hleft : (∑ i, d i * x i * y' i) = -(∑ i, ∑ j, y' i * Ω i j * y j) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hF x y hu i, neg_mul]
      congr 1
      simp only [M, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hright : (∑ i, y i * (d i * x' i)) = -(∑ i, ∑ j, y i * Ω i j * y' j) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hF x' y' hv i, mul_neg]
      congr 1
      simp only [M, Finset.mul_sum, mul_assoc]
    rw [hleft, hright, theta_cross_symm (fun i j ↦ Ω i j) (P.symmetric b) y' y, sub_self]
  have hpos : ∀ u ∈ F₀, u ≠ 0 → 0 < (Complex.I * q u (b2_conj Λ u)).re := by
    intro u hu hneq
    obtain ⟨⟨x, y⟩, rfl⟩ := S.surjective u
    have hyn : y ≠ 0 := by
      intro hy
      apply hneq
      have hx : x = 0 := by
        funext i
        have hd : d i ≠ 0 := by
          change (P.degree i : ℂ) ≠ 0
          exact_mod_cast (P.degree_pos i).ne'
        have hh := hF x y hu i
        simp only [hy, M, Pi.zero_apply, mul_zero, Finset.sum_const_zero, neg_zero] at hh
        exact (mul_eq_zero.mp hh).resolve_left hd
      rw [hx, hy]
      exact map_zero S
    have hdu (i : Fin g) : d i * starRingEnd ℂ (x i) = -starRingEnd ℂ (M y i) := by
      have hi := congrArg (starRingEnd ℂ) (hF x y hu i)
      simpa only [map_mul, map_neg, d, map_natCast] using hi
    rw [hconj, hq]
    change 0 < (Complex.I * ∑ i, (d i * x i * starRingEnd ℂ (y i) -
      y i * (d i * starRingEnd ℂ (x i)))).re
    have hi (i : Fin g) :
        (Complex.I * (-M y i * starRingEnd ℂ (y i) - y i * -starRingEnd ℂ (M y i))).re =
          2 * ((y i).re * (M y i).im - (y i).im * (M y i).re) := by
      simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.I_re,
        Complex.I_im, Complex.neg_re, Complex.neg_im, Complex.conj_re, Complex.conj_im]
      ring
    rw [Finset.mul_sum, Complex.re_sum]
    have hs : (∑ i, (Complex.I * (d i * x i * starRingEnd ℂ (y i) -
          y i * (d i * starRingEnd ℂ (x i)))).re) =
        2 * ∑ i, ((y i).re * (M y i).im - (y i).im * (M y i).re) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hF x y hu i, hdu i, hi i]
    rw [hs]
    let yr : Fin g → ℝ := fun i ↦ (y i).re
    let yi : Fin g → ℝ := fun i ↦ (y i).im
    let X : Fin g → Fin g → ℝ := fun i j ↦ (Ω i j).re
    let Y : Fin g → Fin g → ℝ := fun i j ↦ (Ω i j).im
    have hcalc :
        (∑ i, ((y i).re * (M y i).im - (y i).im * (M y i).re)) =
          (∑ i, ∑ j, yr i * Y i j * yr j) + ∑ i, ∑ j, yi i * Y i j * yi j := by
      have hterm (i : Fin g) :
          (y i).re * (M y i).im - (y i).im * (M y i).re =
            (∑ j, yr i * X i j * yi j) - (∑ j, yi i * X i j * yr j) +
              (∑ j, yr i * Y i j * yr j) + (∑ j, yi i * Y i j * yi j) := by
        simp only [M, Complex.re_sum, Complex.im_sum, Complex.mul_re, Complex.mul_im,
          Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by unfold yr yi X Y; ring
      simp only [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      rw [theta_cross_symm X (fun i j ↦ congrArg Complex.re (P.symmetric b i j)) yr yi,
        sub_self, zero_add]
    rw [hcalc]
    have hyri : yr ≠ 0 ∨ yi ≠ 0 := by
      by_contra hn
      push_neg at hn
      apply hyn
      funext i
      apply Complex.ext
      · exact congrFun hn.1 i
      · exact congrFun hn.2 i
    have hnonneg (t : Fin g → ℝ) : 0 ≤ ∑ i, ∑ j, t i * Y i j * t j := by
      by_cases ht : t = 0
      · simp [ht]
      · exact (P.positive b t ht).le
    rcases hyri with hr | hi
    · have hp := P.positive b yr hr
      linarith [hnonneg yi]
    · have hp := P.positive b yi hi
      linarith [hnonneg yr]
  refine ⟨?_, halt, hiso, hpos⟩
  have hinf : F₀ ⊓ b2_conjSubmodule Λ F₀ = ⊥ := by
    apply (Submodule.eq_bot_iff _).mpr
    intro x hx
    by_contra hn
    have hp := hpos x hx.1 hn
    rw [hiso x hx.1 _ (b2a_conj_mem_of_mem_conjSubmodule hx.2), mul_zero, Complex.zero_re] at hp
    exact (lt_irrefl 0 hp)
  have hV : Module.finrank ℂ V = 2 * g := by
    rw [← S.finrank_eq, Module.finrank_prod]
    simp only [U₀, Module.finrank_fin_fun]
    omega
  have hquo : Module.finrank ℂ (V ⧸ F₀) = g := by
    rw [(P.coord b).finrank_eq, Module.finrank_fin_fun]
  have hFdim : Module.finrank ℂ F₀ = g := by
    have h := Submodule.finrank_quotient_add_finrank F₀
    change Module.finrank ℂ (V ⧸ F₀) + Module.finrank ℂ F₀ = Module.finrank ℂ V at h
    omega
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq F₀ (b2_conjSubmodule Λ F₀)
  rw [hinf, finrank_bot, add_zero, b2a_finrank_conjSubmodule] at hdim
  have hfull : Module.finrank ℂ ↥(F₀ ⊔ b2_conjSubmodule Λ F₀) = Module.finrank ℂ V := by
    rw [hdim, hFdim, hV]
    omega
  have htop : F₀ ⊔ b2_conjSubmodule Λ F₀ = ⊤ := Submodule.eq_top_of_finrank_eq hfull
  exact ⟨disjoint_iff.mpr hinf, codisjoint_iff.mpr htop⟩

#print axioms appell_humbert_normalized_aux
#print axioms normalized_theta_fourier_span_aux
#print axioms normalized_periods_riemann_form_aux

end RelativeTorusThetaSections

end HodgeLean.Foundations.Program
