module

public import HodgeLean.Foundations.Program.ThetaFrameRankLower
public import HodgeLean.Foundations.Program.ThetaFrameRankUpperDefs

/-! # Theta sections in classical coordinates

For a Riemann form with a symplectic frame `b` of type `D` (all `D j ≠ 0`), the vectors
`μ j = b5_lattice (b (j, 1))` span a Lagrangian real subspace of the cover, which is totally real
by positivity of `H`, so they form a complex basis. In the coordinates `w` with `z = Σ w_j μ_j`,
multiplying a `k`-th power theta section by `exp (−(kπ/2) β(w, w) − 2πi c·w)`, where
`β(v, w) = Σ v_i H(μ_i, μ_l) w_l` and `c_j = k ρ(b (j, 1)) / 2` (`ρ` the integral refinement of the
semicharacter), gives a classical theta function of level `k D`. -/

@[expose] public noncomputable section

open scoped TensorProduct

namespace HodgeLean.Foundations.Program

namespace ThetaFrameClassical

variable (Λ : Type*) [AddCommGroup Λ] [Module.Finite ℤ Λ] [Module.Free ℤ Λ]
    (F : Submodule ℂ (ℂ ⊗[ℤ] Λ)) (hF : b2_IsWeightOne Λ F) (Q : LinearMap.BilinForm ℤ Λ)

/-- The Hermitian pairing is additive over finite sums in its first argument.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), §2.1;
`b52_H_real_bilinear`. -/
theorem H_sum_left {α : Type*} (s : Finset α) (v : α → b5_V Λ F) (w : b5_V Λ F) :
    b5_H Λ F hF Q (∑ a ∈ s, v a) w = ∑ a ∈ s, b5_H Λ F hF Q (v a) w := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [b5_H]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, (b52_H_real_bilinear Λ F hF Q).add_left, ih]

/-- Expansion of the pairing of a complex combination against a vector.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), §2.1. -/
theorem H_comb_left {ι : Type*} [Fintype ι] (μ : ι → b5_V Λ F) (t : ι → ℂ) (w : b5_V Λ F) :
    b5_H Λ F hF Q (∑ i, t i • μ i) w = ∑ i, star (t i) * b5_H Λ F hF Q (μ i) w := by
  rw [H_sum_left]
  exact Finset.sum_congr rfl fun i _ ↦ b52_H_smul_left Λ F hF Q (t i) (μ i) w

/-- Expansion of the pairing of a vector against a complex combination.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), §2.1. -/
theorem H_comb_right {ι : Type*} [Fintype ι] (z : b5_V Λ F) (μ : ι → b5_V Λ F) (t : ι → ℂ) :
    b5_H Λ F hF Q z (∑ i, t i • μ i) = ∑ i, t i * b5_H Λ F hF Q z (μ i) := by
  rw [ThetaFrameRankLower.H_sum_right]
  exact Finset.sum_congr rfl fun i _ ↦ b52_H_smul_right Λ F hF Q (t i) z (μ i)

/-- A scalar identity: for real `r`, `t̄ r − t r = 2i · Im (t̄ r)`.
Source: elementary. -/
theorem star_mul_sub_mul (t r : ℂ) (hr : r.im = 0) :
    star t * r - t * r = 2 * Complex.I * ((star t * r).im : ℂ) := by
  apply Complex.ext
  · simp only [Complex.sub_re, Complex.mul_re, Complex.star_def, Complex.conj_re,
      Complex.conj_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat, hr]
    ring
  · simp only [Complex.sub_im, Complex.mul_re, Complex.star_def, Complex.conj_re,
      Complex.conj_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat, hr]
    ring

/-- The pairing of a complex combination of the `μ i` against `μ l`, minus its complex-bilinear
counterpart, is `2i` times its imaginary part, when the `H(μ i, μ l)` are real.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), §3.1 (the classical
factor), citation not checked against the text. -/
theorem H_comb_sub_bilin {ι : Type*} [Fintype ι] (μ : ι → b5_V Λ F)
    (hS : ∀ i l, (b5_H Λ F hF Q (μ i) (μ l)).im = 0) (t : ι → ℂ) (l : ι) :
    b5_H Λ F hF Q (∑ i, t i • μ i) (μ l) - ∑ i, t i * b5_H Λ F hF Q (μ i) (μ l) =
      2 * Complex.I * ((b5_H Λ F hF Q (∑ i, t i • μ i) (μ l)).im : ℂ) := by
  rw [H_comb_left, ← Finset.sum_sub_distrib, Complex.im_sum, Complex.ofReal_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ star_mul_sub_mul (t i) _ (hS i l)

/-- The complex-bilinear form with matrix `S`.
Source: elementary. -/
def bilin {ι : Type*} [Fintype ι] (S : ι → ι → ℂ) (v w : ι → ℂ) : ℂ :=
  ∑ i, v i * ∑ l, S i l * w l

/-- Expansion of the quadratic form of a symmetric matrix at a sum.
Source: elementary. -/
theorem bilin_add_self {ι : Type*} [Fintype ι] (S : ι → ι → ℂ) (hS : ∀ i l, S i l = S l i)
    (w v : ι → ℂ) :
    bilin S (w + v) (w + v) = bilin S w w + 2 * bilin S v w + bilin S v v := by
  have hcross : bilin S w v = bilin S v w := by
    unfold bilin
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    rw [hS l i]
    ring
  have hexp : bilin S (w + v) (w + v) = bilin S w w + bilin S w v + bilin S v w + bilin S v v := by
    unfold bilin
    simp only [Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
    ring
  rw [hexp, hcross]
  ring

/-- The bilinear form at a standard basis vector on the left.
Source: elementary. -/
theorem bilin_single {ι : Type*} [Fintype ι] [DecidableEq ι] (S : ι → ι → ℂ) (j : ι)
    (w : ι → ℂ) : bilin S (Pi.single j 1) w = ∑ l, S j l * w l := by
  unfold bilin
  simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]

/-- The bilinear form with the roles of the summation indices exchanged.
Source: elementary. -/
theorem bilin_swap {ι : Type*} [Fintype ι] (S : ι → ι → ℂ) (v w : ι → ℂ) :
    bilin S v w = ∑ l, w l * ∑ i, v i * S i l := by
  unfold bilin
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- A `k`-th power of the B5 factor as a single exponential.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), §2.2; `b5_factor`. -/
theorem factor_pow (l : Λ) (z : b5_V Λ F) (k : ℕ) :
    b5_factor Λ F hF Q l z ^ k =
      Complex.exp ((k : ℂ) * (Real.pi * b5_H Λ F hF Q (b5_lattice Λ F l) z +
      (Real.pi / 2) * b5_H Λ F hF Q (b5_lattice Λ F l) (b5_lattice Λ F l)) +
      (k : ℂ) * Real.pi * (b5_refinement Λ Q l : ℂ) * Complex.I) := by
  unfold b5_factor b5_chi
  rw [mul_pow, Circle.coe_exp, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  push_cast
  ring

include hF in
/-- The vectors `b5_lattice (b (j, 1))` of a symplectic frame are complex linearly independent:
they span a Lagrangian real subspace, which positivity makes totally real.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), §3.1 (Lemma on the
decomposition `V = V₁ ⊕ V₂` for a Lagrangian `V₂`), citation not checked against the text. -/
theorem lagrangian_linearIndependent {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hQ : b2_IsRiemannForm Λ F Q) (b : Module.Basis (ι × Fin 2) ℤ Λ) (D : ι → ℤ)
    (hb₁ : ∀ l j, Q l (b (j, 1)) = D j * b.repr l (j, 0)) :
    LinearIndependent ℂ (fun j ↦ b5_lattice Λ F (b (j, 1))) := by
  classical
  obtain ⟨c, hc⟩ := ThetaFrameRankLower.lattice_basis_real Λ F hF b
  have hreal : LinearIndependent ℝ (fun j ↦ b5_lattice Λ F (b (j, 1))) := by
    have h := c.linearIndependent.comp (fun j : ι ↦ (j, (1 : Fin 2)))
      (fun a a' h ↦ (Prod.mk.inj h).1)
    convert h using 1
    funext j
    exact (hc (j, 1)).symm
  have hsmul : ∀ (r : ℝ) (x : b5_V Λ F), r • x = (r : ℂ) • x := fun r x ↦ by
    funext i
    simp [Complex.real_smul]
  have hQμ : ∀ i l, Q (b (i, 1)) (b (l, 1)) = 0 := by
    intro i l
    rw [hb₁, Module.Basis.repr_self, Finsupp.single_apply]
    simp
  rw [Fintype.linearIndependent_iff]
  intro g hg
  let u : b5_V Λ F := ∑ i, ((g i).re : ℂ) • b5_lattice Λ F (b (i, 1))
  let v : b5_V Λ F := ∑ i, ((g i).im : ℂ) • b5_lattice Λ F (b (i, 1))
  have huv : u + Complex.I • v = 0 := by
    rw [← hg]
    simp only [u, v, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_smul, ← add_smul]
    congr 1
    rw [mul_comm]
    exact Complex.re_add_im (g i)
  have him : (b5_H Λ F hF Q v u).im = 0 := by
    simp only [v]
    rw [H_sum_left, Complex.im_sum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [ThetaFrameRankLower.im_H_ofReal_smul_left, ThetaFrameRankLower.im_H_lattice_sum Λ F hF Q hQ]
    simp [hQμ]
  have hu : u = (-Complex.I) • v := by
    rw [neg_smul]
    exact eq_neg_of_add_eq_zero_left huv
  have hvv : (b5_H Λ F hF Q v v).re = 0 := by
    rw [hu, b52_H_smul_right] at him
    simpa using him
  have hv0 : v = 0 := by
    by_contra hne
    have := b5_positive Λ F hF Q hQ v hne
    linarith
  have hu0 : u = 0 := by rw [hu, hv0, smul_zero]
  have hre := Fintype.linearIndependent_iff.mp hreal (fun i ↦ (g i).re) (by
    rw [← hu0]
    exact Finset.sum_congr rfl fun i _ ↦ hsmul _ _)
  have him' := Fintype.linearIndependent_iff.mp hreal (fun i ↦ (g i).im) (by
    rw [← hv0]
    exact Finset.sum_congr rfl fun i _ ↦ hsmul _ _)
  intro i
  exact Complex.ext (hre i) (him' i)

include hF in
/-- The cover has complex dimension `|ι|` when `Λ` has a basis indexed by `ι × Fin 2`.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), §1.1;
`b2_two_mul_finrank`. -/
theorem card_eq_finrank {ι : Type*} [Fintype ι] (b : Module.Basis (ι × Fin 2) ℤ Λ) :
    Fintype.card ι = Module.finrank ℂ (b5_V Λ F) := by
  have h := b2_two_mul_finrank F hF
  rw [Module.finrank_eq_card_basis b, Fintype.card_prod, Fintype.card_fin] at h
  rw [show Module.finrank ℂ (b5_V Λ F) = Module.finrank ℂ ((ℂ ⊗[ℤ] Λ) ⧸ F) from
    Module.finrank_fin_fun ℂ]
  omega

end ThetaFrameClassical

/-- **Theta sections in classical coordinates** (filled form of `b5_sections_classicalTheta`; only
the half `hb₁` of the frame condition is used, and no sign or nonvanishing condition on `k`, `D`).
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), §3.1 (the classical
factor of automorphy) and §3.2, citation not checked against the text. -/
theorem b5_sections_classicalTheta_of_frame {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Λ : Type*) [AddCommGroup Λ] [Module.Finite ℤ Λ] [Module.Free ℤ Λ]
    (F : Submodule ℂ (ℂ ⊗[ℤ] Λ)) (hF : b2_IsWeightOne Λ F)
    (Q : LinearMap.BilinForm ℤ Λ) (hQ : b2_IsRiemannForm Λ F Q)
    (b : Module.Basis (ι × Fin 2) ℤ Λ) (D : ι → ℤ)
    (hb₁ : ∀ l j, Q l (b (j, 1)) = D j * b.repr l (j, 0)) (k : ℕ) :
    ∃ (τ : ι → ι → ℂ) (C : ι → ℂ)
      (L : b5_sections Λ F hF Q k →ₗ[ℂ] classicalThetaSpace τ (fun j ↦ (k : ℤ) * D j) C),
      Function.Injective L := by
  classical
  -- the Lagrangian basis
  let μ : ι → b5_V Λ F := fun j ↦ b5_lattice Λ F (b (j, 1))
  let lam : ι → b5_V Λ F := fun j ↦ b5_lattice Λ F (b (j, 0))
  have hli : LinearIndependent ℂ μ :=
    ThetaFrameClassical.lagrangian_linearIndependent Λ F hF Q hQ b D hb₁
  have hspan : Submodule.span ℂ (Set.range μ) = ⊤ :=
    hli.span_eq_top_of_card_eq_finrank' (ThetaFrameClassical.card_eq_finrank Λ F hF b)
  have hsurj : ∀ z : b5_V Λ F, ∃ t : ι → ℂ, ∑ i, t i • μ i = z := fun z ↦
    (Submodule.mem_span_range_iff_exists_fun ℂ).1 (hspan ▸ Submodule.mem_top)
  choose τ hτ using fun j ↦ hsurj (lam j)
  have hrepr : ∀ (p q : ι × Fin 2), (b.repr (b p) q : ℤ) = if p = q then 1 else 0 := by
    intro p q
    rw [Module.Basis.repr_self, Finsupp.single_apply]
  -- the Gram matrix of the Lagrangian basis
  let S : ι → ι → ℂ := fun i l ↦ b5_H Λ F hF Q (μ i) (μ l)
  have hSim : ∀ i l, (S i l).im = 0 := by
    intro i l
    change (b5_H Λ F hF Q (b5_lattice Λ F (b (i, 1))) (b5_lattice Λ F (b (l, 1)))).im = 0
    rw [b5_imaginary_lattice Λ F hF Q hQ, hb₁, hrepr]
    simp
  have hSsymm : ∀ i l, S i l = S l i := by
    intro i l
    change b5_H Λ F hF Q (μ i) (μ l) = b5_H Λ F hF Q (μ l) (μ i)
    rw [← b5_hermitian Λ F hF Q hQ (μ i) (μ l), Complex.star_def,
      Complex.conj_eq_iff_im.mpr (hSim l i)]
  -- the coordinate map
  let φ : (ι → ℂ) →ₗ[ℂ] b5_V Λ F :=
    { toFun := fun w ↦ ∑ i, w i • μ i
      map_add' := fun w v ↦ by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun a w ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply] }
  have hφ : ∀ w, φ w = ∑ i, w i • μ i := fun _ ↦ rfl
  have hφsingle : ∀ j, φ (Pi.single j 1) = μ j := by
    intro j
    rw [hφ]
    simp only [Pi.single_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
  have hφτ : ∀ j, φ (τ j) = lam j := fun j ↦ hτ j
  have hφdiff : Differentiable ℂ φ := (LinearMap.toContinuousLinearMap φ).differentiable
  -- the normalizing exponent
  let c : ι → ℝ := fun i ↦ (k : ℝ) * (b5_refinement Λ Q (b (i, 1)) : ℝ) / 2
  let P : (ι → ℂ) → ℂ := fun w ↦ -((k : ℂ) * Real.pi / 2) * ThetaFrameClassical.bilin S w w -
    2 * Real.pi * Complex.I * ∑ i, (c i : ℂ) * w i
  have hP : Differentiable ℂ P := by
    have hcoord : ∀ i, Differentiable ℂ (fun w : ι → ℂ ↦ w i) := fun i ↦
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι ↦ ℂ) i).differentiable
    unfold P ThetaFrameClassical.bilin
    fun_prop
  have hPadd : ∀ w v, P (w + v) = P w - (k : ℂ) * Real.pi * ThetaFrameClassical.bilin S v w -
      ((k : ℂ) * Real.pi / 2) * ThetaFrameClassical.bilin S v v -
      2 * Real.pi * Complex.I * ∑ i, (c i : ℂ) * v i := by
    intro w v
    have hc : ∑ i, (c i : ℂ) * (w + v) i = ∑ i, (c i : ℂ) * w i + ∑ i, (c i : ℂ) * v i := by
      simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
    simp only [P]
    rw [ThetaFrameClassical.bilin_add_self S hSsymm, hc]
    ring
  -- the multipliers
  let K : ι → ℂ := fun j ↦ -((k : ℂ) * Real.pi / 2) * ThetaFrameClassical.bilin S (τ j) (τ j) -
    2 * Real.pi * Complex.I * ∑ i, (c i : ℂ) * τ j i +
    (k : ℂ) * ((Real.pi / 2) * b5_H Λ F hF Q (lam j) (lam j)) +
    (k : ℂ) * Real.pi * (b5_refinement Λ Q (b (j, 0)) : ℂ) * Complex.I
  -- the key identity along the `b (j, 0)`
  have hkey : ∀ j w, b5_H Λ F hF Q (lam j) (φ w) - ThetaFrameClassical.bilin S (τ j) w =
      2 * Complex.I * (D j : ℂ) * w j := by
    intro j w
    rw [ThetaFrameClassical.bilin_swap, hφ, ThetaFrameClassical.H_comb_right,
      ← Finset.sum_sub_distrib]
    have hterm : ∀ l, w l * b5_H Λ F hF Q (lam j) (μ l) - w l * ∑ i, τ j i * S i l =
        w l * (2 * Complex.I * (((D l : ℝ) * (if (j, (0 : Fin 2)) = (l, 0) then 1 else 0) : ℝ)
          : ℂ)) := by
      intro l
      rw [← mul_sub]
      congr 1
      have h1 := ThetaFrameClassical.H_comb_sub_bilin Λ F hF Q μ hSim (τ j) l
      rw [hτ j] at h1
      rw [h1]
      congr 2
      change (b5_H Λ F hF Q (b5_lattice Λ F (b (j, 0))) (b5_lattice Λ F (b (l, 1)))).im = _
      rw [b5_imaginary_lattice Λ F hF Q hQ, hb₁, hrepr]
      push_cast
      ring
    rw [Finset.sum_congr rfl fun l _ ↦ hterm l]
    rw [Finset.sum_eq_single j]
    · simp only [ite_true, mul_one]
      push_cast
      ring
    · intro l _ hlj
      have hne : (j, (0 : Fin 2)) ≠ (l, 0) := fun h ↦ hlj (Prod.mk.inj h).1.symm
      simp only [hne, ite_false, mul_zero, Complex.ofReal_zero]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  -- the linear map
  let G : b5_sections Λ F hF Q k → (ι → ℂ) → ℂ := fun f w ↦ Complex.exp (P w) * f.val (φ w)
  have hGmem : ∀ f,
      G f ∈ classicalThetaSpace τ (fun j ↦ (k : ℤ) * D j) (fun j ↦ Complex.exp (K j)) := by
    intro f
    refine ⟨hP.cexp.mul (f.property.1.comp hφdiff), ?_, ?_⟩
    · intro j w
      change Complex.exp (P (w + Pi.single j 1)) * f.val (φ (w + Pi.single j 1)) =
        Complex.exp (P w) * f.val (φ w)
      rw [map_add, hφsingle]
      change Complex.exp (P (w + Pi.single j 1)) *
        f.val (φ w + b5_lattice Λ F (b (j, 1))) = _
      rw [f.property.2, ThetaFrameClassical.factor_pow, ← mul_assoc, ← Complex.exp_add]
      congr 2
      rw [hPadd, ThetaFrameClassical.bilin_single, ThetaFrameClassical.bilin_single]
      have hHμ : b5_H Λ F hF Q (b5_lattice Λ F (b (j, 1))) (φ w) = ∑ l, S j l * w l := by
        rw [hφ, ThetaFrameClassical.H_comb_right]
        exact Finset.sum_congr rfl fun l _ ↦ mul_comm _ _
      have hcs : ∑ i, (c i : ℂ) * (Pi.single j 1 : ι → ℂ) i = c j := by
        simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
          Finset.mem_univ, ite_true]
      have hSjj : ∑ l, S j l * (Pi.single j 1 : ι → ℂ) l =
          b5_H Λ F hF Q (b5_lattice Λ F (b (j, 1))) (b5_lattice Λ F (b (j, 1))) := by
        simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
          Finset.mem_univ, ite_true]
        rfl
      rw [hHμ, hcs, hSjj]
      simp only [c]
      push_cast
      ring
    · intro j w
      change Complex.exp (P (w + τ j)) * f.val (φ (w + τ j)) =
        Complex.exp (K j) *
          Complex.exp (2 * Real.pi * Complex.I * (((k : ℤ) * D j : ℤ) : ℂ) * w j) *
          (Complex.exp (P w) * f.val (φ w))
      rw [map_add, hφτ]
      change Complex.exp (P (w + τ j)) * f.val (φ w + b5_lattice Λ F (b (j, 0))) = _
      rw [f.property.2, ThetaFrameClassical.factor_pow, ← mul_assoc, ← Complex.exp_add,
        ← Complex.exp_add, ← mul_assoc (Complex.exp _) (Complex.exp (P w)), ← Complex.exp_add]
      congr 2
      rw [hPadd]
      have hk' := hkey j w
      simp only [K]
      push_cast
      linear_combination ((k : ℂ) * Real.pi) * hk'
  let L : b5_sections Λ F hF Q k →ₗ[ℂ]
      classicalThetaSpace τ (fun j ↦ (k : ℤ) * D j) (fun j ↦ Complex.exp (K j)) :=
    { toFun := fun f ↦ ⟨G f, hGmem f⟩
      map_add' := fun f g ↦ by
        apply Subtype.ext
        funext w
        change Complex.exp (P w) * (f.val (φ w) + g.val (φ w)) =
          Complex.exp (P w) * f.val (φ w) + Complex.exp (P w) * g.val (φ w)
        ring
      map_smul' := fun a f ↦ by
        apply Subtype.ext
        funext w
        change Complex.exp (P w) * (a * f.val (φ w)) = a * (Complex.exp (P w) * f.val (φ w))
        ring }
  refine ⟨τ, fun j ↦ Complex.exp (K j), L, ?_⟩
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro f hf
  apply Subtype.ext
  funext z
  obtain ⟨t, rfl⟩ := hsurj z
  have h := congrFun (congrArg Subtype.val hf) t
  change Complex.exp (P t) * f.val (φ t) = 0 at h
  exact (mul_eq_zero.mp h).resolve_left (Complex.exp_ne_zero _)

end HodgeLean.Foundations.Program

#print axioms HodgeLean.Foundations.Program.ThetaFrameClassical.lagrangian_linearIndependent
#print axioms HodgeLean.Foundations.Program.b5_sections_classicalTheta_of_frame
