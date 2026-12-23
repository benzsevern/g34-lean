module

public import HodgeLean.Foundations.Program.VariationHodgeFibre

@[expose] public section

/-!
# The weight-one period domain as Siegel space: linear algebra

Track E1, stage BOR. Let `Q` be a nondegenerate alternating rational form on `W`,
with complexification `Q_ℂ` on `V = ℂ ⊗ W` and complex conjugation `σ = sigmaQ W`. A point of the
weight-one period domain (Siegel space `𝔥_g`) is a subspace `F ⊆ V` with `V = F ⊕ σF`,
`Q_ℂ(F, F) = 0` and `h(x) = Re (i Q_ℂ(x, σx)) > 0` on `F ∖ 0` (`e1bor_IsSiegelPoint`); this is
D1's polarized Hodge filtration of weight one, step `F¹`. A **real Lagrangian** is a
`σ`-stable `Q_ℂ`-isotropic subspace of half dimension (`e1bor_IsRealLagrangian`).

* The **Hodge norm** `K_F(x) = h(x¹) - h(x⁰)`, for `x = x¹ + x⁰ ∈ F ⊕ σF`
  (`e1bor_hodgeNorm`), is positive definite, `K_F(c x) = |c|² K_F(x)`, and
  `K_F(a + i b) = K_F(a) + K_F(b)` for real `a`, `b`.
* Every Siegel point is a complement of every real Lagrangian `L`. For a real vector `v` and the
  decomposition `v = v_F + v_L`, the number `Q_ℂ(v, v_F)` has imaginary part `h(v_F) / 2`, which
  is positive when `v ∉ L` and at most `K_F(v)`, with equality when `L` contains `σa - a`, where
  `a = v¹` (`e1bor_im_siegelFun_le`, `e1bor_im_siegelFun_eq`). So `F ↦ Q_ℂ(v, v_F)` maps Siegel
  space to `ℍ`; these are the functions of the Carathéodory pseudodistance used in stage BOR.
* Every `σ`-stable isotropic subspace lies in a real Lagrangian
  (`e1bor_exists_realLagrangian`).

All statements are pure linear algebra over `ℚ`, `ℂ` and complex conjugation.
-/

noncomputable section

open scoped TensorProduct ComplexConjugate
open Module

namespace HodgeLean.Foundations.Program

open HodgeBlocks

variable {W : Type*} [AddCommGroup W] [Module ℚ W]

section Basic

/-- The real part of `i Q_ℂ(x, σx)`: the Hermitian form whose positivity on `F¹` is the second
Hodge--Riemann relation in weight one.
Source: Griffiths, *Periods of integrals on algebraic manifolds I*, Amer. J. Math. 90 (1968),
§2; Birkenhake--Lange, *Complex Abelian Varieties*, §4.2. -/
def e1bor_hq (Q : LinearMap.BilinForm ℚ W) (x : ℂ ⊗[ℚ] W) : ℝ :=
  (Complex.I * Q.baseChange ℂ x (sigmaQ W x)).re

example (Q : LinearMap.BilinForm ℚ W) : e1bor_hq Q 0 = 0 := by simp [e1bor_hq]

variable {Q : LinearMap.BilinForm ℚ W}

theorem e1bor_qc_antisymm (hQ : ∀ x y, Q x y = -Q y x) (x y : ℂ ⊗[ℚ] W) :
    Q.baseChange ℂ x y = -Q.baseChange ℂ y x := by
  have h := d1hs_baseChange_symm (n := 1) (Q := Q) (fun x y ↦ by simpa using hQ x y) x y
  simpa using h

theorem e1bor_qc_self (hQ : ∀ x y, Q x y = -Q y x) (x : ℂ ⊗[ℚ] W) :
    Q.baseChange ℂ x x = 0 := by
  have h := e1bor_qc_antisymm hQ x x
  have : (2 : ℂ) * Q.baseChange ℂ x x = 0 := by linear_combination h
  simpa using this

theorem e1bor_qc_sigma (x y : ℂ ⊗[ℚ] W) :
    Q.baseChange ℂ (sigmaQ W x) (sigmaQ W y) = conj (Q.baseChange ℂ x y) :=
  d1hs_baseChange_sigmaQ Q x y

theorem e1bor_re_I_conj (w : ℂ) : (Complex.I * conj w).re = -(Complex.I * w).re := by
  simp [Complex.mul_re]

theorem e1bor_re_cross (hQ : ∀ x y, Q x y = -Q y x) (x y : ℂ ⊗[ℚ] W) :
    (Complex.I * Q.baseChange ℂ y (sigmaQ W x)).re =
      (Complex.I * Q.baseChange ℂ x (sigmaQ W y)).re := by
  have h1 : Q.baseChange ℂ y (sigmaQ W x) = -conj (Q.baseChange ℂ x (sigmaQ W y)) := by
    rw [e1bor_qc_antisymm hQ, ← e1bor_qc_sigma, sigmaQ_involutive]
  rw [h1, mul_neg, Complex.neg_re, e1bor_re_I_conj, neg_neg]

theorem e1bor_hq_add (hQ : ∀ x y, Q x y = -Q y x) (x y : ℂ ⊗[ℚ] W) :
    e1bor_hq Q (x + y) = e1bor_hq Q x + e1bor_hq Q y +
      2 * (Complex.I * Q.baseChange ℂ x (sigmaQ W y)).re := by
  have hc := e1bor_re_cross hQ x y
  simp only [e1bor_hq, map_add, LinearMap.add_apply, mul_add, Complex.add_re] at hc ⊢
  linarith

theorem e1bor_hq_smul (c : ℂ) (x : ℂ ⊗[ℚ] W) :
    e1bor_hq Q (c • x) = Complex.normSq c * e1bor_hq Q x := by
  simp only [e1bor_hq, LinearMap.map_smulₛₗ, map_smul, LinearMap.smul_apply, smul_eq_mul]
  rw [show Complex.I * ((starRingEnd ℂ) c * (c * Q.baseChange ℂ x (sigmaQ W x))) =
      (c * (starRingEnd ℂ) c) * (Complex.I * Q.baseChange ℂ x (sigmaQ W x)) by ring,
    Complex.mul_conj, Complex.re_ofReal_mul]

theorem e1bor_hq_neg (x : ℂ ⊗[ℚ] W) : e1bor_hq Q (-x) = e1bor_hq Q x := by
  rw [← neg_one_smul ℂ x, e1bor_hq_smul]; simp

theorem e1bor_hq_sigma (hQ : ∀ x y, Q x y = -Q y x) (x : ℂ ⊗[ℚ] W) :
    e1bor_hq Q (sigmaQ W x) = -e1bor_hq Q x := by
  simp only [e1bor_hq, sigmaQ_involutive]
  rw [e1bor_qc_antisymm hQ, mul_neg, Complex.neg_re]

theorem e1bor_real_add_smul {a b : ℂ ⊗[ℚ] W} (ha : sigmaQ W a = a) (hb : sigmaQ W b = b)
    (s : ℝ) : sigmaQ W (a + (s : ℂ) • b) = a + (s : ℂ) • b := by
  rw [map_add, LinearMap.map_smulₛₗ, ha, hb, Complex.conj_ofReal]

end Basic

section Siegel

variable (Q : LinearMap.BilinForm ℚ W)

/-- A point of the weight-one period domain (Siegel space): `V = F ⊕ σF`, `F` is
`Q_ℂ`-isotropic, and `Re (i Q_ℂ(x, σx)) > 0` on `F ∖ 0`.
Source: Siegel, *Symplectic geometry*, Amer. J. Math. 65 (1943), §1; Griffiths, Amer. J. Math. 90
(1968), §2 (Hodge--Riemann relations); Birkenhake--Lange, *Complex Abelian Varieties*, §8.1. -/
structure e1bor_IsSiegelPoint (F : Submodule ℂ (ℂ ⊗[ℚ] W)) : Prop where
  isCompl : IsCompl F (F.map (sigmaQ W))
  isotropic : ∀ x ∈ F, ∀ y ∈ F, Q.baseChange ℂ x y = 0
  pos : ∀ x ∈ F, x ≠ 0 → 0 < e1bor_hq Q x

example (F : Submodule ℂ (ℂ ⊗[ℚ] W)) (h : e1bor_IsSiegelPoint Q F) :
    IsCompl F (F.map (sigmaQ W)) :=
  h.isCompl

/-- A real Lagrangian: a `σ`-stable, `Q_ℂ`-isotropic subspace of half the dimension.
Source: Siegel, Amer. J. Math. 65 (1943), §1; McDuff--Salamon, *Introduction to Symplectic
Topology*, §2.3 (Lagrangian subspaces). -/
structure e1bor_IsRealLagrangian (L : Submodule ℂ (ℂ ⊗[ℚ] W)) : Prop where
  sigma_mem : ∀ x ∈ L, sigmaQ W x ∈ L
  isotropic : ∀ x ∈ L, ∀ y ∈ L, Q.baseChange ℂ x y = 0
  finrank : 2 * finrank ℂ L = finrank ℂ (ℂ ⊗[ℚ] W)

example : e1bor_IsRealLagrangian (0 : LinearMap.BilinForm ℚ (Fin 0 → ℚ)) ⊥ :=
  ⟨by simp, by simp, by simp⟩

variable {Q}

theorem e1bor_proj_eq {p q : Submodule ℂ (ℂ ⊗[ℚ] W)} (h : IsCompl p q) {v x y : ℂ ⊗[ℚ] W}
    (hx : x ∈ p) (hy : y ∈ q) (hv : v = x + y) : p.projection q h v = x := by
  rw [hv, map_add, Submodule.projection_apply_of_mem_left h hx,
    Submodule.projection_apply_of_mem_right h hy, add_zero]

theorem e1bor_sub_proj_mem {p q : Submodule ℂ (ℂ ⊗[ℚ] W)} (h : IsCompl p q) (v : ℂ ⊗[ℚ] W) :
    v - p.projection q h v ∈ q := by
  have := Submodule.projection_add_projection_eq_self h v
  rw [show v - p.projection q h v = q.projection p h.symm v from
    sub_eq_iff_eq_add'.mpr this.symm]
  exact Submodule.projection_apply_mem _ _

theorem e1bor_sigma_mem_map {F : Submodule ℂ (ℂ ⊗[ℚ] W)} {x : ℂ ⊗[ℚ] W} (hx : x ∈ F) :
    sigmaQ W x ∈ F.map (sigmaQ W) :=
  Submodule.mem_map_of_mem hx

theorem e1bor_mem_map_sigma {F : Submodule ℂ (ℂ ⊗[ℚ] W)} {x : ℂ ⊗[ℚ] W} :
    x ∈ F.map (sigmaQ W) ↔ sigmaQ W x ∈ F :=
  d1hs_mem_map_sigmaQ

namespace e1bor_IsSiegelPoint

variable {F : Submodule ℂ (ℂ ⊗[ℚ] W)} (hF : e1bor_IsSiegelPoint Q F)
include hF

theorem hq_nonneg {x : ℂ ⊗[ℚ] W} (hx : x ∈ F) : 0 ≤ e1bor_hq Q x := by
  by_cases h0 : x = 0
  · simp [h0, e1bor_hq]
  · exact (hF.pos x hx h0).le

theorem eq_zero_of_hq {x : ℂ ⊗[ℚ] W} (hx : x ∈ F) (h : e1bor_hq Q x ≤ 0) : x = 0 := by
  by_contra h0
  exact absurd (hF.pos x hx h0) (not_lt.mpr h)

theorem two_mul_finrank [FiniteDimensional ℚ W] :
    2 * finrank ℂ F = finrank ℂ (ℂ ⊗[ℚ] W) := by
  have h := Submodule.finrank_add_eq_of_isCompl hF.isCompl
  have h' : finrank ℂ (F.map (sigmaQ W)) = finrank ℂ F := WeilAction.finrank_map_sigmaQ F
  omega

/-- A Siegel point is a complement of every real Lagrangian. -/
theorem isCompl_realLagrangian [FiniteDimensional ℚ W] {L : Submodule ℂ (ℂ ⊗[ℚ] W)}
    (hL : e1bor_IsRealLagrangian Q L) : IsCompl F L := by
  rw [Submodule.isCompl_iff_disjoint]
  · rw [Submodule.disjoint_def]
    intro x hxF hxL
    refine hF.eq_zero_of_hq hxF (le_of_eq ?_)
    simp [e1bor_hq, hL.isotropic x hxL _ (hL.sigma_mem x hxL)]
  · have := hF.two_mul_finrank
    have := hL.finrank
    omega

/-- The projection onto `F = F¹` along `σF = F⁰¹`: the `(1, 0)` component.
Source: Griffiths, Amer. J. Math. 90 (1968), §2 (Hodge decomposition `V_ℂ = F¹ ⊕ \bar F¹`). -/
abbrev p1 (x : ℂ ⊗[ℚ] W) : ℂ ⊗[ℚ] W := F.projection (F.map (sigmaQ W)) hF.isCompl x

example (x : ℂ ⊗[ℚ] W) : hF.p1 x ∈ F := Submodule.projection_apply_mem _ _

theorem p1_mem (x : ℂ ⊗[ℚ] W) : hF.p1 x ∈ F := Submodule.projection_apply_mem _ _

theorem sub_p1_mem (x : ℂ ⊗[ℚ] W) : x - hF.p1 x ∈ F.map (sigmaQ W) :=
  e1bor_sub_proj_mem hF.isCompl x


/-- For a real vector `v = a + σa` with `a = v¹`. -/
theorem sub_p1_of_real {v : ℂ ⊗[ℚ] W} (hv : sigmaQ W v = v) :
    v - hF.p1 v = sigmaQ W (hF.p1 v) := by
  have h1 : hF.p1 (sigmaQ W v) = sigmaQ W (v - hF.p1 v) := by
    refine e1bor_proj_eq hF.isCompl ?_ (e1bor_sigma_mem_map (hF.p1_mem v)) ?_
    · have := hF.sub_p1_mem v
      rwa [e1bor_mem_map_sigma] at this
    · rw [map_sub]; abel
  rw [hv] at h1
  have h2 := congrArg (sigmaQ W) h1
  rw [sigmaQ_involutive] at h2
  exact h2.symm

end e1bor_IsSiegelPoint

/-- The weight-one Hodge norm `K_F(x) = h(x¹) - h(x⁰)` for `x = x¹ + x⁰ ∈ F ⊕ σF`. For a real
vector `v = a + σa` it is `2 h(a) = Q(C v, v)`, with `C` the Weil operator.
Source: Griffiths, Publ. Math. IHES 38 (1970), §1 (the Hodge metric); Schmid, Invent. Math. 22
(1973), §1. -/
def e1bor_hodgeNorm {F : Submodule ℂ (ℂ ⊗[ℚ] W)} (hF : e1bor_IsSiegelPoint Q F)
    (x : ℂ ⊗[ℚ] W) : ℝ :=
  e1bor_hq Q (hF.p1 x) - e1bor_hq Q (x - hF.p1 x)

example {F : Submodule ℂ (ℂ ⊗[ℚ] W)} (hF : e1bor_IsSiegelPoint Q F) :
    e1bor_hodgeNorm hF 0 = 0 := by
  simp [e1bor_hodgeNorm, e1bor_hq]

namespace e1bor_IsSiegelPoint

variable {F : Submodule ℂ (ℂ ⊗[ℚ] W)} (hF : e1bor_IsSiegelPoint Q F)
include hF

theorem hodgeNorm_eq {x a b : ℂ ⊗[ℚ] W} (ha : a ∈ F) (hb : b ∈ F.map (sigmaQ W))
    (hx : x = a + b) : e1bor_hodgeNorm hF x = e1bor_hq Q a - e1bor_hq Q b := by
  have h := e1bor_proj_eq hF.isCompl ha hb hx
  rw [e1bor_hodgeNorm]
  simp only [e1bor_IsSiegelPoint.p1]
  rw [h, hx, add_sub_cancel_left]

variable (hQ : ∀ x y, Q x y = -Q y x)
include hQ

theorem hq_nonpos_of_mem_sigma {b : ℂ ⊗[ℚ] W} (hb : b ∈ F.map (sigmaQ W)) :
    e1bor_hq Q b ≤ 0 := by
  rw [e1bor_mem_map_sigma] at hb
  have := hF.hq_nonneg hb
  rw [e1bor_hq_sigma hQ] at this
  linarith

theorem hodgeNorm_nonneg (x : ℂ ⊗[ℚ] W) : 0 ≤ e1bor_hodgeNorm hF x := by
  have h1 := hF.hq_nonneg (hF.p1_mem x)
  have h2 := hF.hq_nonpos_of_mem_sigma hQ (hF.sub_p1_mem x)
  rw [e1bor_hodgeNorm]
  linarith

theorem hodgeNorm_pos {x : ℂ ⊗[ℚ] W} (hx : x ≠ 0) : 0 < e1bor_hodgeNorm hF x := by
  by_contra hle
  push Not at hle
  have h1 := hF.hq_nonneg (hF.p1_mem x)
  have h2 := hF.hq_nonpos_of_mem_sigma hQ (hF.sub_p1_mem x)
  rw [e1bor_hodgeNorm] at hle
  have ha : hF.p1 x = 0 := hF.eq_zero_of_hq (hF.p1_mem x) (by linarith)
  have hb := hF.sub_p1_mem x
  rw [e1bor_mem_map_sigma] at hb
  have hb0 : sigmaQ W (x - hF.p1 x) = 0 := by
    refine hF.eq_zero_of_hq hb ?_
    rw [e1bor_hq_sigma hQ]
    linarith
  apply hx
  have : x - hF.p1 x = 0 := by
    have := congrArg (sigmaQ W) hb0
    rwa [sigmaQ_involutive, map_zero] at this
  rw [ha, sub_zero] at this
  exact this

omit hQ in
theorem hodgeNorm_smul (c : ℂ) (x : ℂ ⊗[ℚ] W) :
    e1bor_hodgeNorm hF (c • x) = Complex.normSq c * e1bor_hodgeNorm hF x := by
  rw [hF.hodgeNorm_eq (F.smul_mem c (hF.p1_mem x))
    ((F.map (sigmaQ W)).smul_mem c (hF.sub_p1_mem x)) (by rw [← smul_add, add_sub_cancel]),
    e1bor_hq_smul, e1bor_hq_smul, e1bor_hodgeNorm, mul_sub]

theorem hodgeNorm_of_real {v : ℂ ⊗[ℚ] W} (hv : sigmaQ W v = v) :
    e1bor_hodgeNorm hF v = 2 * e1bor_hq Q (hF.p1 v) := by
  rw [e1bor_hodgeNorm, hF.sub_p1_of_real hv, e1bor_hq_sigma hQ]
  ring

/-- `K_F(a + i b) = K_F(a) + K_F(b)` for real `a`, `b`: `K_F` is the Hermitian extension of the
real Hodge norm. -/
theorem hodgeNorm_add_I_smul {a b : ℂ ⊗[ℚ] W} (ha : sigmaQ W a = a) (hb : sigmaQ W b = b) :
    e1bor_hodgeNorm hF (a + Complex.I • b) = e1bor_hodgeNorm hF a + e1bor_hodgeNorm hF b := by
  set p := hF.p1 a
  set q := hF.p1 b
  have hpa := hF.sub_p1_of_real ha
  have hqb := hF.sub_p1_of_real hb
  have hdec : a + Complex.I • b = (p + Complex.I • q) + (sigmaQ W p + Complex.I • sigmaQ W q) := by
    rw [← hpa, ← hqb, smul_sub]; abel
  rw [hF.hodgeNorm_eq (F.add_mem (hF.p1_mem a) (F.smul_mem _ (hF.p1_mem b)))
    ((F.map (sigmaQ W)).add_mem (e1bor_sigma_mem_map (hF.p1_mem a))
      ((F.map (sigmaQ W)).smul_mem _ (e1bor_sigma_mem_map (hF.p1_mem b)))) hdec,
    hF.hodgeNorm_of_real hQ ha, hF.hodgeNorm_of_real hQ hb,
    e1bor_hq_add hQ, e1bor_hq_add hQ, e1bor_hq_smul, e1bor_hq_smul, e1bor_hq_sigma hQ,
    e1bor_hq_sigma hQ]
  have hcross : (Complex.I * Q.baseChange ℂ (sigmaQ W p) (sigmaQ W (Complex.I • sigmaQ W q))).re =
      (Complex.I * Q.baseChange ℂ p (sigmaQ W (Complex.I • q))).re := by
    simp only [LinearMap.map_smulₛₗ, sigmaQ_involutive, map_smul, Complex.conj_I,
      smul_eq_mul]
    rw [show Q.baseChange ℂ (sigmaQ W p) q = conj (Q.baseChange ℂ p (sigmaQ W q)) by
      rw [← e1bor_qc_sigma, sigmaQ_involutive]]
    simp [Complex.mul_re, Complex.mul_im]
  rw [hcross]
  simp only [Complex.normSq_I, one_mul]
  ring

/-- The real polarization of the Hodge norm: `β(a, b) = 2 Re (i Q(a¹, σ b¹))`.
Source: Griffiths, Publ. Math. IHES 38 (1970), §1 (the Hodge metric `Q(C·, \bar ·)`). -/
def beta (a b : ℂ ⊗[ℚ] W) : ℝ :=
  2 * (Complex.I * Q.baseChange ℂ (hF.p1 a) (sigmaQ W (hF.p1 b))).re

/-- `K(a + s b) = K(a) + s² K(b) + 2 s β(a, b)` for real `a`, `b` and real `s`. -/
theorem hodgeNorm_add_real_smul {a b : ℂ ⊗[ℚ] W} (ha : sigmaQ W a = a) (hb : sigmaQ W b = b)
    (s : ℝ) :
    e1bor_hodgeNorm hF (a + (s : ℂ) • b) =
      e1bor_hodgeNorm hF a + s ^ 2 * e1bor_hodgeNorm hF b + 2 * s * hF.beta a b := by
  rw [hF.hodgeNorm_of_real hQ (e1bor_real_add_smul ha hb s), hF.hodgeNorm_of_real hQ ha,
    hF.hodgeNorm_of_real hQ hb, beta]
  simp only [e1bor_IsSiegelPoint.p1, map_add, map_smul]
  rw [e1bor_hq_add hQ, e1bor_hq_smul, Complex.normSq_ofReal, LinearMap.map_smulₛₗ,
    Complex.conj_ofReal, map_smul, smul_eq_mul, mul_left_comm, Complex.re_ofReal_mul]
  ring

omit hQ in
example (a : ℂ ⊗[ℚ] W) : hF.beta a 0 = 0 := by simp [beta]

omit hQ in
theorem beta_add_smul_left (a b c : ℂ ⊗[ℚ] W) (s : ℝ) :
    hF.beta (a + (s : ℂ) • b) c = hF.beta a c + s * hF.beta b c := by
  simp only [beta, e1bor_IsSiegelPoint.p1, map_add, map_smul, LinearMap.add_apply,
    LinearMap.smul_apply, smul_eq_mul, mul_add, Complex.add_re, mul_left_comm Complex.I,
    Complex.re_ofReal_mul]
  ring

end e1bor_IsSiegelPoint

end Siegel

section SiegelFun

variable {Q : LinearMap.BilinForm ℚ W} (hQ : ∀ x y, Q x y = -Q y x)
variable {F L : Submodule ℂ (ℂ ⊗[ℚ] W)} (hF : e1bor_IsSiegelPoint Q F)
  (hL : e1bor_IsRealLagrangian Q L)
include hQ hF hL

omit hF in
/-- For a real `v = x + y` with `y ∈ L`: `Im Q_ℂ(v, x) = h(x) / 2`. -/
theorem e1bor_im_siegelFun {v x y : ℂ ⊗[ℚ] W} (hv : sigmaQ W v = v) (hy : y ∈ L)
    (hvxy : v = x + y) : (Q.baseChange ℂ v x).im = e1bor_hq Q x / 2 := by
  have hsx : sigmaQ W x = x + y - sigmaQ W y := by
    have := congrArg (sigmaQ W) hvxy
    rw [hv, map_add] at this
    rw [← hvxy, this]; abel
  have hxx : Q.baseChange ℂ x x = 0 := e1bor_qc_self hQ x
  have hyy : Q.baseChange ℂ y y = 0 := e1bor_qc_self hQ y
  have hsyy : Q.baseChange ℂ (sigmaQ W y) y = 0 := hL.isotropic _ (hL.sigma_mem y hy) y hy
  have hc : Q.baseChange ℂ x (sigmaQ W y) = conj (Q.baseChange ℂ x y) := by
    rw [show Q.baseChange ℂ x (sigmaQ W y) =
        conj (Q.baseChange ℂ (sigmaQ W x) y) by rw [← e1bor_qc_sigma, sigmaQ_involutive], hsx]
    simp [hyy, hsyy]
  have hq : e1bor_hq Q x = 2 * (Complex.I * Q.baseChange ℂ x y).re := by
    rw [e1bor_hq, hsx]
    simp only [map_sub, map_add, hxx, hc, zero_add]
    rw [mul_sub, Complex.sub_re, e1bor_re_I_conj]
    ring
  rw [hq, hvxy, map_add, LinearMap.add_apply, hxx, zero_add, e1bor_qc_antisymm hQ y x]
  simp [Complex.mul_re]
  ring

/-- The upper bound `h(v_F) ≤ 2 K_F(v)`, from `h(v_F) + h(v_F - 2a) = 4 h(a)`. -/
theorem e1bor_hq_le_hodgeNorm {v x y : ℂ ⊗[ℚ] W} (hv : sigmaQ W v = v) (hx : x ∈ F) (hy : y ∈ L)
    (hvxy : v = x + y) : e1bor_hq Q x ≤ 2 * e1bor_hodgeNorm hF v := by
  set a := hF.p1 v
  have ha : a ∈ F := hF.p1_mem v
  have hva : v = a + sigmaQ W a := by rw [← hF.sub_p1_of_real hv]; abel
  set u := x - a
  have hu : u ∈ F := F.sub_mem hx ha
  have hyu : y = sigmaQ W a - u := by
    simp only [u]; rw [hva] at hvxy
    linear_combination (norm := abel_nf) -hvxy
  have hy0 : e1bor_hq Q y = 0 := by
    simp [e1bor_hq, hL.isotropic y hy _ (hL.sigma_mem y hy)]
  have hua : e1bor_hq Q u = e1bor_hq Q a := by
    have h := e1bor_hq_add hQ (sigmaQ W a) (-u)
    rw [← sub_eq_add_neg, ← hyu, hy0, e1bor_hq_sigma hQ, e1bor_hq_neg] at h
    have hz : Q.baseChange ℂ (sigmaQ W a) (sigmaQ W (-u)) = 0 := by
      rw [e1bor_qc_sigma, hF.isotropic a ha _ (F.neg_mem hu), map_zero]
    rw [hz, mul_zero, Complex.zero_re, mul_zero, add_zero] at h
    linarith
  have hxau : x = a + u := by simp [u]
  have h1 := e1bor_hq_add hQ a u
  have h2 := e1bor_hq_add hQ u (-a)
  rw [e1bor_hq_neg, map_neg, map_neg, mul_neg, Complex.neg_re, e1bor_re_cross hQ] at h2
  have h3 := hF.hq_nonneg (F.sub_mem hu ha)
  rw [← sub_eq_add_neg] at h2
  rw [hF.hodgeNorm_of_real hQ hv, hxau, h1]
  linarith

/-- Equality `h(v_F) = 2 K_F(v)` when `L` contains `σa - a`, `a = v¹`. -/
theorem e1bor_hq_eq_hodgeNorm [FiniteDimensional ℚ W] {v : ℂ ⊗[ℚ] W} (hv : sigmaQ W v = v)
    (hLa : sigmaQ W (hF.p1 v) - hF.p1 v ∈ L) :
    (F.projection L (hF.isCompl_realLagrangian hL) v) = (2 : ℂ) • hF.p1 v ∧
      e1bor_hq Q ((2 : ℂ) • hF.p1 v) = 2 * e1bor_hodgeNorm hF v := by
  refine ⟨e1bor_proj_eq _ (F.smul_mem _ (hF.p1_mem v)) hLa ?_, ?_⟩
  · set a := hF.p1 v
    have hva : v = a + sigmaQ W a := by rw [← hF.sub_p1_of_real hv]; abel
    calc v = a + sigmaQ W a := hva
      _ = (2 : ℂ) • a + (sigmaQ W a - a) := by rw [two_smul]; abel
  · rw [e1bor_hq_smul, hF.hodgeNorm_of_real hQ hv]
    norm_num [Complex.normSq]
    ring

end SiegelFun

section Lagrangian

variable [FiniteDimensional ℚ W] {Q : LinearMap.BilinForm ℚ W}

/-- Extension of scalars preserves nondegeneracy (as in `WeilPower.nondegenerate_baseChange`). -/
theorem e1bor_nondegenerate_baseChange (hE : Q.Nondegenerate) :
    (Q.baseChange ℂ).Nondegenerate := by
  let b := Module.finBasis ℚ W
  have hm : LinearMap.BilinForm.toMatrix (b.baseChange ℂ) (Q.baseChange ℂ) =
      (LinearMap.BilinForm.toMatrix b Q).map (algebraMap ℚ ℂ) := by
    ext i j
    simp [LinearMap.BilinForm.toMatrix_apply, Module.Basis.baseChange_apply]
  apply (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero (b.baseChange ℂ)).mpr
  rw [hm]
  change ((algebraMap ℚ ℂ).mapMatrix (LinearMap.BilinForm.toMatrix b Q)).det ≠ 0
  rw [← RingHom.map_det]
  exact (map_ne_zero (algebraMap ℚ ℂ)).mpr
    ((LinearMap.BilinForm.nondegenerate_iff_det_ne_zero b).mp hE)

variable (hQ : ∀ x y, Q x y = -Q y x) (hnd : Q.Nondegenerate)
include hQ hnd

theorem e1bor_exists_realLagrangian_aux (k : ℕ) :
    ∀ I : Submodule ℂ (ℂ ⊗[ℚ] W), (∀ x ∈ I, sigmaQ W x ∈ I) →
      (∀ x ∈ I, ∀ y ∈ I, Q.baseChange ℂ x y = 0) →
      finrank ℂ (ℂ ⊗[ℚ] W) - 2 * finrank ℂ I = k →
      ∃ L, I ≤ L ∧ e1bor_IsRealLagrangian Q L := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro I hIσ hIiso hk
  set B := Q.baseChange ℂ
  set P := B.orthogonal I with hP
  have hBnd := e1bor_nondegenerate_baseChange hnd
  have hIP : I ≤ P := fun x hx ↦ (LinearMap.BilinForm.mem_orthogonal_iff).mpr
    fun y hy ↦ hIiso y hy x hx
  have hfP : finrank ℂ P = finrank ℂ (ℂ ⊗[ℚ] W) - finrank ℂ I :=
    LinearMap.BilinForm.finrank_orthogonal hBnd I
  have hle : finrank ℂ I ≤ finrank ℂ P := Submodule.finrank_mono hIP
  have hIfin : finrank ℂ I ≤ finrank ℂ (ℂ ⊗[ℚ] W) := Submodule.finrank_le I
  by_cases hdim : 2 * finrank ℂ I = finrank ℂ (ℂ ⊗[ℚ] W)
  · exact ⟨I, le_rfl, hIσ, hIiso, hdim⟩
  have hlt : I < P := by
    refine lt_of_le_of_ne hIP fun h ↦ hdim ?_
    rw [← h] at hfP
    omega
  obtain ⟨y, hyP, hyI⟩ := IsConcreteLE.exists_of_lt hlt
  have hPσ : ∀ x ∈ P, sigmaQ W x ∈ P := by
    intro x hx
    refine (LinearMap.BilinForm.mem_orthogonal_iff).mpr fun n hn ↦ ?_
    have h0 := (LinearMap.BilinForm.mem_orthogonal_iff).mp hx (sigmaQ W n) (hIσ n hn)
    change B n (sigmaQ W x) = 0
    change B (sigmaQ W n) x = 0 at h0
    rw [show B n (sigmaQ W x) = conj (B (sigmaQ W n) x) by
      rw [← e1bor_qc_sigma, sigmaQ_involutive], h0, map_zero]
  obtain ⟨r, hrσ, hrP, hrI⟩ : ∃ r, sigmaQ W r = r ∧ r ∈ P ∧ r ∉ I := by
    by_cases h1 : y + sigmaQ W y ∈ I
    · refine ⟨Complex.I • (sigmaQ W y - y), ?_, P.smul_mem _ (P.sub_mem (hPσ y hyP) hyP), ?_⟩
      · simp only [LinearMap.map_smulₛₗ, map_sub, sigmaQ_involutive, Complex.conj_I]
        rw [neg_smul, ← smul_neg, neg_sub]
      · intro h2
        apply hyI
        have : (2 : ℂ) • y = (y + sigmaQ W y) + Complex.I • (Complex.I • (sigmaQ W y - y)) := by
          rw [smul_smul, Complex.I_mul_I, neg_one_smul, two_smul]; abel
        have h3 : (2 : ℂ) • y ∈ I := this ▸ I.add_mem h1 (I.smul_mem _ h2)
        have := I.smul_mem (1 / 2 : ℂ) h3
        rwa [smul_smul, one_div, inv_mul_cancel₀ two_ne_zero, one_smul] at this
    · exact ⟨y + sigmaQ W y, by rw [map_add, sigmaQ_involutive, add_comm],
        P.add_mem hyP (hPσ y hyP), h1⟩
  have hr0 : r ≠ 0 := fun h ↦ hrI (h ▸ I.zero_mem)
  set I' := I ⊔ Submodule.span ℂ {r}
  have hmem : ∀ x ∈ I', ∃ i ∈ I, ∃ c : ℂ, x = i + c • r := by
    intro x hx
    obtain ⟨i, hi, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz
    exact ⟨i, hi, c, rfl⟩
  have hrr : B r r = 0 := e1bor_qc_self hQ r
  have hir : ∀ i ∈ I, B i r = 0 := fun i hi ↦
    (LinearMap.BilinForm.mem_orthogonal_iff).mp hrP i hi
  have hI'σ : ∀ x ∈ I', sigmaQ W x ∈ I' := by
    intro x hx
    obtain ⟨i, hi, c, rfl⟩ := hmem x hx
    rw [map_add, LinearMap.map_smulₛₗ, hrσ]
    exact I'.add_mem (Submodule.mem_sup_left (hIσ i hi))
      (Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self r)))
  have hI'iso : ∀ x ∈ I', ∀ y ∈ I', B x y = 0 := by
    intro x hx x' hx'
    obtain ⟨i, hi, c, rfl⟩ := hmem x hx
    obtain ⟨i', hi', c', rfl⟩ := hmem x' hx'
    have h1 : B r i' = 0 := by rw [e1bor_qc_antisymm hQ, hir i' hi', neg_zero]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      hIiso i hi i' hi', hir i hi, h1, hrr]
    ring
  have hfI' : finrank ℂ I' = finrank ℂ I + 1 := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq I (Submodule.span ℂ {r})
    have hinf : I ⊓ Submodule.span ℂ {r} = ⊥ := by
      rw [eq_bot_iff]
      intro x hx
      obtain ⟨hxI, hxr⟩ := Submodule.mem_inf.mp hx
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hxr
      by_cases hc : c = 0
      · simp [hc]
      · exact absurd (by simpa [smul_smul, inv_mul_cancel₀ hc] using I.smul_mem c⁻¹ hxI) hrI
    rw [hinf, finrank_bot, add_zero, finrank_span_singleton hr0] at h
    exact h
  have hfI'le : 2 * finrank ℂ I' ≤ finrank ℂ (ℂ ⊗[ℚ] W) := by
    have hIP' : I' ≤ B.orthogonal I' := fun x hx ↦ (LinearMap.BilinForm.mem_orthogonal_iff).mpr
      fun y hy ↦ hI'iso y hy x hx
    have := Submodule.finrank_mono hIP'
    rw [LinearMap.BilinForm.finrank_orthogonal hBnd I'] at this
    have := Submodule.finrank_le I'
    omega
  obtain ⟨L, hI'L, hL⟩ := ih (finrank ℂ (ℂ ⊗[ℚ] W) - 2 * finrank ℂ I') (by omega) I' hI'σ
    hI'iso rfl
  exact ⟨L, le_trans le_sup_left hI'L, hL⟩

/-- Every `σ`-stable isotropic subspace is contained in a real Lagrangian.
Source: McDuff--Salamon, *Introduction to Symplectic Topology*, Lemma 2.3.2 (extension of
isotropic subspaces), applied to the real points `V_ℝ`. -/
theorem e1bor_exists_realLagrangian (I : Submodule ℂ (ℂ ⊗[ℚ] W))
    (hIσ : ∀ x ∈ I, sigmaQ W x ∈ I) (hIiso : ∀ x ∈ I, ∀ y ∈ I, Q.baseChange ℂ x y = 0) :
    ∃ L, I ≤ L ∧ e1bor_IsRealLagrangian Q L :=
  e1bor_exists_realLagrangian_aux hQ hnd _ I hIσ hIiso rfl

/-- A real Lagrangian through a vector `u` with `σu = -u` (for `u = σa - a`). -/
theorem e1bor_exists_realLagrangian_of_anti {u : ℂ ⊗[ℚ] W} (hu : sigmaQ W u = -u) :
    ∃ L, u ∈ L ∧ e1bor_IsRealLagrangian Q L := by
  have h1 : ∀ x ∈ Submodule.span ℂ {u}, sigmaQ W x ∈ Submodule.span ℂ {u} := by
    intro x hx
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
    rw [LinearMap.map_smulₛₗ, hu, smul_neg, ← neg_smul]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self u)
  have h2 : ∀ x ∈ Submodule.span ℂ {u}, ∀ y ∈ Submodule.span ℂ {u},
      Q.baseChange ℂ x y = 0 := by
    intro x hx y hy
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
    obtain ⟨d, rfl⟩ := Submodule.mem_span_singleton.mp hy
    simp [e1bor_qc_self hQ u]
  obtain ⟨L, hle, hL⟩ := e1bor_exists_realLagrangian hQ hnd (Submodule.span ℂ {u}) h1 h2
  exact ⟨L, hle (Submodule.mem_span_singleton_self u), hL⟩

end Lagrangian

section Transport

variable {W₁ W₂ : Type*} [AddCommGroup W₁] [Module ℚ W₁] [AddCommGroup W₂] [Module ℚ W₂]

theorem e1bor_baseChange_sigma (g : W₁ →ₗ[ℚ] W₂) (x : ℂ ⊗[ℚ] W₁) :
    g.baseChange ℂ (sigmaQ W₁ x) = sigmaQ W₂ (g.baseChange ℂ x) := by
  induction x using TensorProduct.inductionOn with
  | tmul c v => rfl
  | add x y hx hy => simp only [map_add, hx, hy]

theorem e1bor_baseChange_isometry {Q₁ : LinearMap.BilinForm ℚ W₁}
    {Q₂ : LinearMap.BilinForm ℚ W₂} (g : W₁ →ₗ[ℚ] W₂) (hg : ∀ x y, Q₂ (g x) (g y) = Q₁ x y)
    (x y : ℂ ⊗[ℚ] W₁) :
    Q₂.baseChange ℂ (g.baseChange ℂ x) (g.baseChange ℂ y) = Q₁.baseChange ℂ x y := by
  induction x using TensorProduct.inductionOn with
  | tmul a u =>
    induction y using TensorProduct.inductionOn with
    | tmul b w => simp [LinearMap.BilinForm.baseChange_tmul, hg]
    | add y z hy hz => simp only [map_add, hy, hz]
  | add x z hx hz => simp only [map_add, LinearMap.add_apply, hx, hz]

variable {Q₁ : LinearMap.BilinForm ℚ W₁} {Q₂ : LinearMap.BilinForm ℚ W₂}

theorem e1bor_hq_map (g : W₁ →ₗ[ℚ] W₂) (hg : ∀ x y, Q₂ (g x) (g y) = Q₁ x y)
    (x : ℂ ⊗[ℚ] W₁) : e1bor_hq Q₂ (g.baseChange ℂ x) = e1bor_hq Q₁ x := by
  rw [e1bor_hq, ← e1bor_baseChange_sigma, e1bor_baseChange_isometry g hg, e1bor_hq]

theorem e1bor_map_sigma_map (g : W₁ ≃ₗ[ℚ] W₂) (F : Submodule ℂ (ℂ ⊗[ℚ] W₁)) :
    (F.map (sigmaQ W₁)).map (LinearEquiv.baseChange ℚ ℂ _ _ g).toLinearMap =
      (F.map (LinearEquiv.baseChange ℚ ℂ _ _ g).toLinearMap).map (sigmaQ W₂) := by
  ext x
  simp only [Submodule.mem_map]
  constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨_, ⟨y, hy, rfl⟩, (e1bor_baseChange_sigma g.toLinearMap y).symm⟩
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨_, ⟨y, hy, rfl⟩, e1bor_baseChange_sigma g.toLinearMap y⟩

/-- Siegel points transport along rational isometries. -/
theorem e1bor_IsSiegelPoint.map (g : W₁ ≃ₗ[ℚ] W₂) (hg : ∀ x y, Q₂ (g x) (g y) = Q₁ x y)
    {F : Submodule ℂ (ℂ ⊗[ℚ] W₁)} (hF : e1bor_IsSiegelPoint Q₁ F) :
    e1bor_IsSiegelPoint Q₂ (F.map (LinearEquiv.baseChange ℚ ℂ _ _ g).toLinearMap) where
  isCompl := by
    rw [← e1bor_map_sigma_map]
    exact Submodule.isCompl_map _ hF.isCompl
  isotropic := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact (e1bor_baseChange_isometry g.toLinearMap hg x y).trans (hF.isotropic x hx y hy)
  pos := by
    rintro _ ⟨x, hx, rfl⟩ h0
    have hx0 : x ≠ 0 := fun h ↦ h0 (by simp [h])
    exact (e1bor_hq_map g.toLinearMap hg x).symm ▸ hF.pos x hx hx0

/-- The Hodge norm is invariant under rational isometries: `K_{gF}(g x) = K_F(x)`. -/
theorem e1bor_hodgeNorm_map (g : W₁ ≃ₗ[ℚ] W₂) (hg : ∀ x y, Q₂ (g x) (g y) = Q₁ x y)
    {F : Submodule ℂ (ℂ ⊗[ℚ] W₁)} (hF : e1bor_IsSiegelPoint Q₁ F)
    {G : Submodule ℂ (ℂ ⊗[ℚ] W₂)} (hG : e1bor_IsSiegelPoint Q₂ G)
    (hGF : G = F.map (LinearEquiv.baseChange ℚ ℂ _ _ g).toLinearMap) (x : ℂ ⊗[ℚ] W₁) :
    e1bor_hodgeNorm hG (LinearEquiv.baseChange ℚ ℂ _ _ g x) = e1bor_hodgeNorm hF x := by
  set gc := (LinearEquiv.baseChange ℚ ℂ _ _ g)
  have ha : gc (hF.p1 x) ∈ G := hGF ▸ Submodule.mem_map_of_mem (hF.p1_mem x)
  have hb : gc (x - hF.p1 x) ∈ G.map (sigmaQ W₂) := by
    rw [hGF, ← e1bor_map_sigma_map]
    exact Submodule.mem_map_of_mem (hF.sub_p1_mem x)
  rw [hG.hodgeNorm_eq ha hb (by rw [← map_add, add_sub_cancel]), e1bor_hodgeNorm]
  exact congrArg₂ _ (e1bor_hq_map g.toLinearMap hg _) (e1bor_hq_map g.toLinearMap hg _)

end Transport

end HodgeLean.Foundations.Program
