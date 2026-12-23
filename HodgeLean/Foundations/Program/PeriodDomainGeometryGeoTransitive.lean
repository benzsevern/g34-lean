module

public import HodgeLean.Foundations.Program.PeriodDomainGeometryGeoHodge
public import HodgeLean.Foundations.Program.PeriodDomainGeometryGeoHol

@[expose] public section

/-!
# Transitivity of `G_ℝ` on the period domain

Two points of `D` with the same Hodge numbers are related by a real isometry: on each Hodge piece
`H^{r,n-r}` with `2r > n` map an orthonormal basis for the Hodge form `i^{2r-n} Q_ℂ(x, σy)` to one
for the other point, conjugate this map on `H^{n-r,r}`, and on the middle piece (if `n` is even)
use orthonormal bases of `σ`-fixed vectors.
-/

noncomputable section

open Module Set
open scoped TensorProduct ComplexConjugate

namespace HodgeLean.Foundations.Program

open HodgeBlocks

variable {V : Type*} [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V]

section Orthonormal

variable (Q : LinearMap.BilinForm ℚ V) (c : ℂ)

/-- The Hodge form `c · Q_ℂ(x, σy)`.
Source: Griffiths, Amer. J. Math. 90 (1968), §2 (the Hodge Hermitian form). -/
def PeriodDomainGeometryGeo_hform (x y : ℂ ⊗[ℚ] V) : ℂ := c * Q.baseChange ℂ x (sigmaQ V y)

example (x y : ℂ ⊗[ℚ] V) : ℂ := PeriodDomainGeometryGeo_hform Q c x y

/-- The functional `y ↦ c · Q_ℂ(y, σe)`.
Source: Griffiths, Amer. J. Math. 90 (1968), §2. -/
def PeriodDomainGeometryGeo_hformL (e : ℂ ⊗[ℚ] V) : (ℂ ⊗[ℚ] V) →ₗ[ℂ] ℂ :=
  c • (Q.baseChange ℂ).flip (sigmaQ V e)

example (e : ℂ ⊗[ℚ] V) : (ℂ ⊗[ℚ] V) →ₗ[ℂ] ℂ := PeriodDomainGeometryGeo_hformL Q c e

theorem PeriodDomainGeometryGeo_hformL_apply (e y : ℂ ⊗[ℚ] V) :
    PeriodDomainGeometryGeo_hformL Q c e y = PeriodDomainGeometryGeo_hform Q c y e := rfl

theorem PeriodDomainGeometryGeo_hform_smul_left (a : ℂ) (x y : ℂ ⊗[ℚ] V) :
    PeriodDomainGeometryGeo_hform Q c (a • x) y = a * PeriodDomainGeometryGeo_hform Q c x y := by
  simp only [PeriodDomainGeometryGeo_hform, map_smul, LinearMap.smul_apply, smul_eq_mul]; ring

theorem PeriodDomainGeometryGeo_hform_smul_right (a : ℂ) (x y : ℂ ⊗[ℚ] V) :
    PeriodDomainGeometryGeo_hform Q c x (a • y) = conj a * PeriodDomainGeometryGeo_hform Q c x y := by
  simp only [PeriodDomainGeometryGeo_hform, map_smulₛₗ, LinearMap.map_smulₛₗ, smul_eq_mul,
    RingHom.id_apply]; ring

theorem PeriodDomainGeometryGeo_hform_sub_left (x x' y : ℂ ⊗[ℚ] V) :
    PeriodDomainGeometryGeo_hform Q c (x - x') y =
      PeriodDomainGeometryGeo_hform Q c x y - PeriodDomainGeometryGeo_hform Q c x' y := by
  simp only [PeriodDomainGeometryGeo_hform, map_sub, LinearMap.sub_apply]; ring

/-- Orthonormal families spanning subspaces of a subspace on which the Hodge form is positive
Hermitian. -/
theorem PeriodDomainGeometryGeo_orthonormal_aux (P : Submodule ℂ (ℂ ⊗[ℚ] V))
    (hherm : ∀ x ∈ P, ∀ y ∈ P, PeriodDomainGeometryGeo_hform Q c y x =
      conj (PeriodDomainGeometryGeo_hform Q c x y))
    (hpos : ∀ x ∈ P, x ≠ 0 → 0 < (PeriodDomainGeometryGeo_hform Q c x x).re) :
    ∀ k, ∀ K : Submodule ℂ (ℂ ⊗[ℚ] V), K ≤ P → finrank ℂ K = k →
      ∃ (m : ℕ) (e : Fin m → ℂ ⊗[ℚ] V), (∀ i, e i ∈ K) ∧
        (∀ i j, PeriodDomainGeometryGeo_hform Q c (e i) (e j) = if i = j then 1 else 0) ∧
        K ≤ Submodule.span ℂ (range e) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro K hKP hk
  by_cases hK0 : K = ⊥
  · refine ⟨0, Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, ?_⟩
    rw [hK0]; exact bot_le
  obtain ⟨x, hxK, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK0
  have hreal : ∀ y ∈ P, PeriodDomainGeometryGeo_hform Q c y y =
      ((PeriodDomainGeometryGeo_hform Q c y y).re : ℂ) := by
    intro y hy
    have := hherm y hy y hy
    exact (Complex.conj_eq_iff_re.mp this.symm).symm
  set s := (PeriodDomainGeometryGeo_hform Q c x x).re
  have hs : 0 < s := hpos x (hKP hxK) hx0
  set e₀ := ((Real.sqrt s)⁻¹ : ℂ) • x
  have he₀K : e₀ ∈ K := K.smul_mem _ hxK
  have he₀ : PeriodDomainGeometryGeo_hform Q c e₀ e₀ = 1 := by
    simp only [e₀, PeriodDomainGeometryGeo_hform_smul_left, PeriodDomainGeometryGeo_hform_smul_right]
    rw [hreal x (hKP hxK), ← Complex.ofReal_inv, Complex.conj_ofReal, ← Complex.ofReal_mul,
      ← Complex.ofReal_mul]
    have : (Real.sqrt s)⁻¹ * ((Real.sqrt s)⁻¹ * s) = 1 := by
      rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt hs.le, inv_mul_cancel₀ hs.ne']
    rw [this]; rfl
  set K' := K ⊓ LinearMap.ker (PeriodDomainGeometryGeo_hformL Q c e₀)
  have hK'mem : ∀ y, y ∈ K' ↔ y ∈ K ∧ PeriodDomainGeometryGeo_hform Q c y e₀ = 0 := by
    intro y
    simp only [K', Submodule.mem_inf, LinearMap.mem_ker, PeriodDomainGeometryGeo_hformL_apply]
  have hdec : ∀ y ∈ K, y - PeriodDomainGeometryGeo_hform Q c y e₀ • e₀ ∈ K' := by
    intro y hy
    rw [hK'mem]
    refine ⟨K.sub_mem hy (K.smul_mem _ he₀K), ?_⟩
    rw [PeriodDomainGeometryGeo_hform_sub_left, PeriodDomainGeometryGeo_hform_smul_left, he₀,
      mul_one, sub_self]
  have hlt : finrank ℂ K' < k := by
    rw [← hk]
    refine Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne inf_le_left ?_)
    intro h
    have : e₀ ∈ K' := h ▸ he₀K
    rw [hK'mem, he₀] at this
    exact one_ne_zero this.2
  obtain ⟨m, e', he'K, he'o, hspan⟩ :=
    ih _ hlt K' (inf_le_left.trans hKP) rfl
  have he'e₀ : ∀ i, PeriodDomainGeometryGeo_hform Q c (e' i) e₀ = 0 := fun i ↦
    ((hK'mem _).mp (he'K i)).2
  have he₀e' : ∀ i, PeriodDomainGeometryGeo_hform Q c e₀ (e' i) = 0 := fun i ↦ by
    rw [hherm _ (hKP ((hK'mem _).mp (he'K i)).1) _ (hKP he₀K), he'e₀, map_zero]
  refine ⟨m + 1, Fin.cons e₀ e', fun i ↦ Fin.cases he₀K (fun i ↦ ((hK'mem _).mp (he'K i)).1) i,
    fun i j ↦ ?_, ?_⟩
  · refine Fin.cases (Fin.cases ?_ (fun j ↦ ?_) j) (fun i ↦ Fin.cases ?_ (fun j ↦ ?_) j) i
    · simp [he₀]
    · simp [he₀e', (Fin.succ_ne_zero j).symm]
    · simp [he'e₀, Fin.succ_ne_zero i]
    · simp [he'o]
  · intro u hu
    have hsub : Submodule.span ℂ (range e') ≤
        Submodule.span ℂ (range (Fin.cons e₀ e' : Fin (m + 1) → ℂ ⊗[ℚ] V)) := by
      apply Submodule.span_mono
      rintro _ ⟨i, rfl⟩
      exact ⟨i.succ, by simp⟩
    have he : e₀ ∈ Submodule.span ℂ (range (Fin.cons e₀ e' : Fin (m + 1) → ℂ ⊗[ℚ] V)) :=
      Submodule.subset_span ⟨0, by simp⟩
    have hu' := hsub (hspan (hdec u hu))
    have : u = (u - PeriodDomainGeometryGeo_hform Q c u e₀ • e₀) +
        PeriodDomainGeometryGeo_hform Q c u e₀ • e₀ := by abel
    rw [this]
    exact Submodule.add_mem _ hu' (Submodule.smul_mem _ _ he)

/-- Orthonormal families of `σ`-fixed vectors spanning `σ`-stable subspaces. -/
theorem PeriodDomainGeometryGeo_orthonormal_real_aux (P : Submodule ℂ (ℂ ⊗[ℚ] V))
    (hherm : ∀ x ∈ P, ∀ y ∈ P, PeriodDomainGeometryGeo_hform Q c y x =
      conj (PeriodDomainGeometryGeo_hform Q c x y))
    (hpos : ∀ x ∈ P, x ≠ 0 → 0 < (PeriodDomainGeometryGeo_hform Q c x x).re)
    (hconj : ∀ x ∈ P, ∀ y ∈ P, PeriodDomainGeometryGeo_hform Q c (sigmaQ V x) (sigmaQ V y) =
      conj (PeriodDomainGeometryGeo_hform Q c x y)) :
    ∀ k, ∀ K : Submodule ℂ (ℂ ⊗[ℚ] V), K ≤ P → (∀ x ∈ K, sigmaQ V x ∈ K) → finrank ℂ K = k →
      ∃ (m : ℕ) (e : Fin m → ℂ ⊗[ℚ] V), (∀ i, e i ∈ K) ∧ (∀ i, sigmaQ V (e i) = e i) ∧
        (∀ i j, PeriodDomainGeometryGeo_hform Q c (e i) (e j) = if i = j then 1 else 0) ∧
        K ≤ Submodule.span ℂ (range e) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro K hKP hKσ hk
  by_cases hK0 : K = ⊥
  · refine ⟨0, Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, ?_⟩
    rw [hK0]; exact bot_le
  obtain ⟨x, hxK, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK0
  have hreal : ∀ y ∈ P, PeriodDomainGeometryGeo_hform Q c y y =
      ((PeriodDomainGeometryGeo_hform Q c y y).re : ℂ) := by
    intro y hy
    have := hherm y hy y hy
    exact (Complex.conj_eq_iff_re.mp this.symm).symm
  -- a nonzero `σ`-fixed vector
  obtain ⟨y, hyK, hy0, hyσ⟩ : ∃ y ∈ K, y ≠ 0 ∧ sigmaQ V y = y := by
    by_cases hxs : x + sigmaQ V x = 0
    · refine ⟨Complex.I • (x - sigmaQ V x), K.smul_mem _ (K.sub_mem hxK (hKσ x hxK)), ?_, ?_⟩
      · have : x - sigmaQ V x = (2 : ℂ) • x := by
          rw [eq_neg_of_add_eq_zero_right hxs]; module
        rw [this, smul_smul]
        exact smul_ne_zero (by simp) hx0
      · rw [map_smulₛₗ, map_sub, sigmaQ_involutive, Complex.conj_I, neg_smul, ← smul_neg, neg_sub]
    · exact ⟨x + sigmaQ V x, K.add_mem hxK (hKσ x hxK), hxs, by
        rw [map_add, sigmaQ_involutive, add_comm]⟩
  set s := (PeriodDomainGeometryGeo_hform Q c y y).re
  have hs : 0 < s := hpos y (hKP hyK) hy0
  set e₀ := ((Real.sqrt s)⁻¹ : ℂ) • y
  have he₀K : e₀ ∈ K := K.smul_mem _ hyK
  have he₀σ : sigmaQ V e₀ = e₀ := by
    show sigmaQ V (((Real.sqrt s)⁻¹ : ℂ) • y) = ((Real.sqrt s)⁻¹ : ℂ) • y
    rw [map_smulₛₗ, hyσ]
    congr 1
    rw [map_inv₀, Complex.conj_ofReal]
  have he₀ : PeriodDomainGeometryGeo_hform Q c e₀ e₀ = 1 := by
    simp only [e₀, PeriodDomainGeometryGeo_hform_smul_left, PeriodDomainGeometryGeo_hform_smul_right]
    rw [hreal y (hKP hyK), ← Complex.ofReal_inv, Complex.conj_ofReal, ← Complex.ofReal_mul,
      ← Complex.ofReal_mul]
    have : (Real.sqrt s)⁻¹ * ((Real.sqrt s)⁻¹ * s) = 1 := by
      rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt hs.le, inv_mul_cancel₀ hs.ne']
    rw [this]; rfl
  set K' := K ⊓ LinearMap.ker (PeriodDomainGeometryGeo_hformL Q c e₀)
  have hK'mem : ∀ z, z ∈ K' ↔ z ∈ K ∧ PeriodDomainGeometryGeo_hform Q c z e₀ = 0 := by
    intro z
    simp only [K', Submodule.mem_inf, LinearMap.mem_ker, PeriodDomainGeometryGeo_hformL_apply]
  have hdec : ∀ z ∈ K, z - PeriodDomainGeometryGeo_hform Q c z e₀ • e₀ ∈ K' := by
    intro z hz
    rw [hK'mem]
    refine ⟨K.sub_mem hz (K.smul_mem _ he₀K), ?_⟩
    rw [PeriodDomainGeometryGeo_hform_sub_left, PeriodDomainGeometryGeo_hform_smul_left, he₀,
      mul_one, sub_self]
  have hK'σ : ∀ z ∈ K', sigmaQ V z ∈ K' := by
    intro z hz
    rw [hK'mem] at hz ⊢
    refine ⟨hKσ z hz.1, ?_⟩
    rw [← he₀σ, hconj z (hKP hz.1) e₀ (hKP he₀K), hz.2, map_zero]
  have hlt : finrank ℂ K' < k := by
    rw [← hk]
    refine Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne inf_le_left ?_)
    intro h
    have : e₀ ∈ K' := h ▸ he₀K
    rw [hK'mem, he₀] at this
    exact one_ne_zero this.2
  obtain ⟨m, e', he'K, he'σ, he'o, hspan⟩ :=
    ih _ hlt K' (inf_le_left.trans hKP) hK'σ rfl
  have he'e₀ : ∀ i, PeriodDomainGeometryGeo_hform Q c (e' i) e₀ = 0 := fun i ↦
    ((hK'mem _).mp (he'K i)).2
  have he₀e' : ∀ i, PeriodDomainGeometryGeo_hform Q c e₀ (e' i) = 0 := fun i ↦ by
    rw [hherm _ (hKP ((hK'mem _).mp (he'K i)).1) _ (hKP he₀K), he'e₀, map_zero]
  refine ⟨m + 1, Fin.cons e₀ e', fun i ↦ Fin.cases he₀K (fun i ↦ ((hK'mem _).mp (he'K i)).1) i,
    fun i ↦ Fin.cases he₀σ (fun i ↦ he'σ i) i, fun i j ↦ ?_, ?_⟩
  · refine Fin.cases (Fin.cases ?_ (fun j ↦ ?_) j) (fun i ↦ Fin.cases ?_ (fun j ↦ ?_) j) i
    · simp [he₀]
    · simp [he₀e', (Fin.succ_ne_zero j).symm]
    · simp [he'e₀, Fin.succ_ne_zero i]
    · simp [he'o]
  · intro u hu
    have hsub : Submodule.span ℂ (range e') ≤
        Submodule.span ℂ (range (Fin.cons e₀ e' : Fin (m + 1) → ℂ ⊗[ℚ] V)) := by
      apply Submodule.span_mono
      rintro _ ⟨i, rfl⟩
      exact ⟨i.succ, by simp⟩
    have he : e₀ ∈ Submodule.span ℂ (range (Fin.cons e₀ e' : Fin (m + 1) → ℂ ⊗[ℚ] V)) :=
      Submodule.subset_span ⟨0, by simp⟩
    have hu' := hsub (hspan (hdec u hu))
    have : u = (u - PeriodDomainGeometryGeo_hform Q c u e₀ • e₀) +
        PeriodDomainGeometryGeo_hform Q c u e₀ • e₀ := by abel
    rw [this]
    exact Submodule.add_mem _ hu' (Submodule.smul_mem _ _ he)

end Orthonormal

section HodgeForm

variable {n : ℤ} {Q : LinearMap.BilinForm ℚ V} {f : ℤ → ℕ}

theorem PeriodDomainGeometryGeo_Iexp_conj_mul (r n : ℤ) :
    Iexp (2 * r - n) = conj (Iexp (2 * r - n)) * (-1 : ℂ) ^ n := by
  have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
  simp only [Iexp]
  rw [map_zpow₀, Complex.conj_I, ← Complex.inv_I, inv_zpow', show (-1 : ℂ) = Complex.I ^ (2 : ℤ) by
    rw [zpow_two, Complex.I_mul_I], ← zpow_mul, ← zpow_add₀ hI]
  have h4 : Complex.I ^ (4 : ℤ) = 1 := by
    rw [show (4 : ℤ) = ((4 : ℕ) : ℤ) from rfl, zpow_natCast, Complex.I_pow_four]
  rw [show -(2 * r - n) + 2 * n = (2 * r - n) + 4 * (n - r) by ring, zpow_add₀ hI, zpow_mul, h4,
    one_zpow, mul_one]

theorem PeriodDomainGeometryGeo_hform_herm (hs : ∀ x y, Q x y = (-1 : ℚ) ^ n * Q y x) (r : ℤ)
    (x y : ℂ ⊗[ℚ] V) :
    PeriodDomainGeometryGeo_hform Q (Iexp (2 * r - n)) y x =
      conj (PeriodDomainGeometryGeo_hform Q (Iexp (2 * r - n)) x y) := by
  have hc := PeriodDomainGeometryGeo_Iexp_conj_mul r n
  simp only [PeriodDomainGeometryGeo_hform, map_mul]
  rw [← d1hs_baseChange_sigmaQ Q x (sigmaQ V y), sigmaQ_involutive,
    d1hs_baseChange_symm hs (sigmaQ V x) y]
  conv_lhs => rw [hc]
  ring

omit [Module.Finite ℚ V] in
theorem PeriodDomainGeometryGeo_hform_pos {G : d1b_Flag V} (hG : G ∈ d1_PeriodDomain n Q f)
    (r : ℤ) {x : ℂ ⊗[ℚ] V} (hx : x ∈ d1_hodgePiece n G (r, n - r)) (hx0 : x ≠ 0) :
    0 < (PeriodDomainGeometryGeo_hform Q (Iexp (2 * r - n)) x x).re := by
  have := hG.1.riemann_second r (n - r) (by ring) x hx hx0
  rwa [show r - (n - r) = 2 * r - n by ring] at this

theorem PeriodDomainGeometryGeo_hform_conj (x y : ℂ ⊗[ℚ] V) :
    PeriodDomainGeometryGeo_hform Q 1 (sigmaQ V x) (sigmaQ V y) =
      conj (PeriodDomainGeometryGeo_hform Q 1 x y) := by
  simp only [PeriodDomainGeometryGeo_hform, one_mul]
  rw [d1hs_baseChange_sigmaQ]

theorem PeriodDomainGeometryGeo_linearIndependent_of_orthonormal (c : ℂ) {m : ℕ}
    {e : Fin m → ℂ ⊗[ℚ] V}
    (he : ∀ i j, PeriodDomainGeometryGeo_hform Q c (e i) (e j) = if i = j then 1 else 0) :
    LinearIndependent ℂ e := by
  rw [Fintype.linearIndependent_iff]
  intro a ha i
  have := congrArg (fun x ↦ PeriodDomainGeometryGeo_hformL Q c (e i) x) ha
  simp only [map_sum, map_smul, map_zero, PeriodDomainGeometryGeo_hformL_apply, he,
    smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] at this
  exact this

theorem PeriodDomainGeometryGeo_expand_orthonormal (c : ℂ) {m : ℕ} {e : Fin m → ℂ ⊗[ℚ] V}
    (he : ∀ i j, PeriodDomainGeometryGeo_hform Q c (e i) (e j) = if i = j then 1 else 0)
    {x : ℂ ⊗[ℚ] V} (hx : x ∈ Submodule.span ℂ (range e)) :
    x = ∑ k, PeriodDomainGeometryGeo_hform Q c x (e k) • e k := by
  obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hx
  have hcoef : ∀ k, PeriodDomainGeometryGeo_hform Q c (∑ i, a i • e i) (e k) = a k := by
    intro k
    rw [← PeriodDomainGeometryGeo_hformL_apply]
    simp only [map_sum, map_smul, PeriodDomainGeometryGeo_hformL_apply, he, smul_eq_mul, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [hcoef]

/-- The dimension of a Hodge piece is determined by the Hodge numbers. -/
theorem PeriodDomainGeometryGeo_finrank_piece {G : d1b_Flag V} (hG : G ∈ d1_PeriodDomain n Q f)
    (r : ℤ) : finrank ℂ (d1_hodgePiece n G (r, n - r)) + f (r + 1) = f r := by
  have hP : d1_hodgePiece n G (r, n - r) = G r ⊓ (G (n - r)).map (sigmaQ V) := by
    simp [d1_hodgePiece]
  rw [hP, ← hG.2 r, ← hG.2 (r + 1)]
  have h := Submodule.finrank_sup_add_finrank_inf_eq (G (r + 1)) (G r ⊓ (G (n - r)).map (sigmaQ V))
  rw [d1hs_split hG.1.hodge r, (d1hs_disjoint_succ hG.1.hodge r).symm.eq_bot, finrank_bot,
    add_zero] at h
  omega

/-- Full orthonormal bases of the Hodge pieces. -/
theorem PeriodDomainGeometryGeo_exists_onb {G : d1b_Flag V} (hG : G ∈ d1_PeriodDomain n Q f)
    (r : ℤ) : ∃ e : Fin (finrank ℂ (d1_hodgePiece n G (r, n - r))) → ℂ ⊗[ℚ] V,
      (∀ i, e i ∈ d1_hodgePiece n G (r, n - r)) ∧
      (∀ i j, PeriodDomainGeometryGeo_hform Q (Iexp (2 * r - n)) (e i) (e j) =
        if i = j then 1 else 0) ∧
      Submodule.span ℂ (range e) = d1_hodgePiece n G (r, n - r) := by
  set P := d1_hodgePiece n G (r, n - r)
  obtain ⟨m, e', he'P, he'o, hspan⟩ := PeriodDomainGeometryGeo_orthonormal_aux Q (Iexp (2 * r - n)) P
    (fun x _ y _ ↦ PeriodDomainGeometryGeo_hform_herm hG.1.symm r x y)
    (fun x hx hx0 ↦ PeriodDomainGeometryGeo_hform_pos hG r hx hx0) _ P le_rfl rfl
  have hli := PeriodDomainGeometryGeo_linearIndependent_of_orthonormal (Q := Q) _ he'o
  have hsp : Submodule.span ℂ (range e') = P :=
    le_antisymm (Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact he'P i)) hspan
  have hm : finrank ℂ P = m := by rw [← hsp, finrank_span_eq_card hli, Fintype.card_fin]
  refine ⟨e' ∘ finCongr hm, fun i ↦ he'P _, fun i j ↦ ?_, ?_⟩
  · simp only [Function.comp_apply, he'o, (finCongr hm).injective.eq_iff]
  · rw [Set.range_comp, (finCongr hm).surjective.range_eq, Set.image_univ, hsp]

/-- Full orthonormal bases of `σ`-fixed vectors of the middle Hodge piece. -/
theorem PeriodDomainGeometryGeo_exists_onb_real {G : d1b_Flag V} (hG : G ∈ d1_PeriodDomain n Q f)
    {r : ℤ} (hr : 2 * r = n) : ∃ e : Fin (finrank ℂ (d1_hodgePiece n G (r, n - r))) → ℂ ⊗[ℚ] V,
      (∀ i, e i ∈ d1_hodgePiece n G (r, n - r)) ∧ (∀ i, sigmaQ V (e i) = e i) ∧
      (∀ i j, PeriodDomainGeometryGeo_hform Q 1 (e i) (e j) = if i = j then 1 else 0) ∧
      Submodule.span ℂ (range e) = d1_hodgePiece n G (r, n - r) := by
  have hPσ : ∀ x ∈ d1_hodgePiece n G (r, n - r), sigmaQ V x ∈ d1_hodgePiece n G (r, n - r) := by
    intro x hx
    have := Submodule.mem_map_of_mem (f := sigmaQ V) hx
    have hconj := d1_hodgePiece_conj n (G : ℤ → Submodule ℂ (ℂ ⊗[ℚ] V)) r (n - r)
    rw [show n - r = r by omega] at hconj ⊢
    rw [show n - r = r by omega] at this
    exact hconj ▸ this
  set P := d1_hodgePiece n G (r, n - r)
  have hc : Iexp (2 * r - n) = 1 := by rw [hr, sub_self, Iexp_zero]
  obtain ⟨m, e', he'P, he'σ, he'o, hspan⟩ := PeriodDomainGeometryGeo_orthonormal_real_aux Q 1 P
    (fun x _ y _ ↦ hc ▸ PeriodDomainGeometryGeo_hform_herm hG.1.symm r x y)
    (fun x hx hx0 ↦ hc ▸ PeriodDomainGeometryGeo_hform_pos hG r hx hx0)
    (fun x _ y _ ↦ PeriodDomainGeometryGeo_hform_conj x y) _ P le_rfl hPσ rfl
  have hli := PeriodDomainGeometryGeo_linearIndependent_of_orthonormal (Q := Q) _ he'o
  have hsp : Submodule.span ℂ (range e') = P :=
    le_antisymm (Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact he'P i)) hspan
  have hm : finrank ℂ P = m := by rw [← hsp, finrank_span_eq_card hli, Fintype.card_fin]
  refine ⟨e' ∘ finCongr hm, fun i ↦ he'P _, fun i ↦ he'σ _, fun i j ↦ ?_, ?_⟩
  · simp only [Function.comp_apply, he'o, (finCongr hm).injective.eq_iff]
  · rw [Set.range_comp, (finCongr hm).surjective.range_eq, Set.image_univ, hsp]

end HodgeForm

section BaseMap

variable (Q : LinearMap.BilinForm ℚ V) (c : ℂ)

/-- The map sending an orthonormal family `e₁` to `e₂`: `x ↦ Σ_k h(x, e₁ k) e₂ k`.
Source: Halmos, *Finite-Dimensional Vector Spaces*, §§63--65 (orthonormal bases and isometries). -/
def PeriodDomainGeometryGeo_baseMap {m : ℕ} (e₁ e₂ : Fin m → ℂ ⊗[ℚ] V) :
    (ℂ ⊗[ℚ] V) →ₗ[ℂ] (ℂ ⊗[ℚ] V) :=
  ∑ k, (PeriodDomainGeometryGeo_hformL Q c (e₁ k)).smulRight (e₂ k)

example (e : Fin 1 → ℂ ⊗[ℚ] V) : (ℂ ⊗[ℚ] V) →ₗ[ℂ] (ℂ ⊗[ℚ] V) :=
  PeriodDomainGeometryGeo_baseMap Q c e e

theorem PeriodDomainGeometryGeo_baseMap_apply {m : ℕ} (e₁ e₂ : Fin m → ℂ ⊗[ℚ] V)
    (x : ℂ ⊗[ℚ] V) : PeriodDomainGeometryGeo_baseMap Q c e₁ e₂ x =
      ∑ k, PeriodDomainGeometryGeo_hform Q c x (e₁ k) • e₂ k := by
  simp [PeriodDomainGeometryGeo_baseMap, PeriodDomainGeometryGeo_hformL_apply]

theorem PeriodDomainGeometryGeo_hform_sum {m : ℕ} {e : Fin m → ℂ ⊗[ℚ] V}
    (he : ∀ i j, PeriodDomainGeometryGeo_hform Q c (e i) (e j) = if i = j then 1 else 0)
    (a b : Fin m → ℂ) :
    PeriodDomainGeometryGeo_hform Q c (∑ k, a k • e k) (∑ l, b l • e l) = ∑ k, a k * conj (b k) := by
  have hl : ∀ y, PeriodDomainGeometryGeo_hform Q c (∑ k, a k • e k) y =
      ∑ k, a k * PeriodDomainGeometryGeo_hform Q c (e k) y := by
    intro y
    simp only [PeriodDomainGeometryGeo_hform, map_sum, map_smul, LinearMap.sum_apply,
      LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  have hr : ∀ x, PeriodDomainGeometryGeo_hform Q c x (∑ l, b l • e l) =
      ∑ l, conj (b l) * PeriodDomainGeometryGeo_hform Q c x (e l) := by
    intro x
    simp only [PeriodDomainGeometryGeo_hform, map_sum, map_smulₛₗ, LinearMap.map_smulₛₗ,
      smul_eq_mul, Finset.mul_sum, RingHom.id_apply]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    ring
  rw [hl]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hr, Finset.sum_eq_single k (fun l _ hl ↦ by rw [he, if_neg (Ne.symm hl), mul_zero])
    (by simp), he, if_pos rfl, mul_one, mul_comm]

variable {Q c}

theorem PeriodDomainGeometryGeo_baseMap_isometry {m : ℕ} {e₁ e₂ : Fin m → ℂ ⊗[ℚ] V}
    (he₁ : ∀ i j, PeriodDomainGeometryGeo_hform Q c (e₁ i) (e₁ j) = if i = j then 1 else 0)
    (he₂ : ∀ i j, PeriodDomainGeometryGeo_hform Q c (e₂ i) (e₂ j) = if i = j then 1 else 0)
    {x y : ℂ ⊗[ℚ] V} (hx : x ∈ Submodule.span ℂ (range e₁))
    (hy : y ∈ Submodule.span ℂ (range e₁)) :
    PeriodDomainGeometryGeo_hform Q c (PeriodDomainGeometryGeo_baseMap Q c e₁ e₂ x)
      (PeriodDomainGeometryGeo_baseMap Q c e₁ e₂ y) = PeriodDomainGeometryGeo_hform Q c x y := by
  rw [PeriodDomainGeometryGeo_baseMap_apply, PeriodDomainGeometryGeo_baseMap_apply,
    PeriodDomainGeometryGeo_hform_sum Q c he₂]
  conv_rhs => rw [PeriodDomainGeometryGeo_expand_orthonormal c he₁ hx,
    PeriodDomainGeometryGeo_expand_orthonormal c he₁ hy]
  rw [PeriodDomainGeometryGeo_hform_sum Q c he₁]

theorem PeriodDomainGeometryGeo_baseMap_mem {m : ℕ} (e₁ e₂ : Fin m → ℂ ⊗[ℚ] V) (x : ℂ ⊗[ℚ] V) :
    PeriodDomainGeometryGeo_baseMap Q c e₁ e₂ x ∈ Submodule.span ℂ (range e₂) := by
  rw [PeriodDomainGeometryGeo_baseMap_apply]
  exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)

theorem PeriodDomainGeometryGeo_baseMap_injOn {m : ℕ} {e₁ e₂ : Fin m → ℂ ⊗[ℚ] V}
    (he₁ : ∀ i j, PeriodDomainGeometryGeo_hform Q c (e₁ i) (e₁ j) = if i = j then 1 else 0)
    (he₂ : ∀ i j, PeriodDomainGeometryGeo_hform Q c (e₂ i) (e₂ j) = if i = j then 1 else 0)
    {x : ℂ ⊗[ℚ] V} (hx : x ∈ Submodule.span ℂ (range e₁))
    (h0 : PeriodDomainGeometryGeo_baseMap Q c e₁ e₂ x = 0) : x = 0 := by
  rw [PeriodDomainGeometryGeo_baseMap_apply] at h0
  have hli := PeriodDomainGeometryGeo_linearIndependent_of_orthonormal (Q := Q) c he₂
  have hcoef := Fintype.linearIndependent_iff.mp hli _ h0
  rw [PeriodDomainGeometryGeo_expand_orthonormal c he₁ hx]
  simp [hcoef]

theorem PeriodDomainGeometryGeo_baseMap_sigma {m : ℕ} {e₁ e₂ : Fin m → ℂ ⊗[ℚ] V}
    (he₁σ : ∀ i, sigmaQ V (e₁ i) = e₁ i) (he₂σ : ∀ i, sigmaQ V (e₂ i) = e₂ i) (x : ℂ ⊗[ℚ] V) :
    PeriodDomainGeometryGeo_baseMap Q 1 e₁ e₂ (sigmaQ V x) =
      sigmaQ V (PeriodDomainGeometryGeo_baseMap Q 1 e₁ e₂ x) := by
  rw [PeriodDomainGeometryGeo_baseMap_apply, PeriodDomainGeometryGeo_baseMap_apply, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have h : PeriodDomainGeometryGeo_hform Q 1 (sigmaQ V x) (e₁ k) =
      conj (PeriodDomainGeometryGeo_hform Q 1 x (e₁ k)) := by
    conv_lhs => rw [← he₁σ k]
    exact PeriodDomainGeometryGeo_hform_conj x (e₁ k)
  rw [map_smulₛₗ, he₂σ, h]

end BaseMap

section Proj

variable {n : ℤ} {Q : LinearMap.BilinForm ℚ V} {f : ℤ → ℕ}

theorem PeriodDomainGeometryGeo_hodgeProj_mem {G : d1b_Flag V} (hG : G ∈ d1_PeriodDomain n Q f)
    (r : ℤ) (x : ℂ ⊗[ℚ] V) : d1b_hodgeProj n G r x ∈ d1_hodgePiece n G (r, n - r) := by
  rw [d1b_hodgeProj, dif_pos (PeriodDomainGeometryGeo_hodgePiece_isCompl n Q f hG r)]
  exact Submodule.coe_mem _

theorem PeriodDomainGeometryGeo_hodgeProj_eq_zero_of_lt {G : d1b_Flag V}
    (hG : G ∈ d1_PeriodDomain n Q f) {p r : ℤ} (hr : r < p) {x : ℂ ⊗[ℚ] V} (hx : x ∈ G p) :
    d1b_hodgeProj n G r x = 0 := by
  rw [d1b_hodgeProj, dif_pos (PeriodDomainGeometryGeo_hodgePiece_isCompl n Q f hG r)]
  exact Submodule.coe_eq_zero.mpr (Submodule.projectionOnto_apply_of_mem_right _
    (Submodule.mem_sup_left (hG.1.hodge.antitone (by omega) hx)))

theorem PeriodDomainGeometryGeo_piece_eq_bot {G : d1b_Flag V} (hG : G ∈ d1_PeriodDomain n Q f)
    {c : ℤ} (hc : G c = ⊥) {r : ℤ} (hr : r ∉ Finset.Icc (n - c + 1) (c - 1)) :
    d1_hodgePiece n G (r, n - r) = ⊥ := by
  have hP : d1_hodgePiece n G (r, n - r) = G r ⊓ (G (n - r)).map (sigmaQ V) := by
    simp [d1_hodgePiece]
  rw [hP]
  rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hr
  rcases hr with hr | hr
  · have : G (n - r) = ⊥ := eq_bot_iff.mpr (hc ▸ hG.1.hodge.antitone (by omega))
    rw [this, Submodule.map_bot, inf_bot_eq]
  · have : G r = ⊥ := eq_bot_iff.mpr (hc ▸ hG.1.hodge.antitone (by omega))
    rw [this, bot_inf_eq]

/-- The Hodge projections over a window sum to the identity. -/
theorem PeriodDomainGeometryGeo_sum_hodgeProj {G : d1b_Flag V} (hG : G ∈ d1_PeriodDomain n Q f)
    {c : ℤ} (hc : G c = ⊥) (x : ℂ ⊗[ℚ] V) :
    ∑ r ∈ Finset.Icc (n - c + 1) (c - 1), d1b_hodgeProj n G r x = x := by
  classical
  have hint := d1_hodgePiece_isInternal hG.1.hodge
  have hx : x ∈ ⨆ i, d1_hodgePiece n G i := by rw [hint.submodule_iSup_eq_top]; trivial
  refine Submodule.iSup_induction (d1_hodgePiece n G)
    (motive := fun y ↦ ∑ r ∈ Finset.Icc (n - c + 1) (c - 1), d1b_hodgeProj n G r y = y) hx ?_ ?_ ?_
  · rintro ⟨r', s'⟩ y hy
    by_cases hrs : r' + s' = n
    · have hs : s' = n - r' := by omega
      subst hs
      by_cases hr' : r' ∈ Finset.Icc (n - c + 1) (c - 1)
      · rw [Finset.sum_eq_single r' (fun r _ hr ↦
          PeriodDomainGeometryGeo_hodgeProj_apply_of_mem_ne n Q f hG hr hy) (fun h ↦ absurd hr' h),
          PeriodDomainGeometryGeo_hodgeProj_apply_of_mem n Q f hG r' hy]
      · rw [PeriodDomainGeometryGeo_piece_eq_bot hG hc hr'] at hy
        rw [(Submodule.mem_bot ℂ).mp hy]
        simp
    · rw [d1_hodgePiece_supported n G _ hrs] at hy
      rw [(Submodule.mem_bot ℂ).mp hy]
      simp
  · simp
  · intro y z hy hz
    simp only [map_add, Finset.sum_add_distrib, hy, hz]

end Proj

/-- Conjugation of a linear map by `σ`.
Source: Deligne, Publ. Math. IHES 40 (1971), §1.1 (complex conjugation on `ℂ ⊗ V`). -/
def PeriodDomainGeometryGeo_conjMap (L : (ℂ ⊗[ℚ] V) →ₗ[ℂ] (ℂ ⊗[ℚ] V)) :
    (ℂ ⊗[ℚ] V) →ₗ[ℂ] (ℂ ⊗[ℚ] V) where
  toFun x := sigmaQ V (L (sigmaQ V x))
  map_add' x y := by simp only [map_add]
  map_smul' a x := by
    simp only [map_smulₛₗ, LinearMap.map_smul, RingHom.id_apply, Complex.conj_conj]

example : (ℂ ⊗[ℚ] V) →ₗ[ℂ] (ℂ ⊗[ℚ] V) := PeriodDomainGeometryGeo_conjMap LinearMap.id

theorem PeriodDomainGeometryGeo_conjMap_apply (L : (ℂ ⊗[ℚ] V) →ₗ[ℂ] (ℂ ⊗[ℚ] V)) (x : ℂ ⊗[ℚ] V) :
    PeriodDomainGeometryGeo_conjMap L x = sigmaQ V (L (sigmaQ V x)) := rfl

section Main

variable {n : ℤ} {Q : LinearMap.BilinForm ℚ V} {f : ℤ → ℕ}

/-- **`G_ℝ` acts transitively on the period domain.** -/
theorem PeriodDomainGeometryGeo_act_transitive {G₁ G₂ : d1b_Flag V}
    (h₁ : G₁ ∈ d1_PeriodDomain n Q f) (h₂ : G₂ ∈ d1_PeriodDomain n Q f) :
    ∃ g : (ℂ ⊗[ℚ] V) ≃ₗ[ℂ] (ℂ ⊗[ℚ] V), e1bor_IsRealIsometry Q g ∧ d1b_act g G₁ = G₂ := by
  classical
  have hs := h₁.1.symm
  have hdim : ∀ r, finrank ℂ (d1_hodgePiece n G₂ (r, n - r)) =
      finrank ℂ (d1_hodgePiece n G₁ (r, n - r)) := by
    intro r
    have e1 := PeriodDomainGeometryGeo_finrank_piece h₁ r
    have e2 := PeriodDomainGeometryGeo_finrank_piece h₂ r
    omega
  -- orthonormal families
  have hfam : ∀ r : ℤ, ∃ E₁ E₂ : Fin (finrank ℂ (d1_hodgePiece n G₁ (r, n - r))) → ℂ ⊗[ℚ] V,
      (∀ i, E₁ i ∈ d1_hodgePiece n G₁ (r, n - r)) ∧ (∀ i, E₂ i ∈ d1_hodgePiece n G₂ (r, n - r)) ∧
      (∀ i j, PeriodDomainGeometryGeo_hform Q (Iexp (2 * r - n)) (E₁ i) (E₁ j) =
        if i = j then 1 else 0) ∧
      (∀ i j, PeriodDomainGeometryGeo_hform Q (Iexp (2 * r - n)) (E₂ i) (E₂ j) =
        if i = j then 1 else 0) ∧
      Submodule.span ℂ (range E₁) = d1_hodgePiece n G₁ (r, n - r) ∧
      Submodule.span ℂ (range E₂) = d1_hodgePiece n G₂ (r, n - r) ∧
      (2 * r = n → (∀ i, sigmaQ V (E₁ i) = E₁ i) ∧ ∀ i, sigmaQ V (E₂ i) = E₂ i) := by
    intro r
    by_cases hr : 2 * r = n
    · have hc : Iexp (2 * r - n) = 1 := by rw [hr, sub_self, Iexp_zero]
      obtain ⟨e₁, he₁P, he₁σ, he₁o, he₁s⟩ := PeriodDomainGeometryGeo_exists_onb_real h₁ hr
      obtain ⟨e₂, he₂P, he₂σ, he₂o, he₂s⟩ := PeriodDomainGeometryGeo_exists_onb_real h₂ hr
      refine ⟨e₁, e₂ ∘ finCongr (hdim r).symm, he₁P, fun i ↦ he₂P _, ?_, ?_, he₁s, ?_,
        fun _ ↦ ⟨he₁σ, fun i ↦ he₂σ _⟩⟩
      · rw [hc]; exact he₁o
      · rw [hc]; intro i j
        simp only [Function.comp_apply, he₂o, (finCongr (hdim r).symm).injective.eq_iff]
      · rw [Set.range_comp, (finCongr (hdim r).symm).surjective.range_eq, Set.image_univ, he₂s]
    · obtain ⟨e₁, he₁P, he₁o, he₁s⟩ := PeriodDomainGeometryGeo_exists_onb (Q := Q) h₁ r
      obtain ⟨e₂, he₂P, he₂o, he₂s⟩ := PeriodDomainGeometryGeo_exists_onb (Q := Q) h₂ r
      refine ⟨e₁, e₂ ∘ finCongr (hdim r).symm, he₁P, fun i ↦ he₂P _, he₁o, ?_, he₁s, ?_,
        fun h ↦ absurd h hr⟩
      · intro i j
        simp only [Function.comp_apply, he₂o, (finCongr (hdim r).symm).injective.eq_iff]
      · rw [Set.range_comp, (finCongr (hdim r).symm).surjective.range_eq, Set.image_univ, he₂s]
  choose E₁ E₂ hE₁P hE₂P hE₁o hE₂o hE₁s hE₂s hEσ using hfam
  set base : ℤ → (ℂ ⊗[ℚ] V) →ₗ[ℂ] (ℂ ⊗[ℚ] V) := fun r ↦
    PeriodDomainGeometryGeo_baseMap Q (Iexp (2 * r - n)) (E₁ r) (E₂ r)
  set ψ : ℤ → (ℂ ⊗[ℚ] V) →ₗ[ℂ] (ℂ ⊗[ℚ] V) := fun r ↦
    if n ≤ 2 * r then base r else PeriodDomainGeometryGeo_conjMap (base (n - r))
  have hψup : ∀ r, n ≤ 2 * r → ψ r = base r := fun r hr ↦ if_pos hr
  have hψlow : ∀ r, ¬ n ≤ 2 * r → ψ r = PeriodDomainGeometryGeo_conjMap (base (n - r)) :=
    fun r hr ↦ if_neg hr
  have hconjP : ∀ (G : ℤ → Submodule ℂ (ℂ ⊗[ℚ] V)) (r : ℤ) (a : ℂ ⊗[ℚ] V),
      a ∈ d1_hodgePiece n G (r, n - r) → sigmaQ V a ∈ d1_hodgePiece n G (n - r, n - (n - r)) := by
    intro G r a ha
    have := Submodule.mem_map_of_mem (f := sigmaQ V) ha
    rw [d1_hodgePiece_conj n G r (n - r)] at this
    rwa [show n - (n - r) = r by ring]
  -- `ψ` maps pieces to pieces
  have hψmem : ∀ r, ∀ a ∈ d1_hodgePiece n G₁ (r, n - r), ψ r a ∈ d1_hodgePiece n G₂ (r, n - r) := by
    intro r a ha
    by_cases hr : n ≤ 2 * r
    · rw [hψup r hr, ← hE₂s r]
      exact PeriodDomainGeometryGeo_baseMap_mem _ _ a
    · rw [hψlow r hr, PeriodDomainGeometryGeo_conjMap_apply]
      have h1 : base (n - r) (sigmaQ V a) ∈ d1_hodgePiece n G₂ (n - r, n - (n - r)) := by
        rw [← hE₂s (n - r)]
        exact PeriodDomainGeometryGeo_baseMap_mem _ _ _
      have := hconjP G₂ (n - r) _ h1
      rwa [show n - (n - r) = r by ring] at this
  -- `ψ` commutes with conjugation
  have hψconj : ∀ r (a : ℂ ⊗[ℚ] V), ψ (n - r) (sigmaQ V a) = sigmaQ V (ψ r a) := by
    intro r a
    rcases lt_trichotomy n (2 * r) with hr | hr | hr
    · rw [hψlow (n - r) (by omega), hψup r hr.le, PeriodDomainGeometryGeo_conjMap_apply,
        sigmaQ_involutive, show n - (n - r) = r by ring]
    · have hnr : n - r = r := by omega
      have hc : Iexp (2 * r - n) = 1 := by rw [← hr, sub_self, Iexp_zero]
      rw [hnr, hψup r hr.le]
      simp only [base, hc]
      exact PeriodDomainGeometryGeo_baseMap_sigma (hEσ r hr.symm).1 (hEσ r hr.symm).2 a
    · rw [hψup (n - r) (by omega), hψlow r (by omega), PeriodDomainGeometryGeo_conjMap_apply,
        sigmaQ_involutive]
  -- `ψ` is injective on pieces
  have hψinj : ∀ r, ∀ a ∈ d1_hodgePiece n G₁ (r, n - r), ψ r a = 0 → a = 0 := by
    intro r a ha h0
    by_cases hr : n ≤ 2 * r
    · rw [hψup r hr] at h0
      exact PeriodDomainGeometryGeo_baseMap_injOn (hE₁o r) (hE₂o r) (by rw [hE₁s r]; exact ha) h0
    · rw [hψlow r hr, PeriodDomainGeometryGeo_conjMap_apply] at h0
      have h1 : base (n - r) (sigmaQ V a) = 0 := by
        have := congrArg (sigmaQ V) h0
        rwa [sigmaQ_involutive, map_zero] at this
      have h2 := PeriodDomainGeometryGeo_baseMap_injOn (hE₁o (n - r)) (hE₂o (n - r))
        (by rw [hE₁s (n - r)]; exact hconjP G₁ r a ha) h1
      have := congrArg (sigmaQ V) h2
      rwa [sigmaQ_involutive, map_zero] at this
  -- `ψ` preserves `Q_ℂ` on pairs of pieces
  have hIexp : ∀ m : ℤ, Iexp m ≠ 0 := fun m ↦ zpow_ne_zero _ Complex.I_ne_zero
  have hup : ∀ r, n ≤ 2 * r → ∀ a ∈ d1_hodgePiece n G₁ (r, n - r),
      ∀ b ∈ d1_hodgePiece n G₁ (n - r, n - (n - r)),
      Q.baseChange ℂ (ψ r a) (ψ (n - r) b) = Q.baseChange ℂ a b := by
    intro r hr a ha b hb
    have hb' : sigmaQ V b ∈ d1_hodgePiece n G₁ (r, n - r) := by
      have := hconjP G₁ (n - r) b hb
      rwa [show n - (n - (n - r)) = n - r by ring, show n - (n - r) = r by ring] at this
    have hbb : b = sigmaQ V (sigmaQ V b) := (sigmaQ_involutive V b).symm
    have hψb : ψ (n - r) b = sigmaQ V (ψ r (sigmaQ V b)) := by
      conv_lhs => rw [hbb]
      exact hψconj r _
    have hiso := PeriodDomainGeometryGeo_baseMap_isometry (hE₁o r) (hE₂o r)
      (by rw [hE₁s r]; exact ha) (by rw [hE₁s r]; exact hb')
    simp only [PeriodDomainGeometryGeo_hform] at hiso
    rw [hψb, hψup r hr]
    conv_rhs => rw [hbb]
    exact mul_left_cancel₀ (hIexp _) hiso
  have hpair : ∀ r s, ∀ a ∈ d1_hodgePiece n G₁ (r, n - r), ∀ b ∈ d1_hodgePiece n G₁ (s, n - s),
      Q.baseChange ℂ (ψ r a) (ψ s b) = Q.baseChange ℂ a b := by
    intro r s a ha b hb
    by_cases hsr : s = n - r
    · subst hsr
      by_cases hr : n ≤ 2 * r
      · exact hup r hr a ha b hb
      · have hb' : b ∈ d1_hodgePiece n G₁ (n - r, n - (n - r)) := hb
        have ha' : a ∈ d1_hodgePiece n G₁ (n - (n - r), n - (n - (n - r))) := by
          rw [show n - (n - r) = r by ring]; exact ha
        have h := hup (n - r) (by omega) b hb' a ha'
        rw [show n - (n - r) = r by ring] at h
        rw [d1hs_baseChange_symm hs, h, ← d1hs_baseChange_symm hs]
    · have hne : (s, n - s) ≠ (n - r, r) := fun h ↦ hsr (congrArg Prod.fst h)
      rw [d1_fiber_orthogonal h₂.1 r (n - r) s (n - s) hne _ (hψmem r a ha) _ (hψmem s b hb),
        d1_fiber_orthogonal h₁.1 r (n - r) s (n - s) hne _ ha _ hb]
  -- the window and the map
  obtain ⟨c, hc₁⟩ := h₁.1.hodge.separated
  have hc₂ : G₂ c = ⊥ := by
    rw [← Submodule.finrank_eq_zero, h₂.2 c, ← h₁.2 c, hc₁, finrank_bot]
  set W := Finset.Icc (n - c + 1) (c - 1)
  have hWs : ∀ r ∈ W, n - r ∈ W := by
    intro r hr
    simp only [W, Finset.mem_Icc] at hr ⊢
    omega
  set g : (ℂ ⊗[ℚ] V) →ₗ[ℂ] (ℂ ⊗[ℚ] V) := ∑ r ∈ W, (ψ r).comp (d1b_hodgeProj n G₁ r)
  have hgx : ∀ x, g x = ∑ r ∈ W, ψ r (d1b_hodgeProj n G₁ r x) := fun x ↦ by
    simp [g, LinearMap.sum_apply]
  have hgP : ∀ r ∈ W, ∀ a ∈ d1_hodgePiece n G₁ (r, n - r), g a = ψ r a := by
    intro r hr a ha
    rw [hgx, Finset.sum_eq_single r (fun s _ hsr ↦ by
      rw [PeriodDomainGeometryGeo_hodgeProj_apply_of_mem_ne n Q f h₁ hsr ha, map_zero])
      (fun h ↦ absurd hr h), PeriodDomainGeometryGeo_hodgeProj_apply_of_mem n Q f h₁ r ha]
  have hdec₁ := PeriodDomainGeometryGeo_sum_hodgeProj h₁ hc₁
  have hπ₁ := PeriodDomainGeometryGeo_hodgeProj_mem h₁
  -- `g` is an isometry
  have hiso : ∀ x y, Q.baseChange ℂ (g x) (g y) = Q.baseChange ℂ x y := by
    intro x y
    rw [hgx, hgx]
    conv_rhs => rw [← hdec₁ x, ← hdec₁ y]
    simp only [map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
    exact hpair s r _ (hπ₁ s x) _ (hπ₁ r y)
  -- `g` commutes with conjugation
  have hreal : ∀ x, g (sigmaQ V x) = sigmaQ V (g x) := by
    intro x
    conv_lhs => rw [← hdec₁ x]
    rw [map_sum, map_sum, hgx, map_sum]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hm := hconjP G₁ r _ (hπ₁ r x)
    rw [hgP (n - r) (hWs r hr) _ hm, hψconj]
  -- `g` carries `G₁` into `G₂`
  have hflag : ∀ p, ∀ x ∈ G₁ p, g x ∈ G₂ p := by
    intro p x hx
    rw [hgx]
    refine Submodule.sum_mem _ fun r _ ↦ ?_
    by_cases hrp : r < p
    · rw [PeriodDomainGeometryGeo_hodgeProj_eq_zero_of_lt h₁ hrp hx, map_zero]
      exact Submodule.zero_mem _
    · have hm := hψmem r _ (hπ₁ r x)
      have hle : d1_hodgePiece n G₂ (r, n - r) ≤ G₂ r := by
        intro y hy
        have : y ∈ G₂ r ⊓ (G₂ (n - r)).map (sigmaQ V) := by simpa [d1_hodgePiece] using hy
        exact this.1
      exact h₂.1.hodge.antitone (not_lt.mp hrp) (hle hm)
  -- `g` is injective
  have hinj : Function.Injective g := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro x hx
    have hx : g x = 0 := hx
    rw [Submodule.mem_bot]
    have hcomp : ∀ s ∈ W, d1b_hodgeProj n G₂ s (g x) = ψ s (d1b_hodgeProj n G₁ s x) := by
      intro s hs
      rw [hgx, map_sum, Finset.sum_eq_single s (fun r _ hrs ↦
        PeriodDomainGeometryGeo_hodgeProj_apply_of_mem_ne n Q f h₂ (Ne.symm hrs)
          (hψmem r _ (hπ₁ r x))) (fun h ↦ absurd hs h)]
      exact PeriodDomainGeometryGeo_hodgeProj_apply_of_mem n Q f h₂ s (hψmem s _ (hπ₁ s x))
    have hzero : ∀ s ∈ W, d1b_hodgeProj n G₁ s x = 0 := fun s hs ↦
      hψinj s _ (hπ₁ s x) (by rw [← hcomp s hs, hx, map_zero])
    rw [← hdec₁ x]
    exact Finset.sum_eq_zero hzero
  let e := LinearEquiv.ofInjectiveEndo g hinj
  refine ⟨e, ⟨hreal, hiso⟩, ?_⟩
  funext p
  apply Submodule.eq_of_le_of_finrank_eq
  · rintro _ ⟨x, hx, rfl⟩
    exact hflag p x hx
  · rw [show (d1b_act e G₁) p = (G₁ p).map e.toLinearMap from rfl, LinearEquiv.finrank_map_eq,
      h₁.2 p, h₂.2 p]

end Main

end HodgeLean.Foundations.Program
