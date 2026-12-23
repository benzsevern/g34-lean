module

public import HodgeLean.Foundations.Program.HeckeSpreadingDefs
public import HodgeLean.Papers.PrymModuliInterfaces
public import HodgeLean.Papers.PrymTransportInterfaces
public import HodgeLean.Papers.WeilIsogenyInterfaces
public import HodgeLean.Papers.WeilModuliInterfaces

@[expose] public section

/-! # Proofs for the Hecke spreading specification S1–S6

Each `_aux` theorem is restated in `HeckeSpreading.lean`.

* S1: matrix identities for the Cayley map.
* S2: the Lie algebra is the kernel of an integral matrix, so its rational points are dense
  (`hk_dense_ker`, through a generalized inverse); the Cayley chart and continuity of the
  inverse give density on `det(1 + g) ≠ 0`; a general `g` is `(a - bJ)((a + bJ) g)` with
  `J = ω/√3` and `t ↦ det((1 + g) + t J (g - 1))` a nonzero polynomial (its value at `i` is
  invertible).
* S3: an explicit element of `U(3, 3)` from the origin to `σ`, built in the eigenbasis from a
  pseudo-unitary block matrix `[[P, Aᴴ S], [A P, S]]` with `Pᴴ (1 - Aᴴ A) P = 1` and
  `Sᴴ (1 - A Aᴴ) S = 1` (spectral theorem), then made real through conjugation.
* S4: the image filtration satisfies `b60c_fixed_filtration_chart`; its matrix coordinate is
  `Q P⁻¹` for the eigen-coordinates `P`, `Q` of the moved negative frame, continuous in `g`.
* S5: the marking `e = I_τ ∘ g⁻¹ ∘ I_σ⁻¹` through the dual action of `g` on `b2b_dual`, fed to
  `b60c_uniformization`.
* S6: S3, S4b, S2, S5 and `g32tr_weilAlg_pullback`.
-/

noncomputable section
open scoped Matrix TensorProduct
open HodgeLean.Papers
namespace HodgeLean.Foundations.Program

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem hk_cayley_mem_unitary_aux {K : Type*} [Field K] [StarRing K] {H X : Matrix n n K}
    (hX : X ∈ hk_lie H) (hdet : (1 + X).det ≠ 0) :
    hk_cayley X ∈ hk_unitary H := by
  have hX : Xᴴ * H + H * X = 0 := hX
  set A := 1 + X with hA
  have hAu : IsUnit A.det := isUnit_iff_ne_zero.mpr hdet
  have hBu : IsUnit Aᴴ.det := by
    rw [Matrix.det_conjTranspose]; exact isUnit_iff_ne_zero.mpr (star_ne_zero.mpr hdet)
  have h1 : (1 - X)ᴴ * H = H * A := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.sub_mul, hA, Matrix.mul_add,
      Matrix.one_mul, Matrix.mul_one]
    rw [← sub_eq_zero]
    rw [show H - Xᴴ * H - (H + H * X) = -(Xᴴ * H + H * X) by abel, hX, neg_zero]
  have h2 : H * (1 - X) = Aᴴ * H := by
    rw [hA, Matrix.conjTranspose_add, Matrix.conjTranspose_one, Matrix.mul_sub, Matrix.add_mul,
      Matrix.one_mul, Matrix.mul_one]
    rw [← sub_eq_zero]
    rw [show H - H * X - (H + Xᴴ * H) = -(Xᴴ * H + H * X) by abel, hX, neg_zero]
  have hc : A * (1 - X) = (1 - X) * A := by
    rw [hA]; noncomm_ring
  show (hk_cayley X)ᴴ * H * hk_cayley X = H
  unfold hk_cayley
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_nonsing_inv, ← hA]
  calc Aᴴ⁻¹ * (1 - X)ᴴ * H * ((1 - X) * A⁻¹)
      = Aᴴ⁻¹ * ((1 - X)ᴴ * H) * (1 - X) * A⁻¹ := by simp only [Matrix.mul_assoc]
    _ = Aᴴ⁻¹ * H * (A * (1 - X)) * A⁻¹ := by rw [h1]; simp only [Matrix.mul_assoc]
    _ = Aᴴ⁻¹ * (H * (1 - X)) * (A * A⁻¹) := by rw [hc]; simp only [Matrix.mul_assoc]
    _ = H := by
      rw [h2, Matrix.mul_nonsing_inv _ hAu, Matrix.mul_one, ← Matrix.mul_assoc,
        Matrix.nonsing_inv_mul _ hBu, Matrix.one_mul]

theorem hk_cayley_mem_lie_aux {K : Type*} [Field K] [StarRing K] {H g : Matrix n n K}
    (hg : g ∈ hk_unitary H) (hdet : (1 + g).det ≠ 0) :
    hk_cayley g ∈ hk_lie H := by
  have hg : gᴴ * H * g = H := hg
  set A := 1 + g with hA
  have hAu : IsUnit A.det := isUnit_iff_ne_zero.mpr hdet
  have hBu : IsUnit Aᴴ.det := by
    rw [Matrix.det_conjTranspose]; exact isUnit_iff_ne_zero.mpr (star_ne_zero.mpr hdet)
  show (hk_cayley g)ᴴ * H + H * hk_cayley g = 0
  unfold hk_cayley
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_nonsing_inv, ← hA]
  clear_value A
  have key : Aᴴ * (Aᴴ⁻¹ * (1 - g)ᴴ * H + H * ((1 - g) * A⁻¹)) * A = 0 := by
    have e1 : Aᴴ * (Aᴴ⁻¹ * (1 - g)ᴴ * H) * A = (1 - g)ᴴ * H * A := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hBu, Matrix.one_mul,
        Matrix.mul_assoc]
    have e2 : Aᴴ * (H * ((1 - g) * A⁻¹)) * A = Aᴴ * H * (1 - g) := by
      simp only [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hAu, Matrix.mul_one]
    rw [Matrix.mul_add, Matrix.add_mul, e1, e2, hA, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_add, Matrix.conjTranspose_one]
    have : (1 - gᴴ) * H * (1 + g) + (1 + gᴴ) * H * (1 - g) = 2 * (H - gᴴ * H * g) := by
      noncomm_ring
    rw [this, hg, sub_self, mul_zero]
  set M := Aᴴ⁻¹ * (1 - g)ᴴ * H + H * ((1 - g) * A⁻¹)
  calc M = Aᴴ⁻¹ * Aᴴ * M * (A * A⁻¹) := by
        rw [Matrix.nonsing_inv_mul _ hBu, Matrix.mul_nonsing_inv _ hAu, Matrix.one_mul,
          Matrix.mul_one]
    _ = Aᴴ⁻¹ * (Aᴴ * M * A) * A⁻¹ := by simp only [Matrix.mul_assoc]
    _ = 0 := by rw [key, Matrix.mul_zero, Matrix.zero_mul]

private lemma hk_one_add_cayley {K : Type*} [Field K] {X : Matrix n n K}
    (hdet : (1 + X).det ≠ 0) :
    1 + hk_cayley X = (2 : K) • (1 + X)⁻¹ := by
  have hAu : IsUnit (1 + X).det := isUnit_iff_ne_zero.mpr hdet
  unfold hk_cayley
  calc 1 + (1 - X) * (1 + X)⁻¹ = ((1 + X) + (1 - X)) * (1 + X)⁻¹ := by
        rw [Matrix.add_mul (1 + X), Matrix.mul_nonsing_inv _ hAu]
    _ = (2 : K) • (1 + X)⁻¹ := by
        rw [show (1 + X) + (1 - X) = (2 : K) • (1 : Matrix n n K) by
          rw [two_smul]; abel, Matrix.smul_mul, Matrix.one_mul]

theorem hk_cayley_det_aux {K : Type*} [Field K] [CharZero K] {X : Matrix n n K}
    (hdet : (1 + X).det ≠ 0) :
    (1 + hk_cayley X).det ≠ 0 := by
  rw [hk_one_add_cayley hdet, Matrix.det_smul, Matrix.det_nonsing_inv,
    Ring.inverse_eq_inv']
  exact mul_ne_zero (pow_ne_zero _ two_ne_zero) (inv_ne_zero hdet)

theorem hk_cayley_cayley_aux {K : Type*} [Field K] [CharZero K] {X : Matrix n n K}
    (hdet : (1 + X).det ≠ 0) :
    hk_cayley (hk_cayley X) = X := by
  have hAu : IsUnit (1 + X).det := isUnit_iff_ne_zero.mpr hdet
  have hinv : (1 + hk_cayley X)⁻¹ = (2⁻¹ : K) • (1 + X) := by
    apply Matrix.inv_eq_right_inv
    rw [hk_one_add_cayley hdet, Matrix.smul_mul, Matrix.mul_smul, Matrix.nonsing_inv_mul _ hAu,
      smul_smul, mul_inv_cancel₀ (two_ne_zero), one_smul]
  have hsub : 1 - hk_cayley X = (2 : K) • (X * (1 + X)⁻¹) := by
    unfold hk_cayley
    calc 1 - (1 - X) * (1 + X)⁻¹ = ((1 + X) - (1 - X)) * (1 + X)⁻¹ := by
          rw [Matrix.sub_mul (1 + X), Matrix.mul_nonsing_inv _ hAu]
      _ = (2 : K) • (X * (1 + X)⁻¹) := by
          rw [show (1 + X) - (1 - X) = (2 : K) • X by rw [two_smul]; abel, Matrix.smul_mul]
  rw [show hk_cayley (hk_cayley X) = (1 - hk_cayley X) * (1 + hk_cayley X)⁻¹ from rfl]
  rw [hsub, hinv, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ (two_ne_zero),
    one_smul, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hAu, Matrix.mul_one]

private lemma hk_inv_commute {K : Type*} [Field K] {A Ω : Matrix n n K}
    (h : A * Ω = Ω * A) : A⁻¹ * Ω = Ω * A⁻¹ := by
  by_cases hA : IsUnit A.det
  · calc A⁻¹ * Ω = A⁻¹ * (Ω * A) * A⁻¹ := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hA, Matrix.mul_one]
      _ = A⁻¹ * (A * Ω) * A⁻¹ := by rw [h]
      _ = Ω * A⁻¹ := by
          rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hA, Matrix.one_mul]
  · rw [Matrix.nonsing_inv_apply_not_isUnit _ hA, Matrix.zero_mul, Matrix.mul_zero]

theorem hk_cayley_commute_aux {K : Type*} [Field K] {X Ω : Matrix n n K}
    (h : X * Ω = Ω * X) :
    hk_cayley X * Ω = Ω * hk_cayley X := by
  have h1 : (1 + X) * Ω = Ω * (1 + X) := by
    rw [Matrix.add_mul, Matrix.mul_add, h, Matrix.one_mul, Matrix.mul_one]
  have h2 : (1 - X) * Ω = Ω * (1 - X) := by
    rw [Matrix.sub_mul, Matrix.mul_sub, h, Matrix.one_mul, Matrix.mul_one]
  unfold hk_cayley
  rw [Matrix.mul_assoc, hk_inv_commute h1, ← Matrix.mul_assoc, h2, Matrix.mul_assoc]

theorem hk_cayley_map_aux {K L : Type*} [Field K] [Field L] (f : K →+* L)
    (X : Matrix n n K) :
    (hk_cayley X).map f = hk_cayley (X.map f) := by
  have hm : ∀ M : Matrix n n K, M.map f = f.mapMatrix M := fun _ => rfl
  have hinv : ((1 + X)⁻¹).map f = (1 + X.map f)⁻¹ := by
    have e : 1 + X.map f = f.mapMatrix (1 + X) := by rw [map_add, map_one]; rfl
    rw [e]
    by_cases hA : IsUnit (1 + X).det
    · symm
      apply Matrix.inv_eq_left_inv
      rw [hm, ← map_mul, Matrix.nonsing_inv_mul _ hA, map_one]
    · have h0 : (1 + X).det = 0 := by rwa [isUnit_iff_ne_zero, not_not] at hA
      have hA' : ¬ IsUnit (f.mapMatrix (1 + X)).det := by
        rw [← RingHom.map_det, h0, map_zero]; exact not_isUnit_zero
      rw [Matrix.nonsing_inv_apply_not_isUnit _ hA, Matrix.nonsing_inv_apply_not_isUnit _ hA']
      simp
  unfold hk_cayley
  rw [hm, map_mul, map_sub, map_one, ← hm ((1 + X)⁻¹), hinv]
  rfl

lemma hk_ratCast_eq (q : Matrix hk_ι hk_ι ℚ) : hk_ratCast q = (Rat.castHom ℝ).mapMatrix q := rfl

lemma hk_ratCast_intCast (M : Matrix hk_ι hk_ι ℤ) :
    hk_ratCast (M.map (Int.cast : ℤ → ℚ)) = M.map (Int.cast : ℤ → ℝ) := by
  ext i j; simp [hk_ratCast]

lemma hk_ratCast_mem_group {q : Matrix hk_ι hk_ι ℚ} (hq : q ∈ hk_group ℚ) :
    hk_ratCast q ∈ hk_group ℝ := by
  obtain ⟨h1, h2⟩ := hq
  have h1 : qᴴ * hk_E.map (Int.cast : ℤ → ℚ) * q = hk_E.map (Int.cast : ℤ → ℚ) := h1
  refine ⟨?_, ?_⟩
  · show (hk_ratCast q)ᴴ * _ * _ = _
    rw [← hk_ratCast_intCast, Matrix.conjTranspose_eq_transpose_of_trivial]
    rw [Matrix.conjTranspose_eq_transpose_of_trivial] at h1
    rw [show (hk_ratCast q)ᵀ = hk_ratCast qᵀ from (Matrix.transpose_map ..).symm]
    simp only [hk_ratCast_eq, ← map_mul, h1]
  · rw [← hk_ratCast_intCast, hk_ratCast_eq, hk_ratCast_eq, ← map_mul, ← map_mul, h2]

lemma hk_exists_genInv {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (M : Matrix κ ι ℚ) : ∃ B : Matrix ι κ ℚ, M * B * M = M := by
  set A := Matrix.toLin' M
  obtain ⟨g, hg⟩ := LinearMap.exists_rightInverse_of_surjective A.rangeRestrict
    (LinearMap.range_rangeRestrict A)
  obtain ⟨π, hπ⟩ := LinearMap.exists_leftInverse_of_injective (LinearMap.range A).subtype
    (Submodule.ker_subtype _)
  refine ⟨LinearMap.toMatrix' (g ∘ₗ π), ?_⟩
  apply Matrix.toLin'.injective
  rw [Matrix.toLin'_mul, Matrix.toLin'_mul, Matrix.toLin'_toMatrix']
  apply LinearMap.ext
  intro v
  simp only [LinearMap.comp_apply]
  have h1 : π (A v) = A.rangeRestrict v := by
    have := LinearMap.congr_fun hπ (A.rangeRestrict v)
    simpa using this
  rw [show Matrix.toLin' M = A from rfl, h1]
  have h2 := LinearMap.congr_fun hg (A.rangeRestrict v)
  simp only [LinearMap.comp_apply, LinearMap.id_apply] at h2
  have := congrArg Subtype.val h2
  simpa using this

lemma hk_dense_ker {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (M : Matrix κ ι ℚ) {x : ι → ℝ} (hx : M.map (Rat.cast : ℚ → ℝ) *ᵥ x = 0) :
    x ∈ closure ((fun q : ι → ℚ => fun i => (q i : ℝ)) '' {q | M *ᵥ q = 0}) := by
  obtain ⟨B, hB⟩ := hk_exists_genInv M
  set f := Rat.castHom ℝ
  let P : Matrix ι ι ℝ := (B * M).map f
  let Φ : (ι → ℝ) → (ι → ℝ) := fun y => y - P *ᵥ y
  have hΦc : Continuous Φ := continuous_id.sub (continuous_const.matrix_mulVec continuous_id)
  have hΦx : Φ x = x := by
    simp only [Φ, P, Matrix.map_mul, ← Matrix.mulVec_mulVec]
    rw [show M.map f = M.map (Rat.cast : ℚ → ℝ) from rfl, hx, Matrix.mulVec_zero, sub_zero]
  have hdense : DenseRange (fun q : ι → ℚ => fun i => (q i : ℝ)) :=
    DenseRange.piMap (fun _ => Rat.denseRange_cast)
  have hmem : x ∈ closure (Φ '' Set.range (fun q : ι → ℚ => fun i => (q i : ℝ))) := by
    rw [← hΦx]
    exact mem_closure_image hΦc.continuousAt (hdense x)
  refine closure_mono ?_ hmem
  rintro _ ⟨_, ⟨q, rfl⟩, rfl⟩
  refine ⟨q - (B * M) *ᵥ q, ?_, ?_⟩
  · show M *ᵥ (q - (B * M) *ᵥ q) = 0
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hB, sub_self]
  · ext i
    simp only [Φ, P, Pi.sub_apply, Rat.cast_sub]
    congr 1
    have := RingHom.map_mulVec f (B * M) q i
    simpa [f, Function.comp_def] using this


/-- The linear equations of `hk_lieAlg` on the entries of a matrix: the `inl` rows are the
entries of `Xᵀ E + E X`, the `inr` rows those of `X ω - ω X`.
Source: the definitions `hk_lie`, `hk_lieAlg`; Bourbaki, *Algèbre*, Ch. II, §8. -/
def hk_lieEqs (R : Type*) [CommRing R] :
    Matrix ((hk_ι × hk_ι) ⊕ (hk_ι × hk_ι)) (hk_ι × hk_ι) R :=
  Matrix.of fun r p => Sum.elim
    (fun ab : hk_ι × hk_ι =>
      (if p.2 = ab.1 then hk_E.map (Int.cast : ℤ → R) p.1 ab.2 else 0) +
      (if p.2 = ab.2 then hk_E.map (Int.cast : ℤ → R) ab.1 p.1 else 0))
    (fun ab : hk_ι × hk_ι =>
      (if p.1 = ab.1 then hk_Omega.map (Int.cast : ℤ → R) p.2 ab.2 else 0) -
      (if p.2 = ab.2 then hk_Omega.map (Int.cast : ℤ → R) ab.1 p.1 else 0)) r

example : hk_lieEqs ℚ (Sum.inr ((0, 0), (0, 0))) ((0, 0), (0, 0)) = 0 := by
  simp [hk_lieEqs]

lemma hk_sum_snd {α β M : Type*} [Fintype α] [Fintype β] [DecidableEq β] [AddCommMonoid M]
    (c : β) (G : α × β → M) :
    (∑ p : α × β, if p.2 = c then G p else 0) = ∑ a, G (a, c) := by
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]

lemma hk_sum_fst {α β M : Type*} [Fintype α] [Fintype β] [DecidableEq α] [AddCommMonoid M]
    (c : α) (G : α × β → M) :
    (∑ p : α × β, if p.1 = c then G p else 0) = ∑ b, G (c, b) := by
  rw [Fintype.sum_prod_type, Finset.sum_eq_single c]
  · simp
  · intro b _ hb
    simp [hb]
  · simp

lemma hk_lieEqs_mulVec_inl {R : Type*} [CommRing R] (X : Matrix hk_ι hk_ι R)
    (ab : hk_ι × hk_ι) :
    (hk_lieEqs R *ᵥ fun p => X p.1 p.2) (Sum.inl ab) =
      (Xᵀ * hk_E.map (Int.cast : ℤ → R) + hk_E.map (Int.cast : ℤ → R) * X) ab.1 ab.2 := by
  simp only [Matrix.mulVec, dotProduct, hk_lieEqs, Matrix.of_apply, Sum.elim_inl, add_mul,
    ite_mul, zero_mul, Finset.sum_add_distrib, hk_sum_snd]
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, mul_comm]

lemma hk_lieEqs_mulVec_inr {R : Type*} [CommRing R] (X : Matrix hk_ι hk_ι R)
    (ab : hk_ι × hk_ι) :
    (hk_lieEqs R *ᵥ fun p => X p.1 p.2) (Sum.inr ab) =
      (X * hk_Omega.map (Int.cast : ℤ → R) - hk_Omega.map (Int.cast : ℤ → R) * X) ab.1 ab.2 := by
  simp only [Matrix.mulVec, dotProduct, hk_lieEqs, Matrix.of_apply, Sum.elim_inr, sub_mul,
    ite_mul, zero_mul, Finset.sum_sub_distrib, hk_sum_snd, hk_sum_fst]
  simp only [Matrix.sub_apply, Matrix.mul_apply, mul_comm]

lemma hk_mem_lieAlg_iff {R : Type*} [CommRing R] [StarRing R] [TrivialStar R]
    (X : Matrix hk_ι hk_ι R) :
    X ∈ hk_lieAlg R ↔ (hk_lieEqs R *ᵥ fun p => X p.1 p.2) = 0 := by
  constructor
  · rintro ⟨h1, h2⟩
    have h1 : Xᴴ * _ + _ * X = 0 := h1
    rw [Matrix.conjTranspose_eq_transpose_of_trivial] at h1
    funext r
    rcases r with ab | ab
    · rw [hk_lieEqs_mulVec_inl, h1]; rfl
    · rw [hk_lieEqs_mulVec_inr, h2, sub_self]; rfl
  · intro h
    refine ⟨?_, ?_⟩
    · show Xᴴ * _ + _ * X = 0
      rw [Matrix.conjTranspose_eq_transpose_of_trivial]
      ext a b
      have := congrFun h (Sum.inl (a, b))
      rwa [hk_lieEqs_mulVec_inl] at this
    · rw [← sub_eq_zero]
      ext a b
      have := congrFun h (Sum.inr (a, b))
      rwa [hk_lieEqs_mulVec_inr] at this

lemma hk_lieEqs_map : (hk_lieEqs ℚ).map (Rat.cast : ℚ → ℝ) = hk_lieEqs ℝ := by
  ext r p
  rcases r with ab | ab <;> simp [hk_lieEqs, apply_ite (Rat.cast : ℚ → ℝ)]

theorem hk_lieAlg_dense_aux {X : Matrix hk_ι hk_ι ℝ} (hX : X ∈ hk_lieAlg ℝ) :
    X ∈ closure (hk_ratCast '' hk_lieAlg ℚ) := by
  rw [hk_mem_lieAlg_iff, ← hk_lieEqs_map] at hX
  have h := hk_dense_ker (hk_lieEqs ℚ) hX
  let U : (hk_ι × hk_ι → ℝ) → Matrix hk_ι hk_ι ℝ := fun w => Matrix.of fun i j => w (i, j)
  have hU : Continuous U :=
    continuous_pi fun i => continuous_pi fun j => continuous_apply (i, j)
  have hX' : X = U (fun p => X p.1 p.2) := rfl
  rw [hX']
  refine closure_mono ?_ (mem_closure_image hU.continuousAt h)
  rintro _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩
  refine ⟨Matrix.of fun i j => q (i, j), ?_, rfl⟩
  rw [hk_mem_lieAlg_iff]
  exact hq

lemma hk_cayley_continuousAt {X : Matrix hk_ι hk_ι ℝ} (h : (1 + X).det ≠ 0) :
    ContinuousAt hk_cayley X := by
  have e : (hk_cayley : Matrix hk_ι hk_ι ℝ → Matrix hk_ι hk_ι ℝ) =
      fun Y => (1 - Y) * ((1 + Y).det⁻¹ • (1 + Y).adjugate) := by
    funext Y
    simp only [hk_cayley, Matrix.inv_def, Ring.inverse_eq_inv']
  rw [e]
  have hc : Continuous fun Y : Matrix hk_ι hk_ι ℝ => 1 + Y := continuous_const.add continuous_id
  have h1 : ContinuousAt (fun Y : Matrix hk_ι hk_ι ℝ => (1 + Y).det⁻¹) X :=
    hc.matrix_det.continuousAt.inv₀ h
  have h2 : ContinuousAt (fun Y : Matrix hk_ι hk_ι ℝ => (1 + Y).adjugate) X :=
    hc.matrix_adjugate.continuousAt
  exact (continuousAt_const.sub continuousAt_id).mul (h1.smul h2)

lemma hk_det_one_add_ratCast {Z : Matrix hk_ι hk_ι ℚ} (h : (1 + hk_ratCast Z).det ≠ 0) :
    (1 + Z).det ≠ 0 := by
  intro h0
  apply h
  have : 1 + hk_ratCast Z = (Rat.castHom ℝ).mapMatrix (1 + Z) := by
    rw [map_add, map_one]; rfl
  rw [this, ← RingHom.map_det, h0, map_zero]

theorem hk_chart_dense_aux {g : Matrix hk_ι hk_ι ℝ} (hg : g ∈ hk_group ℝ)
    (hdet : (1 + g).det ≠ 0) :
    g ∈ closure (hk_ratCast '' hk_group ℚ) := by
  obtain ⟨hgu, hgc⟩ := hg
  have hXlie : hk_cayley g ∈ hk_lieAlg ℝ :=
    ⟨hk_cayley_mem_lie_aux hgu hdet, hk_cayley_commute_aux hgc⟩
  have hXdet := hk_cayley_det_aux hdet
  have hXg : hk_cayley (hk_cayley g) = g := hk_cayley_cayley_aux hdet
  have hO : IsOpen {Y : Matrix hk_ι hk_ι ℝ | (1 + Y).det ≠ 0} :=
    isOpen_ne_fun (continuous_const.add continuous_id).matrix_det continuous_const
  have hX : hk_cayley g ∈ closure ({Y : Matrix hk_ι hk_ι ℝ | (1 + Y).det ≠ 0} ∩
      hk_ratCast '' hk_lieAlg ℚ) :=
    hO.inter_closure ⟨hXdet, hk_lieAlg_dense_aux hXlie⟩
  have h := ContinuousWithinAt.mem_closure_image
    (hk_cayley_continuousAt hXdet).continuousWithinAt hX
  rw [hXg] at h
  refine closure_mono ?_ h
  rintro _ ⟨_, ⟨hYdet, Z, hZ, rfl⟩, rfl⟩
  have hZdet := hk_det_one_add_ratCast hYdet
  exact ⟨hk_cayley Z, ⟨hk_cayley_mem_unitary_aux hZ.1 hZdet, hk_cayley_commute_aux hZ.2⟩,
    hk_cayley_map_aux (Rat.castHom ℝ) Z⟩

lemma hk_Omega_apply (p q : hk_ι) : hk_Omega p q =
    if p.1 = q.1 then (if p.2 = 0 then (if q.2 = 1 then -3 else 0)
      else (if q.2 = 0 then 1 else 0)) else 0 := by
  obtain ⟨i, a⟩ := p
  obtain ⟨j, b⟩ := q
  simp only [hk_Omega, LinearMap.toMatrix'_apply, b60_omega, LinearMap.coe_mk, AddHom.coe_mk,
    Pi.single_apply, Prod.mk.injEq]
  fin_cases a <;> fin_cases b <;> by_cases h : i = j <;> simp [h, eq_comm]

lemma hk_E_apply (p q : hk_ι) : hk_E p q =
    if p.1 = q.1 then (if p.2 = 0 then (if q.2 = 1 then b60_diag p.1 else 0)
      else (if q.2 = 0 then -b60_diag p.1 else 0)) else 0 := by
  obtain ⟨i, a⟩ := p
  obtain ⟨j, b⟩ := q
  simp only [hk_E, LinearMap.toMatrix₂'_apply, b60_E, LinearMap.coe_mk, AddHom.coe_mk,
    Pi.single_apply, Prod.mk.injEq]
  fin_cases a <;> fin_cases b <;> by_cases h : i = j <;> simp [h, eq_comm]


lemma hk_Omega_sq : hk_Omega * hk_Omega = (-3 : ℤ) • (1 : Matrix hk_ι hk_ι ℤ) := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [Matrix.mul_apply, hk_Omega_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
    Matrix.smul_apply, Matrix.one_apply, Prod.mk.injEq]
  fin_cases a <;> fin_cases b <;> by_cases h : i = j <;> simp [h, Finset.sum_ite_eq']

lemma hk_Omega_E : hk_Omegaᵀ * hk_E = -(hk_E * hk_Omega) := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [Matrix.mul_apply, Matrix.transpose_apply, hk_Omega_apply, hk_E_apply,
    Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.neg_apply]
  fin_cases a <;> fin_cases b <;> by_cases h : i = j <;> simp [h, eq_comm, mul_comm]

lemma hk_diag_ne_zero (i : Fin 6) : b60_diag i ≠ 0 := by
  fin_cases i <;> decide

lemma hk_E_det_ne_zero : (hk_E.map (Int.cast : ℤ → ℝ)).det ≠ 0 := by
  let Einv : Matrix hk_ι hk_ι ℝ := Matrix.of fun p q =>
    if p.1 = q.1 then (if p.2 = 0 then (if q.2 = 1 then -((b60_diag p.1 : ℝ))⁻¹ else 0)
      else (if q.2 = 0 then ((b60_diag p.1 : ℝ))⁻¹ else 0)) else 0
  have h : hk_E.map (Int.cast : ℤ → ℝ) * Einv = 1 := by
    ext ⟨i, a⟩ ⟨j, b⟩
    have hd : (b60_diag i : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (hk_diag_ne_zero i)
    simp only [Matrix.mul_apply, Matrix.map_apply, hk_E_apply, Einv, Matrix.of_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two, Matrix.one_apply, Prod.mk.injEq]
    fin_cases a <;> fin_cases b <;>
    · by_cases h : i = j
      · subst h; simp [hd]
      · simp [h]
  intro h0
  have := congrArg Matrix.det h
  rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at this
  exact zero_ne_one this

open Polynomial in
lemma hk_exists_det_ne {m : Type*} [Fintype m] [DecidableEq m] (A B : Matrix m m ℝ)
    (h : (A.map (algebraMap ℝ ℂ) + Complex.I • B.map (algebraMap ℝ ℂ)).det ≠ 0) :
    ∃ t : ℝ, (A + t • B).det ≠ 0 := by
  let M : Matrix m m ℝ[X] := A.map C + (X : ℝ[X]) • B.map C
  have hev : ∀ t : ℝ, M.det.eval t = (A + t • B).det := by
    intro t
    rw [← coe_evalRingHom, RingHom.map_det]
    congr 1
    ext i j
    simp [M]
    ring
  have hp : M.det ≠ 0 := by
    intro h0
    apply h
    have := congrArg (eval₂RingHom (algebraMap ℝ ℂ) Complex.I) h0
    rw [map_zero, RingHom.map_det] at this
    rw [← this]
    congr 1
    ext i j
    simp [M]
    ring
  obtain ⟨t, -, ht⟩ := Set.infinite_univ.exists_notMem_finset M.det.roots.toFinset
  refine ⟨t, ?_⟩
  rw [← hev]
  intro h0
  apply ht
  rw [Multiset.mem_toFinset, mem_roots hp]
  exact h0

lemma hk_det_K_ne {m : Type*} [Fintype m] [DecidableEq m] (K g G : Matrix m m ℂ)
    (hK : K * K = 1) (hc : g * K = K * g) (hG : g * G = 1) :
    ((1 - K) + (1 + K) * g).det ≠ 0 := by
  have h1 : (1 + K) * (1 - K) = 0 := by
    rw [show (1 + K) * (1 - K) = 1 - K * K by noncomm_ring, hK, sub_self]
  have hm : g * (1 - K) = (1 - K) * g := by
    rw [mul_sub, sub_mul, hc, mul_one, one_mul]
  have hp : g * (1 + K) = (1 + K) * g := by
    rw [mul_add, add_mul, hc, mul_one, one_mul]
  have hXY : ((1 - K) + (1 + K) * g) * ((1 - K) + (1 + K) * G) = (4 : ℂ) • 1 := by
    have e : ((1 - K) + (1 + K) * g) * ((1 - K) + (1 + K) * G) =
        (1 - K) * (1 - K) + (1 - K) * (1 + K) * G + (1 + K) * (g * (1 - K)) +
          (1 + K) * (g * (1 + K) * G) := by
      noncomm_ring
    have t1 : (1 - K) * (1 + K) * G = 0 := by
      rw [show (1 - K) * (1 + K) = 1 - K * K by noncomm_ring, hK, sub_self, zero_mul]
    have t2 : (1 + K) * ((1 - K) * g) = 0 := by rw [← mul_assoc, h1, zero_mul]
    have t3 : (1 + K) * ((1 + K) * g * G) = (1 + K) * (1 + K) := by
      rw [mul_assoc (1 + K) g G, hG, mul_one]
    rw [e, hm, hp, t1, t2, t3, add_zero, add_zero,
      show (1 - K) * (1 - K) + (1 + K) * (1 + K) = 1 + 1 + (K * K + K * K) by
        simp only [mul_sub, sub_mul, mul_add, add_mul, one_mul, mul_one]; abel, hK]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply]
    by_cases hij : i = j
    · simp [hij]; norm_num
    · simp [hij]
  intro h0
  have := congrArg Matrix.det hXY
  rw [Matrix.det_mul, h0, zero_mul, Matrix.det_smul, Matrix.det_one, mul_one] at this
  exact (pow_ne_zero _ (by norm_num : (4 : ℂ) ≠ 0)) this.symm

lemma hk_group_mul {R : Type*} [CommRing R] [StarRing R] [TrivialStar R]
    {g h : Matrix hk_ι hk_ι R} (hg : g ∈ hk_group R) (hh : h ∈ hk_group R) :
    g * h ∈ hk_group R := by
  obtain ⟨hg1, hg2⟩ := hg
  obtain ⟨hh1, hh2⟩ := hh
  have hg1 : gᴴ * _ * g = _ := hg1
  have hh1 : hᴴ * _ * h = _ := hh1
  refine ⟨?_, ?_⟩
  · show (g * h)ᴴ * _ * (g * h) = _
    calc (g * h)ᴴ * _ * (g * h) = hᴴ * (gᴴ * hk_E.map (Int.cast : ℤ → R) * g) * h := by
          simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = _ := by rw [hg1, hh1]
  · rw [Matrix.mul_assoc, hh2, ← Matrix.mul_assoc, hg2, Matrix.mul_assoc]

/-- The real matrix of `ω / √3` on `ℝ ⊗ b60_Lattice`: a complex structure (`J² = -1`) commuting with
`ω`, so that `a + b J` with `a² + b² = 1` is a real point of `U(b60_H)`. Source: the unit scalars of
`K ⊗ ℝ`; `b60_omega_square`. -/
def hk_J : Matrix hk_ι hk_ι ℝ := (Real.sqrt 3)⁻¹ • hk_Omega.map (Int.cast : ℤ → ℝ)

example : hk_J = (Real.sqrt 3)⁻¹ • hk_Omega.map (Int.cast : ℤ → ℝ) := rfl

lemma hk_OmegaR_sq : hk_Omega.map (Int.cast : ℤ → ℝ) * hk_Omega.map (Int.cast : ℤ → ℝ) =
    (-3 : ℝ) • 1 := by
  rw [show hk_Omega.map (Int.cast : ℤ → ℝ) = (Int.castRingHom ℝ).mapMatrix hk_Omega from rfl,
    ← map_mul, hk_Omega_sq, map_zsmul, map_one, ← Int.cast_smul_eq_zsmul ℝ]
  norm_num

lemma hk_OmegaR_E : (hk_Omega.map (Int.cast : ℤ → ℝ))ᵀ * hk_E.map (Int.cast : ℤ → ℝ) =
    -(hk_E.map (Int.cast : ℤ → ℝ) * hk_Omega.map (Int.cast : ℤ → ℝ)) := by
  have := congrArg (Int.castRingHom ℝ).mapMatrix hk_Omega_E
  rw [map_mul, map_neg, map_mul] at this
  rw [← Matrix.transpose_map]
  exact this

lemma hk_J_sq : hk_J * hk_J = -1 := by
  have h3 : (Real.sqrt 3)⁻¹ * (Real.sqrt 3)⁻¹ = (3 : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
  rw [hk_J, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hk_OmegaR_sq, smul_smul, h3]
  norm_num

lemma hk_J_E : hk_Jᵀ * hk_E.map (Int.cast : ℤ → ℝ) = -(hk_E.map (Int.cast : ℤ → ℝ) * hk_J) := by
  rw [hk_J, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, hk_OmegaR_E, smul_neg]

lemma hk_J_comm {g : Matrix hk_ι hk_ι ℝ} (hg : g ∈ hk_group ℝ) : g * hk_J = hk_J * g := by
  rw [hk_J, Matrix.mul_smul, Matrix.smul_mul, hg.2]

lemma hk_J_mul (x y u v : ℝ) :
    (x • 1 + y • hk_J) * (u • 1 + v • hk_J) = (x * u - y * v) • 1 + (x * v + y * u) • hk_J := by
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    Matrix.mul_one, hk_J_sq]
  module

lemma hk_J_det_ne {x y : ℝ} (h : x ^ 2 + y ^ 2 ≠ 0) : (x • 1 + y • hk_J).det ≠ 0 := by
  have e := hk_J_mul x y x (-y)
  rw [show x * x - y * -y = x ^ 2 + y ^ 2 by ring, show x * -y + y * x = 0 by ring, zero_smul,
    add_zero] at e
  intro h0
  have := congrArg Matrix.det e
  rw [Matrix.det_mul, h0, zero_mul, Matrix.det_smul, Matrix.det_one, mul_one] at this
  exact pow_ne_zero _ h this.symm

lemma hk_J_mem {a b : ℝ} (hab : a ^ 2 + b ^ 2 = 1) : a • 1 + b • hk_J ∈ hk_group ℝ := by
  refine ⟨?_, ?_⟩
  · show (a • 1 + b • hk_J)ᴴ * _ * _ = _
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    simp only [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one,
      Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one, hk_J_E, Matrix.neg_mul, Matrix.mul_assoc, hk_J_sq, Matrix.mul_neg, neg_neg,
      smul_neg]
    calc _ = (a ^ 2 + b ^ 2) • hk_E.map (Int.cast : ℤ → ℝ) := by module
      _ = _ := by rw [hab, one_smul]
  · simp only [hk_J, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one]

theorem hk_rational_dense_aux {g : Matrix hk_ι hk_ι ℝ} (hg : g ∈ hk_group ℝ) :
    g ∈ closure (hk_ratCast '' hk_group ℚ) := by
  -- `g` is invertible
  have hgdet : IsUnit g.det := by
    have h1 : gᴴ * _ * g = _ := hg.1
    rw [Matrix.conjTranspose_eq_transpose_of_trivial] at h1
    have := congrArg Matrix.det h1
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at this
    refine isUnit_iff_ne_zero.mpr fun h0 => hk_E_det_ne_zero ?_
    rw [← this, h0, zero_mul, zero_mul]
  -- a real `t` with `det((1 + g) + t J (g - 1)) ≠ 0`
  let f := (algebraMap ℝ ℂ).mapMatrix (m := hk_ι)
  have hC : ((1 + g).map (algebraMap ℝ ℂ) +
      Complex.I • (hk_J * (g - 1)).map (algebraMap ℝ ℂ)).det ≠ 0 := by
    have hK : (Complex.I • f hk_J) * (Complex.I • f hk_J) = 1 := by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← map_mul, hk_J_sq, map_neg, map_one,
        Complex.I_mul_I, neg_one_smul, neg_neg]
    have hc : f g * (Complex.I • f hk_J) = (Complex.I • f hk_J) * f g := by
      rw [Matrix.mul_smul, Matrix.smul_mul, ← map_mul, ← map_mul, hk_J_comm hg]
    have hG : f g * f g⁻¹ = 1 := by
      rw [← map_mul, Matrix.mul_nonsing_inv _ hgdet, map_one]
    have := hk_det_K_ne _ _ _ hK hc hG
    convert this using 2
    show f (1 + g) + Complex.I • f (hk_J * (g - 1)) = _
    rw [map_add, map_one, map_mul, map_sub, map_one, Matrix.mul_sub, Matrix.mul_one,
      smul_sub, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul]
    abel
  obtain ⟨t, ht⟩ := hk_exists_det_ne _ _ hC
  have ht2 : (1 + t ^ 2 : ℝ) ≠ 0 := by positivity
  set a : ℝ := (1 - t ^ 2) / (1 + t ^ 2)
  set b : ℝ := 2 * t / (1 + t ^ 2)
  have hab : a ^ 2 + b ^ 2 = 1 := by
    simp only [a, b]; field_simp; ring
  have h1a : (1 + a) ^ 2 + (-b) ^ 2 ≠ 0 := by
    have : 1 + a = 2 / (1 + t ^ 2) := by simp only [a]; field_simp; ring
    rw [this]; positivity
  have hL1 := hk_J_mem (a := a) (b := -b) (by rw [neg_sq]; exact hab)
  have hL2 := hk_group_mul (hk_J_mem hab) hg
  have hprod : (a • 1 + (-b) • hk_J) * ((a • 1 + b • hk_J) * g) = g := by
    rw [← Matrix.mul_assoc, hk_J_mul, show a * a - -b * b = a ^ 2 + b ^ 2 by ring, hab,
      show a * b + -b * a = 0 by ring, zero_smul, add_zero, one_smul, Matrix.one_mul]
  have hdet1 : (1 + (a • 1 + (-b) • hk_J)).det ≠ 0 := by
    rw [show (1 : Matrix hk_ι hk_ι ℝ) + (a • 1 + (-b) • hk_J) = (1 + a) • 1 + (-b) • hk_J by
      module]
    exact hk_J_det_ne h1a
  have hdet2 : (1 + (a • 1 + b • hk_J) * g).det ≠ 0 := by
    have hkey : ((1 : ℝ) • 1 + (-t) • hk_J) * (a • 1 + b • hk_J) = (1 : ℝ) • 1 + t • hk_J := by
      rw [hk_J_mul]
      congr 2
      · simp only [a, b]; field_simp; ring
      · simp only [a, b]; field_simp; ring
    have key : ((1 : ℝ) • 1 + (-t) • hk_J) * (1 + (a • 1 + b • hk_J) * g) =
        1 + g + t • (hk_J * (g - 1)) := by
      rw [Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc, hkey]
      simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, one_smul, Matrix.mul_sub,
        Matrix.mul_one, smul_sub]
      module
    intro h0
    apply ht
    rw [← key, Matrix.det_mul, h0, mul_zero]
  rw [← hprod]
  refine map_mem_closure₂ continuous_mul (hk_chart_dense_aux hL1 hdet1)
    (hk_chart_dense_aux hL2 hdet2) ?_
  rintro _ ⟨q₁, hq₁, rfl⟩ _ ⟨q₂, hq₂, rfl⟩
  exact ⟨q₁ * q₂, hk_group_mul hq₁ hq₂, by simp only [hk_ratCast_eq, map_mul]⟩

lemma hk_toC_mul (g h : Matrix hk_ι hk_ι ℝ) : hk_toC (g * h) = hk_toC g ∘ₗ hk_toC h := by
  simp only [hk_toC]
  rw [show (g * h).map (Complex.ofReal : ℝ → ℂ) =
      g.map (Complex.ofReal : ℝ → ℂ) * h.map (Complex.ofReal : ℝ → ℂ) from
    Matrix.map_mul (f := Complex.ofRealHom), Matrix.toLin_mul b60_basis b60_basis b60_basis]

lemma hk_toC_one' : hk_toC 1 = LinearMap.id := by
  simp [hk_toC, Matrix.toLin_one]

lemma hk_toC_basis (g : Matrix hk_ι hk_ι ℝ) (q : hk_ι) :
    hk_toC g (b60_basis q) = ∑ p, ((g p q : ℝ) : ℂ) • b60_basis p := by
  simp [hk_toC, Matrix.toLin_self]

lemma hk_toC_Omega : hk_toC (hk_Omega.map (Int.cast : ℤ → ℝ)) = b60_omegaC := by
  apply (LinearMap.toMatrix b60_basis b60_basis).injective
  rw [hk_toC, LinearMap.toMatrix_toLin]
  ext p q
  rw [LinearMap.toMatrix_apply, b60_basis, Module.Basis.baseChange_apply, b60_omegaC,
    LinearMap.baseChange_tmul, Module.Basis.baseChange_repr_tmul]
  simp [hk_Omega, LinearMap.toMatrix'_apply]

lemma hk_group_isUnit_det {g : Matrix hk_ι hk_ι ℝ} (hg : g ∈ hk_group ℝ) : IsUnit g.det := by
  have h1 : gᴴ * _ * g = _ := hg.1
  rw [Matrix.conjTranspose_eq_transpose_of_trivial] at h1
  have := congrArg Matrix.det h1
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at this
  refine isUnit_iff_ne_zero.mpr fun h0 => hk_E_det_ne_zero ?_
  rw [← this, h0, zero_mul, zero_mul]

/-- `hk_toC g` as a linear equivalence for `g` in the real group, with inverse `hk_toC g⁻¹`.
Source: Mathlib `Matrix.toLin_mul`, `Matrix.mul_nonsing_inv`; `hk_group` (`gᵀ E g = E` and
`det E ≠ 0` make `g` invertible). -/
def hk_toCEquiv {g : Matrix hk_ι hk_ι ℝ} (hg : g ∈ hk_group ℝ) :
    (ℂ ⊗[ℤ] b60_Lattice) ≃ₗ[ℂ] (ℂ ⊗[ℤ] b60_Lattice) :=
  LinearEquiv.ofLinearMap (hk_toC g) (hk_toC g⁻¹)
    (by rw [← hk_toC_mul, Matrix.mul_nonsing_inv _ (hk_group_isUnit_det hg), hk_toC_one'])
    (by rw [← hk_toC_mul, Matrix.nonsing_inv_mul _ (hk_group_isUnit_det hg), hk_toC_one'])

example : hk_toCEquiv (g := 1) (by simp [hk_group, hk_unitary]) (b60_basis (0, 0)) =
    b60_basis (0, 0) := by
  simp [hk_toCEquiv, hk_toC_one']

lemma hk_toCEquiv_apply {g : Matrix hk_ι hk_ι ℝ} (hg : g ∈ hk_group ℝ) (x) :
    hk_toCEquiv hg x = hk_toC g x := rfl

lemma hk_toC_omega {g : Matrix hk_ι hk_ι ℝ} (hg : g ∈ hk_group ℝ) (x) :
    hk_toC g (b60_omegaC x) = b60_omegaC (hk_toC g x) := by
  rw [← hk_toC_Omega, ← LinearMap.comp_apply, ← LinearMap.comp_apply, ← hk_toC_mul,
    ← hk_toC_mul, hg.2]

lemma hk_E_basis (p q : hk_ι) :
    b60_E.baseChange ℂ (b60_basis p) (b60_basis q) = ((hk_E p q : ℤ) : ℂ) := by
  rw [b60_basis, Module.Basis.baseChange_apply, Module.Basis.baseChange_apply,
    LinearMap.BilinForm.baseChange_tmul]
  simp [hk_E, LinearMap.toMatrix₂'_apply]

lemma hk_toC_E {g : Matrix hk_ι hk_ι ℝ} (hg : g ∈ hk_group ℝ) (x y) :
    b60_E.baseChange ℂ (hk_toC g x) (hk_toC g y) = b60_E.baseChange ℂ x y := by
  have h1 : gᴴ * _ * g = _ := hg.1
  rw [Matrix.conjTranspose_eq_transpose_of_trivial] at h1
  have key : (b60_E.baseChange ℂ).compl₁₂ (hk_toC g) (hk_toC g) = b60_E.baseChange ℂ := by
    refine LinearMap.ext_basis b60_basis b60_basis fun p q => ?_
    rw [LinearMap.compl₁₂_apply, hk_toC_basis, hk_toC_basis, hk_E_basis]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, hk_E_basis,
      smul_eq_mul]
    have := congrArg (fun M : Matrix hk_ι hk_ι ℝ => ((M p q : ℝ) : ℂ)) h1
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply,
      Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul] at this
    simp only [Complex.ofReal_intCast] at this
    rw [← this]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  exact LinearMap.congr_fun₂ key x y

end HodgeLean.Foundations.Program
