module
-- shake: keep-all

public import HodgeLean.Ported.NYLL.SchemeTheory.ProjectiveSpace.TwistingSheafPolynomialSections
public import Mathlib.Algebra.MvPolynomial.Division
public import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-! # Statement: global sections of the twisting sheaves on projective space

Four one-step statements; the public wrappers are in
`ProjectiveTwistSections.lean`.
-/

@[expose] public section

noncomputable section

universe u

open AlgebraicGeometry MvPolynomial

namespace HodgeLean.Foundations.Library.Hilbert

/-- Forms `fᵢ` of degree `d + kᵢ` with `x_j^{k_j} fᵢ = xᵢ^{kᵢ} f_j` for all `i, j` are
`xᵢ^{kᵢ} p` for one form `p` of degree `d`: the algebraic step of
`projectiveTwistSection_surjective_aux` (proof). -/
theorem homogeneous_eq_X_pow_mul_of_cross_aux (R : Type u) [CommRing R] (n d : ℕ)
    (k : Fin (n + 1) → ℕ) (f : ∀ i, homogeneousSubmodule (Fin (n + 1)) R (d + k i))
    (h : ∀ i j, X j ^ k j * (f i : MvPolynomial (Fin (n + 1)) R) =
      X i ^ k i * (f j : MvPolynomial (Fin (n + 1)) R)) :
    ∃ p : homogeneousSubmodule (Fin (n + 1)) R d,
      ∀ i, (f i : MvPolynomial (Fin (n + 1)) R) =
        X i ^ k i * (p : MvPolynomial (Fin (n + 1)) R) := by
  classical
  -- a monomial in the support of a form of degree `N` has degree `N`
  have hdeg : ∀ (N : ℕ) (φ : MvPolynomial (Fin (n + 1)) R), φ.IsHomogeneous N →
      ∀ m, φ.coeff m ≠ 0 → m.degree = N := fun N φ hφ m hm =>
    (Finsupp.degree_apply m).trans (hφ.degree_eq_sum_deg_support (mem_support_iff.mpr hm)).symm
  -- every monomial of `fᵢ` has `xᵢ`-exponent at least `kᵢ`
  have hA : ∀ i m, (f i : MvPolynomial (Fin (n + 1)) R).coeff m ≠ 0 → k i ≤ m i := by
    intro i m hm
    by_cases hex : ∃ j, j ≠ i
    · obtain ⟨j, hji⟩ := hex
      have hc := MvPolynomial.ext_iff.mp (h i j) (Finsupp.single j (k j) + m)
      rw [X_pow_eq_monomial, X_pow_eq_monomial, coeff_monomial_mul, one_mul,
        coeff_monomial_mul'] at hc
      by_contra hlt
      have hnle : ¬ Finsupp.single i (k i) ≤ Finsupp.single j (k j) + m := by
        rw [Finsupp.single_le_iff, Finsupp.add_apply, Finsupp.single_apply, if_neg hji, zero_add]
        exact hlt
      rw [if_neg hnle] at hc
      exact hm hc
    · push_neg at hex
      have hd := hdeg _ _ ((mem_homogeneousSubmodule _ _).mp (f i).2) m hm
      rw [Finsupp.degree_eq_sum, Finset.sum_eq_single i (fun b _ hb => absurd (hex b) hb)
        (fun hi => absurd (Finset.mem_univ i) hi)] at hd
      omega
  -- hence `fᵢ = xᵢ^{kᵢ} · (fᵢ /ᵐ xᵢ^{kᵢ})`
  have hB : ∀ i, (f i : MvPolynomial (Fin (n + 1)) R) =
      monomial (Finsupp.single i (k i)) 1 *
        divMonomial (f i : MvPolynomial (Fin (n + 1)) R) (Finsupp.single i (k i)) := by
    intro i
    have hmod : modMonomial (f i : MvPolynomial (Fin (n + 1)) R) (Finsupp.single i (k i)) = 0 := by
      ext m
      show _ = (0 : R)
      by_cases hle : Finsupp.single i (k i) ≤ m
      · exact coeff_modMonomial_of_le _ hle
      · rw [coeff_modMonomial_of_not_le _ hle]
        by_contra hm
        exact hle (Finsupp.single_le_iff.mpr (hA i m hm))
    have hsum := divMonomial_add_modMonomial (f i : MvPolynomial (Fin (n + 1)) R)
      (Finsupp.single i (k i))
    rw [hmod, add_zero] at hsum
    exact hsum.symm
  -- the quotients agree: cancel the monomial `xᵢ^{kᵢ} x_j^{k_j}` coefficientwise
  have hC : ∀ i j, divMonomial (f i : MvPolynomial (Fin (n + 1)) R) (Finsupp.single i (k i)) =
      divMonomial (f j : MvPolynomial (Fin (n + 1)) R) (Finsupp.single j (k j)) := by
    intro i j
    have H := h i j
    rw [hB i, hB j, X_pow_eq_monomial, X_pow_eq_monomial] at H
    ext m
    have hc := MvPolynomial.ext_iff.mp H
      (Finsupp.single j (k j) + (Finsupp.single i (k i) + m))
    rw [coeff_monomial_mul, coeff_monomial_mul, add_left_comm, coeff_monomial_mul,
      coeff_monomial_mul] at hc
    simpa only [one_mul] using hc
  refine ⟨⟨divMonomial (f 0 : MvPolynomial (Fin (n + 1)) R) (Finsupp.single 0 (k 0)), ?_⟩,
    fun i => ?_⟩
  · rw [mem_homogeneousSubmodule]
    intro m hm
    have h1 : (f 0 : MvPolynomial (Fin (n + 1)) R).coeff (Finsupp.single 0 (k 0) + m) ≠ 0 := by
      rw [hB 0, coeff_monomial_mul, one_mul]
      exact hm
    have h2 := hdeg _ _ ((mem_homogeneousSubmodule _ _).mp (f 0).2) _ h1
    rw [map_add, Finsupp.degree_single] at h2
    have h3 : m.degree = d := by omega
    rwa [Finsupp.degree_eq_weight_one, ← Pi.one_def] at h3
  · show _ = _ * divMonomial (f 0 : MvPolynomial (Fin (n + 1)) R) (Finsupp.single 0 (k 0))
    rw [hB i, hC i 0, X_pow_eq_monomial]

open CategoryTheory Scheme.Modules Scheme.Modules.GlueOfCocycle in
attribute [local instance] MvPolynomial.gradedAlgebra in
/-- Every global section of `𝒪(d)` on `ℙⁿ_R` is the section of a homogeneous
polynomial of degree `d` (proof). -/
theorem projectiveTwistSection_surjective_aux (R : Type u) [CommRing R] (n d : ℕ) :
    Function.Surjective (ProjSpace.polynomialTwistingSection R n d) := by
  classical
  intro s
  -- restriction of sections of `𝒪(d)` is transitive
  have resres : ∀ {U V W : (Proj (homogeneousSubmodule (Fin (n + 1)) R)).Opens}
      (hVU : V ≤ U) (hWV : W ≤ V) (x : Γ((ProjSpace.twistingSheaf R n).tensorPow d, U)),
      ((ProjSpace.twistingSheaf R n).tensorPow d).presheaf.map (homOfLE hWV).op
          (((ProjSpace.twistingSheaf R n).tensorPow d).presheaf.map (homOfLE hVU).op x) =
        ((ProjSpace.twistingSheaf R n).tensorPow d).presheaf.map
          (homOfLE (hWV.trans hVU)).op x := by
    intro U V W hVU hWV x
    change (((ProjSpace.twistingSheaf R n).tensorPow d).presheaf.map (homOfLE hVU).op ≫
      ((ProjSpace.twistingSheaf R n).tensorPow d).presheaf.map (homOfLE hWV).op).hom x = _
    rw [← CategoryTheory.Functor.map_comp]
    rfl
  -- the `d`-th power of the coordinate section is a frame on its chart
  have hF : ∀ i : Fin (n + 1), IsFrameOn
      (tensorPowSection (ProjSpace.twistingCoordinateSection R n i) d)
      (ProjSpace.standardOpen R n i) := fun i =>
    (ProjSpace.isFrameOn_twistingCoordinateSection R n i).tensorPowSection_monoidalV2 d
  -- step (i): the chart coefficient `gᵢ` of `s`
  have hg : ∀ i : Fin (n + 1), ∃ g : Γ(Proj (homogeneousSubmodule (Fin (n + 1)) R),
      ProjSpace.standardOpen R n i),
      g • ((ProjSpace.twistingSheaf R n).tensorPow d).presheaf.map
          (homOfLE (le_top : ProjSpace.standardOpen R n i ≤ ⊤)).op
          (tensorPowSection (ProjSpace.twistingCoordinateSection R n i) d) =
        ((ProjSpace.twistingSheaf R n).tensorPow d).presheaf.map
          (homOfLE (le_top : ProjSpace.standardOpen R n i ≤ ⊤)).op s :=
    fun i => (hF i le_top le_rfl).2 _
  choose g hgs using hg
  -- `gᵢ = aᵢ / xᵢ^{mᵢ}` with `aᵢ` a form of degree `mᵢ`
  have hz : ∀ i : Fin (n + 1), ∃ (m : ℕ) (a : MvPolynomial (Fin (n + 1)) R)
      (ha : a ∈ homogeneousSubmodule (Fin (n + 1)) R (m • 1)),
      Proj.awayToSection (homogeneousSubmodule (Fin (n + 1)) R)
          (X i : MvPolynomial (Fin (n + 1)) R)
        (HomogeneousLocalization.Away.mk (homogeneousSubmodule (Fin (n + 1)) R)
          (ProjSpace.X_mem_one R n i) m a ha) = g i := by
    intro i
    obtain ⟨z, hz⟩ := (ConcreteCategory.bijective_of_isIso
      (Proj.basicOpenIsoAway (homogeneousSubmodule (Fin (n + 1)) R)
        (X i : MvPolynomial (Fin (n + 1)) R) (ProjSpace.X_mem_one R n i) one_pos).hom).2 (g i)
    obtain ⟨m, a, ha, rfl⟩ := HomogeneousLocalization.Away.mk_surjective
      (homogeneousSubmodule (Fin (n + 1)) R) (ProjSpace.X_mem_one R n i) z
    exact ⟨m, a, ha, hz⟩
  choose m a ha hga using hz
  have hfmem : ∀ i : Fin (n + 1), (X i ^ d * a i : MvPolynomial (Fin (n + 1)) R) ∈
      homogeneousSubmodule (Fin (n + 1)) R (d + m i) := by
    intro i
    have h1 := SetLike.mul_mem_graded
      (SetLike.pow_mem_graded d (ProjSpace.X_mem_one R n i)) (ha i)
    simpa only [smul_eq_mul, mul_one] using h1
  -- the overlap condition on `D₊(xᵢxⱼ)` gives the cross relation
  have hcross : ∀ i j : Fin (n + 1), X j ^ m j * (X i ^ d * a i) =
      (X i ^ m i * (X j ^ d * a j) : MvPolynomial (Fin (n + 1)) R) := by
    intro i j
    have hx2 : (X i * X j : MvPolynomial (Fin (n + 1)) R) ∈
        homogeneousSubmodule (Fin (n + 1)) R 2 :=
      SetLike.mul_mem_graded (ProjSpace.X_mem_one R n i) (ProjSpace.X_mem_one R n j)
    have hWi : Proj.basicOpen (homogeneousSubmodule (Fin (n + 1)) R)
        (X i * X j : MvPolynomial (Fin (n + 1)) R) ≤ ProjSpace.standardOpen R n i :=
      Proj.basicOpen_mono _ _ _ ⟨X j, rfl⟩
    have hWj : Proj.basicOpen (homogeneousSubmodule (Fin (n + 1)) R)
        (X i * X j : MvPolynomial (Fin (n + 1)) R) ≤ ProjSpace.standardOpen R n j :=
      Proj.basicOpen_mono _ _ _ ⟨X i, mul_comm _ _⟩
    -- `s` on `W = D₊(xᵢxⱼ)` through either chart
    have hsW : ∀ (k : Fin (n + 1)) (hW : Proj.basicOpen (homogeneousSubmodule (Fin (n + 1)) R)
        (X i * X j : MvPolynomial (Fin (n + 1)) R) ≤ ProjSpace.standardOpen R n k),
        rO hW (g k) • ((ProjSpace.twistingSheaf R n).tensorPow d).presheaf.map
            (homOfLE (hW.trans le_top)).op
            (tensorPowSection (ProjSpace.twistingCoordinateSection R n k) d) =
          ((ProjSpace.twistingSheaf R n).tensorPow d).presheaf.map
            (homOfLE (hW.trans le_top)).op s := by
      intro k hW
      have h1 : ((ProjSpace.twistingSheaf R n).tensorPow d).presheaf.map (homOfLE hW).op
          (g k • ((ProjSpace.twistingSheaf R n).tensorPow d).presheaf.map
            (homOfLE (le_top : ProjSpace.standardOpen R n k ≤ ⊤)).op
            (tensorPowSection (ProjSpace.twistingCoordinateSection R n k) d)) =
          ((ProjSpace.twistingSheaf R n).tensorPow d).presheaf.map (homOfLE hW).op
            (((ProjSpace.twistingSheaf R n).tensorPow d).presheaf.map
              (homOfLE (le_top : ProjSpace.standardOpen R n k ≤ ⊤)).op s) := by
        rw [hgs k]
      rw [Scheme.Modules.map_smul, resres, resres] at h1
      exact h1
    -- the frame of chart `j` on `W` in terms of the frame of chart `i`
    have hframeW : rO hWi (ProjSpace.coordinateRatioSection R n i j) ^ d •
        ((ProjSpace.twistingSheaf R n).tensorPow d).presheaf.map
          (homOfLE (hWi.trans le_top)).op
          (tensorPowSection (ProjSpace.twistingCoordinateSection R n i) d) =
        ((ProjSpace.twistingSheaf R n).tensorPow d).presheaf.map
          (homOfLE (hWj.trans le_top)).op
          (tensorPowSection (ProjSpace.twistingCoordinateSection R n j) d) := by
      have h1 : ((ProjSpace.twistingSheaf R n).tensorPow d).presheaf.map (homOfLE hWi).op
          (ProjSpace.coordinateRatioSection R n i j ^ d •
            ((ProjSpace.twistingSheaf R n).tensorPow d).presheaf.map
              (homOfLE (le_top : ProjSpace.standardOpen R n i ≤ ⊤)).op
              (tensorPowSection (ProjSpace.twistingCoordinateSection R n i) d)) =
          ((ProjSpace.twistingSheaf R n).tensorPow d).presheaf.map (homOfLE hWi).op
            (((ProjSpace.twistingSheaf R n).tensorPow d).presheaf.map
              (homOfLE (le_top : ProjSpace.standardOpen R n i ≤ ⊤)).op
              (tensorPowSection (ProjSpace.twistingCoordinateSection R n j) d)) := by
        rw [ProjSpace.coordinateRatioSection_pow_smul_twistingCoordinateSection]
      rw [Scheme.Modules.map_smul, map_pow, resres, resres] at h1
      exact h1
    -- the chart coefficients on `W`: `gᵢ = gⱼ · (xⱼ/xᵢ)^d`
    have heq : rO hWi (g i) =
        rO hWj (g j) * rO hWi (ProjSpace.coordinateRatioSection R n i j) ^ d := by
      apply (hF i (hWi.trans le_top) hWi).1
      show rO hWi (g i) • ((ProjSpace.twistingSheaf R n).tensorPow d).presheaf.map
          (homOfLE (hWi.trans le_top)).op
          (tensorPowSection (ProjSpace.twistingCoordinateSection R n i) d) =
        (rO hWj (g j) * rO hWi (ProjSpace.coordinateRatioSection R n i j) ^ d) •
          ((ProjSpace.twistingSheaf R n).tensorPow d).presheaf.map
          (homOfLE (hWi.trans le_top)).op
          (tensorPowSection (ProjSpace.twistingCoordinateSection R n i) d)
      rw [mul_smul, hframeW, hsW i hWi, hsW j hWj]
    -- restriction from `D₊(x_k)` to `D₊(xᵢxⱼ)` is `awayMap`
    have hres : ∀ (k l : Fin (n + 1))
        (hx : (X i * X j : MvPolynomial (Fin (n + 1)) R) = X k * X l)
        (hW : Proj.basicOpen (homogeneousSubmodule (Fin (n + 1)) R)
          (X i * X j : MvPolynomial (Fin (n + 1)) R) ≤ ProjSpace.standardOpen R n k)
        (z : HomogeneousLocalization.Away (homogeneousSubmodule (Fin (n + 1)) R)
          (X k : MvPolynomial (Fin (n + 1)) R)),
        rO hW (Proj.awayToSection (homogeneousSubmodule (Fin (n + 1)) R)
            (X k : MvPolynomial (Fin (n + 1)) R) z) =
          Proj.awayToSection (homogeneousSubmodule (Fin (n + 1)) R)
            (X i * X j : MvPolynomial (Fin (n + 1)) R)
            (HomogeneousLocalization.awayMap (homogeneousSubmodule (Fin (n + 1)) R)
              (ProjSpace.X_mem_one R n l) hx z) := by
      intro k l hx hW z
      exact (ConcreteCategory.congr_hom (Proj.awayMap_awayToSection
        (homogeneousSubmodule (Fin (n + 1)) R) (ProjSpace.X_mem_one R n l) hx) z).symm
    have hA : Proj.awayToSection (homogeneousSubmodule (Fin (n + 1)) R)
          (X i * X j : MvPolynomial (Fin (n + 1)) R)
          (HomogeneousLocalization.awayMap (homogeneousSubmodule (Fin (n + 1)) R)
            (ProjSpace.X_mem_one R n j) rfl
            (HomogeneousLocalization.Away.mk (homogeneousSubmodule (Fin (n + 1)) R)
              (ProjSpace.X_mem_one R n i) (m i) (a i) (ha i))) =
        Proj.awayToSection (homogeneousSubmodule (Fin (n + 1)) R)
          (X i * X j : MvPolynomial (Fin (n + 1)) R)
          (HomogeneousLocalization.awayMap (homogeneousSubmodule (Fin (n + 1)) R)
              (ProjSpace.X_mem_one R n i) (mul_comm _ _)
              (HomogeneousLocalization.Away.mk (homogeneousSubmodule (Fin (n + 1)) R)
                (ProjSpace.X_mem_one R n j) (m j) (a j) (ha j)) *
            HomogeneousLocalization.awayMap (homogeneousSubmodule (Fin (n + 1)) R)
              (ProjSpace.X_mem_one R n j) rfl (ProjSpace.ratio R n i j) ^ d) := by
      rw [map_mul, map_pow, ← hres i j rfl hWi, ← hres j i (mul_comm _ _) hWj,
        ← hres i j rfl hWi, hga, hga]
      exact heq
    have hB := (ConcreteCategory.bijective_of_isIso
      (Proj.basicOpenIsoAway (homogeneousSubmodule (Fin (n + 1)) R)
        (X i * X j : MvPolynomial (Fin (n + 1)) R) hx2 two_pos).hom).1 hA
    have v1 : (HomogeneousLocalization.awayMap (homogeneousSubmodule (Fin (n + 1)) R)
        (ProjSpace.X_mem_one R n j) rfl
        (HomogeneousLocalization.Away.mk (homogeneousSubmodule (Fin (n + 1)) R)
          (ProjSpace.X_mem_one R n i) (m i) (a i) (ha i))).val =
        Localization.mk (a i * X j ^ m i)
          (⟨(X i * X j : MvPolynomial (Fin (n + 1)) R) ^ m i, ⟨m i, rfl⟩⟩ :
            Submonoid.powers (X i * X j : MvPolynomial (Fin (n + 1)) R)) :=
      HomogeneousLocalization.val_awayMap_mk (homogeneousSubmodule (Fin (n + 1)) R)
        (ProjSpace.X_mem_one R n j) rfl (m i • 1) ⟨a i, ha i⟩ (m i)
        (SetLike.pow_mem_graded (m i) (ProjSpace.X_mem_one R n i))
    have v2 : (HomogeneousLocalization.awayMap (homogeneousSubmodule (Fin (n + 1)) R)
        (ProjSpace.X_mem_one R n i) (mul_comm _ _)
        (HomogeneousLocalization.Away.mk (homogeneousSubmodule (Fin (n + 1)) R)
          (ProjSpace.X_mem_one R n j) (m j) (a j) (ha j))).val =
        Localization.mk (a j * X i ^ m j)
          (⟨(X i * X j : MvPolynomial (Fin (n + 1)) R) ^ m j, ⟨m j, rfl⟩⟩ :
            Submonoid.powers (X i * X j : MvPolynomial (Fin (n + 1)) R)) :=
      HomogeneousLocalization.val_awayMap_mk (homogeneousSubmodule (Fin (n + 1)) R)
        (ProjSpace.X_mem_one R n i) (mul_comm _ _) (m j • 1) ⟨a j, ha j⟩ (m j)
        (SetLike.pow_mem_graded (m j) (ProjSpace.X_mem_one R n j))
    have v3 : (HomogeneousLocalization.awayMap (homogeneousSubmodule (Fin (n + 1)) R)
        (ProjSpace.X_mem_one R n j) rfl (ProjSpace.ratio R n i j)).val =
        Localization.mk (X j * X j ^ 1)
          (⟨(X i * X j : MvPolynomial (Fin (n + 1)) R) ^ 1, ⟨1, rfl⟩⟩ :
            Submonoid.powers (X i * X j : MvPolynomial (Fin (n + 1)) R)) :=
      HomogeneousLocalization.val_awayMap_mk (homogeneousSubmodule (Fin (n + 1)) R)
        (ProjSpace.X_mem_one R n j) rfl _ _ _ _
    have hv := congrArg HomogeneousLocalization.val hB
    rw [HomogeneousLocalization.val_mul, HomogeneousLocalization.val_pow, v1, v2, v3,
      Localization.mk_pow, Localization.mk_mul, Localization.mk_eq_mk_iff,
      Localization.r_iff_exists] at hv
    obtain ⟨⟨_, N, rfl⟩, hc⟩ := hv
    simp only [Submonoid.coe_mul, SubmonoidClass.coe_pow] at hc
    have hK : (X i ^ (N + m j) * X j ^ (N + d + m i) : MvPolynomial (Fin (n + 1)) R) *
        (X j ^ m j * (X i ^ d * a i)) =
        X i ^ (N + m j) * X j ^ (N + d + m i) * (X i ^ m i * (X j ^ d * a j)) := by
      first
        | linear_combination hc
        | linear_combination (-1 : MvPolynomial (Fin (n + 1)) R) * hc
    exact ((isRegular_X_pow (R := R) (n := i) (N + m j)).mul
      (isRegular_X_pow (R := R) (n := j) (N + d + m i))).left hK
  -- step (ii): one form `p` of degree `d`
  obtain ⟨p, hp⟩ := homogeneous_eq_X_pow_mul_of_cross_aux R n d m
    (fun i => ⟨X i ^ d * a i, hfmem i⟩) hcross
  refine ⟨p, ?_⟩
  apply (eq_of_forall_map_homOfLE_eq_and_exists_of_compatible
    ((ProjSpace.twistingSheaf R n).tensorPow d) (ProjSpace.twistingCover R n) ⊤
    (fun _ => le_top) (ProjSpace.iSup_twistingCover R n).ge).1
  intro i
  rw [ProjSpace.polynomialTwistingSection_restrict, ProjSpace.homogeneousTwistingLocalSection,
    ← hgs i.down, ← hga i.down]
  congr 1
  unfold ProjSpace.homogeneousRatioSection
  congr 1
  apply HomogeneousLocalization.val_injective
  rw [HomogeneousLocalization.Away.val_mk, HomogeneousLocalization.Away.val_mk,
    Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  refine ⟨1, ?_⟩
  have hp' : (X i.down ^ d * a i.down : MvPolynomial (Fin (n + 1)) R) =
      X i.down ^ m i.down * (p : MvPolynomial (Fin (n + 1)) R) := hp i.down
  simp only [Submonoid.coe_one, one_mul]
  first
    | linear_combination (-1 : MvPolynomial (Fin (n + 1)) R) * hp'
    | linear_combination hp'

/-- The homogeneous polynomials of degree `d` in `n + 1` variables over a field
have dimension `(n + d).choose d` (proof). -/
theorem finrank_homogeneousSubmodule_aux (K : Type u) [Field K] (n d : ℕ) :
    Module.finrank K (homogeneousSubmodule (Fin (n + 1)) K d) = (n + d).choose d := by
  have hs : {s : Fin (n + 1) →₀ ℕ | s.degree = d} =
      ((Finset.univ : Finset (Fin (n + 1))).finsuppAntidiag d : Set (Fin (n + 1) →₀ ℕ)) := by
    ext s
    simp only [Set.mem_setOf_eq, Finset.mem_coe, Finset.mem_finsuppAntidiag,
      Finset.subset_univ, and_true, Finsupp.degree_eq_sum]
  rw [homogeneousSubmodule_eq_finsupp_supported, hs]
  refine (Module.finrank_eq_nat_card_basis (basisRestrictSupport K
    ((Finset.univ : Finset (Fin (n + 1))).finsuppAntidiag d : Set (Fin (n + 1) →₀ ℕ)))).trans ?_
  rw [Nat.card_coe_set_eq, Set.ncard_coe_finset, Finset.card_finsuppAntidiag_nat_eq_choose,
    Finset.card_univ, Fintype.card_fin]
  congr 1
  omega

open CategoryTheory in
attribute [local instance] MvPolynomial.gradedAlgebra in
/-- The structure morphism of projective zero-space is an isomorphism
(proof). -/
theorem projectiveSpaceZero_isIso_aux (R : Type u) [CommRing R] :
    CategoryTheory.IsIso (ProjSpace.π R 0) := by
  classical
  have hf : (X 0 : MvPolynomial (Fin (0 + 1)) R) ∈ homogeneousSubmodule (Fin (0 + 1)) R 1 :=
    ProjSpace.X_mem_one R 0 0
  -- `D₊(x₀)` is all of `ℙ⁰`, since `x₀` spans the irrelevant ideal
  have htop : Proj.basicOpen (homogeneousSubmodule (Fin (0 + 1)) R)
      (X 0 : MvPolynomial (Fin (0 + 1)) R) = ⊤ := by
    have hsup := Proj.iSup_basicOpen_eq_top (homogeneousSubmodule (Fin (0 + 1)) R)
      (MvPolynomial.X : Fin (0 + 1) → MvPolynomial (Fin (0 + 1)) R)
      (ProjSpace.irrelevant_le_span_X R 0)
    have hone : (⨆ i : Fin (0 + 1), Proj.basicOpen (homogeneousSubmodule (Fin (0 + 1)) R)
        (X i : MvPolynomial (Fin (0 + 1)) R)) =
        Proj.basicOpen (homogeneousSubmodule (Fin (0 + 1)) R)
          (X 0 : MvPolynomial (Fin (0 + 1)) R) := by
      refine le_antisymm (iSup_le fun i => ?_) (le_iSup (fun i : Fin (0 + 1) =>
        Proj.basicOpen (homogeneousSubmodule (Fin (0 + 1)) R)
          (X i : MvPolynomial (Fin (0 + 1)) R)) 0)
      have hi : i = 0 := Fin.eq_zero i
      subst hi
      exact le_rfl
    rw [← hone]
    exact hsup
  have hι : CategoryTheory.IsIso
      (Proj.awayι (homogeneousSubmodule (Fin (0 + 1)) R) (X 0) hf zero_lt_one) :=
    isIso_of_isOpenImmersion_of_opensRange_eq_top _
      ((Proj.opensRange_awayι _ _ hf zero_lt_one).trans htop)
  -- `(R[x₀]_{x₀})₀ = R`: the degree-zero fractions are the constants
  have hbij : Function.Bijective (HomogeneousLocalization.fromZeroRingHom
      (homogeneousSubmodule (Fin (0 + 1)) R)
      (Submonoid.powers (X 0 : MvPolynomial (Fin (0 + 1)) R))) := by
    constructor
    · rw [injective_iff_map_eq_zero]
      intro a ha
      have hv : (Localization.mk (a : MvPolynomial (Fin (0 + 1)) R)
          (1 : Submonoid.powers (X 0 : MvPolynomial (Fin (0 + 1)) R)) :
            Localization (Submonoid.powers (X 0 : MvPolynomial (Fin (0 + 1)) R))) =
          Localization.mk 0 1 := by
        have h0 := congrArg HomogeneousLocalization.val ha
        rw [HomogeneousLocalization.val_zero, ← Localization.mk_zero 1] at h0
        exact h0
      rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists] at hv
      obtain ⟨⟨c, hcmem⟩, hc⟩ := hv
      obtain ⟨j, rfl⟩ := (Submonoid.mem_powers_iff _ _).mp hcmem
      have hc' : (X 0 : MvPolynomial (Fin (0 + 1)) R) ^ j * (a : MvPolynomial (Fin (0 + 1)) R) =
          X 0 ^ j * 0 := by
        simpa using hc
      exact Subtype.ext ((isRegular_X_pow j).left hc')
    · intro z
      obtain ⟨m, a, ha, rfl⟩ :=
        HomogeneousLocalization.Away.mk_surjective (homogeneousSubmodule (Fin (0 + 1)) R) hf z
      have hm1 : a.IsHomogeneous m := by
        have hm := (mem_homogeneousSubmodule _ _).mp ha
        rwa [smul_eq_mul, mul_one] at hm
      have key : (X 0 : MvPolynomial (Fin (0 + 1)) R) ^ m *
          C (a.coeff (Finsupp.single 0 m)) = a := by
        rw [mul_comm, C_mul_X_pow_eq_monomial]
        ext s
        rw [coeff_monomial]
        by_cases hs : Finsupp.single 0 m = s
        · rw [if_pos hs, hs]
        · rw [if_neg hs]
          by_contra hne
          apply hs
          have hd : s.degree = m := (Finsupp.degree_apply s).trans
            (hm1.degree_eq_sum_deg_support (mem_support_iff.mpr (Ne.symm hne))).symm
          rw [Finsupp.degree_eq_sum, Finset.sum_eq_single 0
            (fun b _ hb => absurd (Fin.eq_zero b) hb)
            (fun h0 => absurd (Finset.mem_univ 0) h0)] at hd
          ext i
          have hi : i = 0 := Fin.eq_zero i
          subst hi
          rw [Finsupp.single_eq_same, hd]
      refine ⟨⟨C (a.coeff (Finsupp.single 0 m)),
        (mem_homogeneousSubmodule 0 _).mpr (isHomogeneous_C _ _)⟩, ?_⟩
      apply HomogeneousLocalization.val_injective
      rw [HomogeneousLocalization.Away.val_mk]
      show Localization.mk (C (a.coeff (Finsupp.single 0 m))) 1 = _
      rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
      refine ⟨1, ?_⟩
      simpa using key
  have h1 : CategoryTheory.IsIso (CommRingCat.ofHom (HomogeneousLocalization.fromZeroRingHom
      (homogeneousSubmodule (Fin (0 + 1)) R)
      (Submonoid.powers (X 0 : MvPolynomial (Fin (0 + 1)) R)))) :=
    (CategoryTheory.ConcreteCategory.isIso_iff_bijective _).mpr hbij
  have h2 : CategoryTheory.IsIso
      (Proj.awayι (homogeneousSubmodule (Fin (0 + 1)) R) (X 0) hf zero_lt_one ≫
        Proj.toSpecZero (homogeneousSubmodule (Fin (0 + 1)) R)) := by
    rw [Proj.awayι_toSpecZero]
    infer_instance
  have h3 : CategoryTheory.IsIso (Proj.toSpecZero (homogeneousSubmodule (Fin (0 + 1)) R)) :=
    CategoryTheory.IsIso.of_isIso_comp_left
      (Proj.awayι (homogeneousSubmodule (Fin (0 + 1)) R) (X 0) hf zero_lt_one) _
  have h4 : CategoryTheory.IsIso (CommRingCat.ofHom (ProjSpace.grad0Equiv R 0).toRingHom) :=
    (CategoryTheory.ConcreteCategory.isIso_iff_bijective _).mpr (ProjSpace.grad0Equiv R 0).bijective
  unfold ProjSpace.π
  infer_instance

end HodgeLean.Foundations.Library.Hilbert
