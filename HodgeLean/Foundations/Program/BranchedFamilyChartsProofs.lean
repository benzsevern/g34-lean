module
-- shake: keep-all

public import HodgeLean.Foundations.Program.BranchedFamilyChartsDefs
public import Mathlib.Topology.IsLocalHomeomorph
import HodgeLean.Foundations.Library.Families.HolomorphicCurveFamily
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

public section

noncomputable section

open scoped Manifold ContDiff OnePoint

namespace HodgeLean.Foundations.Program.BranchedFamilyCharts

attribute [local instance] b4cov_sphChartedSpace b4cov_sph_isManifold

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {B X : Type} [TopologicalSpace X]

theorem sheetChart_exists_aux [TopologicalSpace B] {β : B → E} {π : X → B}
    {σ : X → OnePoint ℂ} (hβ : Topology.IsOpenEmbedding β) {S : Set X}
    (hloc : IsLocalHomeomorphOn (fun y ↦ (π y, σ y)) S) {W : Set X} (hW : IsOpen W) {y : X}
    (hyS : y ∈ S) (hyW : y ∈ W) (hfin : σ y ≠ OnePoint.infty) :
    ∃ φ : OpenPartialHomeomorph X (E × ℂ), y ∈ φ.source ∧ φ.source ⊆ W ∧
      IsSheetChart β π σ φ := by
  obtain ⟨e, hye, hFe⟩ := hloc y hyS
  haveI : Nonempty B := ⟨π y⟩
  have hval : ∀ x, e x = (π x, σ x) := fun x ↦ (congr_fun hFe x).symm
  obtain ⟨c, hc, hc'⟩ : ∃ c : OpenPartialHomeomorph (OnePoint ℂ) ℂ,
      (∀ z ∈ c.source, ((c z : ℂ) : OnePoint ℂ) = z) ∧ ∀ w : ℂ, (w : OnePoint ℂ) ∈ c.source := by
    refine ⟨(OnePoint.isOpenEmbedding_coe.toOpenPartialHomeomorph ((↑) : ℂ → OnePoint ℂ)).symm,
      fun z hz ↦ ?_, fun w ↦ ?_⟩
    · have h1 := OpenPartialHomeomorph.left_inv _ hz
      rwa [OpenPartialHomeomorph.symm_symm,
        Topology.IsOpenEmbedding.toOpenPartialHomeomorph_apply] at h1
    · rw [OpenPartialHomeomorph.symm_source,
        Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target]
      exact Set.mem_range_self w
  have hsrc : ∀ x ∈ ((e.restrOpen W hW).trans ((hβ.toOpenPartialHomeomorph β).prod c)).source,
      x ∈ W ∧ σ x ∈ c.source := by
    intro x hx
    rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.restrOpen_source,
      Set.mem_inter_iff, Set.mem_preimage, OpenPartialHomeomorph.coe_restrOpen, hval,
      OpenPartialHomeomorph.prod_source, Set.mem_prod] at hx
    exact ⟨hx.1.2, hx.2.2⟩
  have happ : ∀ x, ((e.restrOpen W hW).trans ((hβ.toOpenPartialHomeomorph β).prod c)) x =
      (β (π x), c (σ x)) := by
    intro x
    simp only [OpenPartialHomeomorph.coe_trans, Function.comp_apply,
      OpenPartialHomeomorph.coe_restrOpen, hval, OpenPartialHomeomorph.prod_apply,
      Topology.IsOpenEmbedding.toOpenPartialHomeomorph_apply]
  refine ⟨(e.restrOpen W hW).trans ((hβ.toOpenPartialHomeomorph β).prod c), ?_,
    fun x hx ↦ (hsrc x hx).1, fun x _ ↦ by rw [happ], fun x hx ↦ by rw [happ, hc _ (hsrc x hx).2]⟩
  obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.mp hfin
  rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.restrOpen_source,
    Set.mem_inter_iff, Set.mem_preimage, OpenPartialHomeomorph.coe_restrOpen, hval,
    OpenPartialHomeomorph.prod_source, Set.mem_prod, ← hz,
    Topology.IsOpenEmbedding.toOpenPartialHomeomorph_source]
  exact ⟨⟨hye, hyW⟩, Set.mem_univ _, hc' z⟩

theorem infinitySheetChart_exists_aux [TopologicalSpace B] {β : B → E} {π : X → B}
    {σ : X → OnePoint ℂ} (hβ : Topology.IsOpenEmbedding β) {S : Set X}
    (hloc : IsLocalHomeomorphOn (fun y ↦ (π y, σ y)) S) {W : Set X} (hW : IsOpen W) {y : X}
    (hyS : y ∈ S) (hyW : y ∈ W) (hzero : σ y ≠ ((0 : ℂ) : OnePoint ℂ)) :
    ∃ φ : OpenPartialHomeomorph X (E × ℂ), y ∈ φ.source ∧ φ.source ⊆ W ∧
      IsInfinitySheetChart β π σ φ := by
  have hloc' : IsLocalHomeomorphOn (fun x ↦ (π x, b4cov_sphInv (σ x))) S :=
    ((Homeomorph.refl B).prodCongr b4cov_sphInvHomeo).isLocalHomeomorph.isLocalHomeomorphOn.comp
      hloc fun _ _ ↦ Set.mem_univ _
  have hfin : b4cov_sphInv (σ y) ≠ OnePoint.infty := by
    intro h
    apply hzero
    have h1 := congrArg b4cov_sphInv h
    rwa [b4cov_sphInv_involutive (σ y), b4cov_sphInv_infty] at h1
  obtain ⟨φ, hyφ, hφW, hφf, hφσ⟩ := sheetChart_exists_aux hβ hloc' hW hyS hyW hfin
  refine ⟨φ, hyφ, hφW, hφf, fun x hx ↦ ?_⟩
  rw [← hφσ x hx, b4cov_sphInv_involutive (σ x)]

namespace BranchedFamilyChartsProofs

/-- The root map `s ↦ s · (k_t(sⁿ) / sⁿ)^{1/n}` (principal branch). When `n ≠ 0` and `k t 0 = 0`,
its `n`-th power is `k_t(sⁿ)`. The map supplies the fibre coordinate of a moving power chart.
Source: Forster, *Lectures on Riemann Surfaces*, Springer GTM 81 (1981), Thm. 2.1 (citation not
checked against the text). -/
def rootMap (n : ℕ) (k : E → ℂ → ℂ) (t : E) (s : ℂ) : ℂ :=
  s * (k t (s ^ n) / s ^ n) ^ ((n : ℂ)⁻¹)

theorem rootMap_zero (n : ℕ) (k : E → ℂ → ℂ) (t : E) : rootMap n k t 0 = 0 :=
  zero_mul _

theorem rootMap_pow {n : ℕ} (hn : n ≠ 0) (k : E → ℂ → ℂ) (t : E) (hk0 : k t 0 = 0) (s : ℂ) :
    rootMap n k t s ^ n = k t (s ^ n) := by
  rcases eq_or_ne s 0 with rfl | hs
  · rw [rootMap_zero, zero_pow hn, hk0]
  · unfold rootMap
    rw [mul_pow, Complex.cpow_nat_inv_pow _ hn, mul_div_cancel₀ _ (pow_ne_zero n hs)]

theorem rootMap_rootMap {n : ℕ} (hn : n ≠ 0) (k k' : E → ℂ → ℂ) (t : E) (hk0 : k t 0 = 0)
    (hkk' : ∀ m, k' t (k t m) = m) (hre : ∀ m, m ≠ 0 → 0 < (k t m / m).re) (s : ℂ) :
    rootMap n k' t (rootMap n k t s) = s := by
  rcases eq_or_ne s 0 with rfl | hs
  · rw [rootMap_zero, rootMap_zero]
  have hsn : s ^ n ≠ 0 := pow_ne_zero n hs
  have hx := hre _ hsn
  have hx0 : k t (s ^ n) / s ^ n ≠ 0 := fun h0 ↦ by
    rw [h0, Complex.zero_re] at hx
    exact lt_irrefl _ hx
  have harg : (k t (s ^ n) / s ^ n).arg ≠ Real.pi :=
    (Complex.mem_slitPlane_iff_arg.mp (Complex.mem_slitPlane_iff.mpr (Or.inl hx))).1
  have hc : (k t (s ^ n) / s ^ n) ^ ((n : ℂ)⁻¹) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]
    exact fun h0 ↦ hx0 h0.1
  have h2 : k' t (rootMap n k t s ^ n) / rootMap n k t s ^ n = (k t (s ^ n) / s ^ n)⁻¹ := by
    rw [rootMap_pow hn k t hk0, hkk', inv_div]
  show rootMap n k t s * (k' t (rootMap n k t s ^ n) / rootMap n k t s ^ n) ^ ((n : ℂ)⁻¹) = s
  rw [h2, Complex.inv_cpow _ _ harg,
    show rootMap n k t s = s * (k t (s ^ n) / s ^ n) ^ ((n : ℂ)⁻¹) from rfl, mul_assoc,
    mul_inv_cancel₀ hc, mul_one]

theorem continuousOn_rootMap {n : ℕ} (hn : n ≠ 0) (k : E → ℂ → ℂ) {T : Set E}
    (hk : ContinuousOn (fun q : E × ℂ ↦ k q.1 q.2) (T ×ˢ Set.univ)) {C : ℝ}
    (hC : ∀ t ∈ T, ∀ m, ‖k t m‖ ≤ C * ‖m‖) (hre : ∀ t ∈ T, ∀ m, m ≠ 0 → 0 < (k t m / m).re) :
    ContinuousOn (fun q : E × ℂ ↦ rootMap n k q.1 q.2) (T ×ˢ Set.univ) := by
  rintro ⟨t₀, s₀⟩ ⟨ht₀, -⟩
  rcases eq_or_ne s₀ 0 with rfl | hs₀
  · obtain ⟨D, hD⟩ : ∃ D : ℝ, D = max C 0 ^ ((n : ℝ)⁻¹) := ⟨_, rfl⟩
    have hbound : ∀ q ∈ T ×ˢ (Set.univ : Set ℂ), ‖rootMap n k q.1 q.2‖ ≤ ‖q.2‖ * D := by
      rintro ⟨t, s⟩ ⟨ht, -⟩
      show ‖s * (k t (s ^ n) / s ^ n) ^ ((n : ℂ)⁻¹)‖ ≤ ‖s‖ * D
      rw [norm_mul]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      have hq : ‖k t (s ^ n) / s ^ n‖ ≤ max C 0 := by
        rcases eq_or_ne s 0 with rfl | hs
        · rw [zero_pow hn, div_zero, norm_zero]
          exact le_max_right _ _
        · rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr (pow_ne_zero n hs))]
          exact (hC t ht _).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
      refine (Complex.norm_cpow_le _ _).trans ?_
      have he : (n : ℂ)⁻¹ = (((n : ℝ)⁻¹ : ℝ) : ℂ) := by simp
      rw [he, Complex.ofReal_re, Complex.ofReal_im, mul_zero, Real.exp_zero, div_one, hD]
      exact Real.rpow_le_rpow (norm_nonneg _) hq (inv_nonneg.mpr (Nat.cast_nonneg n))
    have hlim : Filter.Tendsto (fun q : E × ℂ ↦ ‖q.2‖ * D) (nhds (t₀, 0)) (nhds 0) := by
      have h := ((continuous_snd.norm).mul (continuous_const (y := D))).tendsto (t₀, (0 : ℂ))
      convert h using 2
      simp
    have key : Filter.Tendsto (fun q : E × ℂ ↦ rootMap n k q.1 q.2)
        (nhdsWithin (t₀, 0) (T ×ˢ Set.univ)) (nhds (rootMap n k t₀ 0)) := by
      rw [rootMap_zero, tendsto_zero_iff_norm_tendsto_zero]
      exact squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
        (eventually_nhdsWithin_of_forall hbound) (hlim.mono_left nhdsWithin_le_nhds)
    exact key
  · have hsn : s₀ ^ n ≠ 0 := pow_ne_zero n hs₀
    have hmap : ContinuousWithinAt (fun q : E × ℂ ↦ (q.1, q.2 ^ n)) (T ×ˢ Set.univ) (t₀, s₀) :=
      (continuous_fst.prodMk (continuous_snd.pow n)).continuousWithinAt
    have hk' : ContinuousWithinAt (fun q : E × ℂ ↦ k q.1 (q.2 ^ n)) (T ×ˢ Set.univ) (t₀, s₀) :=
      ContinuousWithinAt.comp (f := fun q : E × ℂ ↦ (q.1, q.2 ^ n))
        (g := fun q : E × ℂ ↦ k q.1 q.2) (hk (t₀, s₀ ^ n) ⟨ht₀, Set.mem_univ _⟩) hmap
        (fun q hq ↦ ⟨hq.1, Set.mem_univ _⟩)
    have hdiv : ContinuousWithinAt (fun q : E × ℂ ↦ k q.1 (q.2 ^ n) / q.2 ^ n)
        (T ×ˢ Set.univ) (t₀, s₀) :=
      hk'.div (continuous_snd.pow n).continuousWithinAt hsn
    have hpow : ContinuousWithinAt
        (fun q : E × ℂ ↦ (k q.1 (q.2 ^ n) / q.2 ^ n) ^ ((n : ℂ)⁻¹)) (T ×ˢ Set.univ) (t₀, s₀) :=
      ContinuousAt.comp_continuousWithinAt (g := fun x : ℂ ↦ x ^ ((n : ℂ)⁻¹))
        (f := fun q : E × ℂ ↦ k q.1 (q.2 ^ n) / q.2 ^ n)
        (continuousAt_cpow_const (Complex.mem_slitPlane_iff.mpr (Or.inl (hre t₀ ht₀ (s₀ ^ n) hsn))))
        hdiv
    exact continuous_snd.continuousWithinAt.mul hpow

theorem norm_sub_le_of_lip {g : E → ℂ → ℂ} {T : Set E} {κ : ℝ}
    (hlip : ∀ t ∈ T, ∀ s₁ s₂ : ℂ, ‖g t s₁ - g t s₂‖ ≤ κ * ‖s₁ - s₂‖) {t : E} (ht : t ∈ T)
    (u₁ u₂ : ℂ) : (1 - κ) * ‖u₁ - u₂‖ ≤ ‖(u₁ - g t u₁) - (u₂ - g t u₂)‖ := by
  have h1 : ‖u₁ - u₂‖ ≤ ‖(u₁ - g t u₁) - (u₂ - g t u₂)‖ + ‖g t u₁ - g t u₂‖ := by
    calc ‖u₁ - u₂‖ = ‖((u₁ - g t u₁) - (u₂ - g t u₂)) + (g t u₁ - g t u₂)‖ := by
          congr 1
          ring
      _ ≤ _ := norm_add_le _ _
  have h2 := hlip t ht u₁ u₂
  linarith

theorem exists_sub_inverse {g : E → ℂ → ℂ} {T : Set E} {κ : ℝ} (hκ : κ < 1)
    (hlip : ∀ t ∈ T, ∀ s₁ s₂ : ℂ, ‖g t s₁ - g t s₂‖ ≤ κ * ‖s₁ - s₂‖) :
    ∃ k : E → ℂ → ℂ, ∀ t ∈ T, ∀ v, k t v - g t (k t v) = v := by
  have hex : ∀ t v, ∃ u, t ∈ T → u - g t u = v := by
    intro t v
    by_cases ht : t ∈ T
    · let K : NNReal := ⟨max κ 0, le_max_right _ _⟩
      have hK : K < 1 := by
        rw [← NNReal.coe_lt_coe, NNReal.coe_one]
        exact max_lt hκ zero_lt_one
      have hc : ContractingWith K (fun u ↦ v + g t u) := by
        refine ⟨hK, LipschitzWith.of_dist_le_mul fun u₁ u₂ ↦ ?_⟩
        rw [dist_add_left, dist_eq_norm, dist_eq_norm]
        exact (hlip t ht u₁ u₂).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
      refine ⟨ContractingWith.fixedPoint _ hc, fun _ ↦ ?_⟩
      have hfix : v + g t (ContractingWith.fixedPoint _ hc) = ContractingWith.fixedPoint _ hc :=
        ContractingWith.fixedPoint_isFixedPt hc
      linear_combination -hfix
    · exact ⟨0, fun h ↦ absurd h ht⟩
  choose k hk using hex
  exact ⟨k, fun t ht v ↦ hk t v ht⟩

theorem continuousOn_sub_inverse {g : E → ℂ → ℂ} {T : Set E}
    (hg : ContinuousOn (fun q : E × ℂ ↦ g q.1 q.2) (T ×ˢ Set.univ)) {κ : ℝ} (hκ : κ < 1)
    (hlip : ∀ t ∈ T, ∀ s₁ s₂ : ℂ, ‖g t s₁ - g t s₂‖ ≤ κ * ‖s₁ - s₂‖) {k : E → ℂ → ℂ}
    (hk : ∀ t ∈ T, ∀ v, k t v - g t (k t v) = v) :
    ContinuousOn (fun q : E × ℂ ↦ k q.1 q.2) (T ×ˢ Set.univ) := by
  rintro ⟨t₀, v₀⟩ ⟨ht₀, -⟩
  have h1κ : 0 < 1 - κ := sub_pos.mpr hκ
  obtain ⟨u₀, hu₀⟩ : ∃ u, u = k t₀ v₀ := ⟨_, rfl⟩
  have hv : u₀ - g t₀ u₀ = v₀ := by rw [hu₀]; exact hk t₀ ht₀ v₀
  have hbound : ∀ q ∈ T ×ˢ (Set.univ : Set ℂ), ‖k q.1 q.2 - u₀‖ ≤
      (‖q.2 - v₀‖ + ‖g q.1 u₀ - g t₀ u₀‖) / (1 - κ) := by
    rintro ⟨t, v⟩ ⟨ht, -⟩
    rw [le_div_iff₀ h1κ, mul_comm _ (1 - κ)]
    refine (norm_sub_le_of_lip hlip ht _ _).trans ?_
    rw [hk t ht v, show v - (u₀ - g t u₀) = (v - v₀) + (g t u₀ - g t₀ u₀) by rw [← hv]; ring]
    exact norm_add_le _ _
  have hmap : ContinuousWithinAt (fun q : E × ℂ ↦ (q.1, u₀)) (T ×ˢ Set.univ) (t₀, v₀) :=
    (continuous_fst.prodMk continuous_const).continuousWithinAt
  have hgc : ContinuousWithinAt (fun q : E × ℂ ↦ g q.1 u₀) (T ×ˢ Set.univ) (t₀, v₀) :=
    ContinuousWithinAt.comp (f := fun q : E × ℂ ↦ (q.1, u₀)) (g := fun q : E × ℂ ↦ g q.1 q.2)
      (hg (t₀, u₀) ⟨ht₀, Set.mem_univ _⟩) hmap (fun q hq ↦ ⟨hq.1, Set.mem_univ _⟩)
  have hF : Filter.Tendsto (fun q : E × ℂ ↦ (‖q.2 - v₀‖ + ‖g q.1 u₀ - g t₀ u₀‖) / (1 - κ))
      (nhdsWithin (t₀, v₀) (T ×ˢ Set.univ)) (nhds 0) := by
    have h1 : Continuous fun q : E × ℂ ↦ ‖q.2 - v₀‖ :=
      (continuous_snd.sub (continuous_const (y := v₀))).norm
    have h2 : ContinuousWithinAt (fun q : E × ℂ ↦ ‖g q.1 u₀ - g t₀ u₀‖) (T ×ˢ Set.univ) (t₀, v₀) :=
      (hgc.sub (continuousWithinAt_const (b := g t₀ u₀))).norm
    have h : ContinuousWithinAt
        (fun q : E × ℂ ↦ (‖q.2 - v₀‖ + ‖g q.1 u₀ - g t₀ u₀‖) / (1 - κ)) (T ×ˢ Set.univ) (t₀, v₀) :=
      ((h1.continuousWithinAt).add h2).div_const (1 - κ)
    convert h.tendsto using 2
    simp
  have hlim : Filter.Tendsto (fun q : E × ℂ ↦ k q.1 q.2) (nhdsWithin (t₀, v₀) (T ×ˢ Set.univ))
      (nhds u₀) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
      (eventually_nhdsWithin_of_forall hbound) hF
  subst hu₀
  exact hlim

end BranchedFamilyChartsProofs

theorem movingPowerChart_exists_aux {β : B → E} {π : X → B} {σ : X → OnePoint ℂ}
    (a : E → ℂ) {n : ℕ} (hn : 0 < n) (Ψ : OpenPartialHomeomorph X (E × ℂ))
    (hΨ : IsFibredChart β π Ψ) (g : E → ℂ → ℂ) {T : Set E} (hT : IsOpen T)
    (hg : ContinuousOn (fun q : E × ℂ ↦ g q.1 q.2) (T ×ˢ Set.univ)) {κ : ℝ} (hκ : κ < 1)
    (hlip : ∀ t ∈ T, ∀ s₁ s₂ : ℂ, ‖g t s₁ - g t s₂‖ ≤ κ * ‖s₁ - s₂‖)
    (hg0 : ∀ t ∈ T, g t 0 = 0)
    (hσ : ∀ y ∈ Ψ.source, β (π y) ∈ T ∧
      σ y = ((a (β (π y)) + ((Ψ y).2 ^ n - g (β (π y)) ((Ψ y).2 ^ n)) : ℂ) : OnePoint ℂ))
    {W : Set X} (hW : IsOpen W) {y : X} (hyW : y ∈ W) (hyΨ : y ∈ Ψ.source) :
    ∃ φ : OpenPartialHomeomorph X (E × ℂ), y ∈ φ.source ∧ φ.source ⊆ W ∩ Ψ.source ∧
      IsMovingPowerChart β π σ a n φ := by
  have hn' : n ≠ 0 := hn.ne'
  have h1κ : 0 < 1 - κ := sub_pos.mpr hκ
  obtain ⟨k, hk⟩ := BranchedFamilyChartsProofs.exists_sub_inverse hκ hlip
  obtain ⟨h, hh⟩ : ∃ h : E → ℂ → ℂ, ∀ t m, h t m = m - g t m := ⟨_, fun _ _ ↦ rfl⟩
  have hz : ∀ x : ℂ, (1 - κ) * ‖x‖ ≤ 0 → x = 0 := by
    intro x hx
    by_contra hne
    have := mul_pos h1κ (norm_pos_iff.mpr hne)
    linarith
  have hgm : ∀ t ∈ T, ∀ m, ‖g t m‖ ≤ κ * ‖m‖ := by
    intro t ht m
    have h1 := hlip t ht m 0
    rwa [hg0 t ht, sub_zero, sub_zero] at h1
  have hh0 : ∀ t ∈ T, h t 0 = 0 := fun t ht ↦ by rw [hh, hg0 t ht, sub_zero]
  have hhC : ∀ t ∈ T, ∀ m, ‖h t m‖ ≤ 2 * ‖m‖ := by
    intro t ht m
    have h1 : ‖g t m‖ ≤ ‖m‖ := (hgm t ht m).trans (mul_le_of_le_one_left (norm_nonneg _) hκ.le)
    rw [hh]
    linarith [norm_sub_le m (g t m)]
  have hhre : ∀ t ∈ T, ∀ m, m ≠ 0 → 0 < (h t m / m).re := by
    intro t ht m hm
    have hlt : ‖g t m / m‖ < 1 := by
      rw [norm_div, div_lt_one (norm_pos_iff.mpr hm)]
      exact (hgm t ht m).trans_lt (mul_lt_of_lt_one_left (norm_pos_iff.mpr hm) hκ)
    have heq : h t m / m = 1 - g t m / m := by rw [hh, sub_div, div_self hm]
    rw [heq, Complex.sub_re, Complex.one_re]
    linarith [Complex.re_le_norm (g t m / m)]
  have hkh : ∀ t ∈ T, ∀ m, k t (h t m) = m := by
    intro t ht m
    have h2 := BranchedFamilyChartsProofs.norm_sub_le_of_lip hlip ht (k t (h t m)) m
    rw [hk t ht, ← hh, sub_self, norm_zero] at h2
    exact sub_eq_zero.mp (hz _ h2)
  have hhk : ∀ t ∈ T, ∀ v, h t (k t v) = v := fun t ht v ↦ by rw [hh]; exact hk t ht v
  have hk0 : ∀ t ∈ T, k t 0 = 0 := fun t ht ↦ by
    have h2 := hkh t ht 0
    rwa [hh0 t ht] at h2
  have hkC : ∀ t ∈ T, ∀ v, ‖k t v‖ ≤ (1 - κ)⁻¹ * ‖v‖ := by
    intro t ht v
    have h2 := BranchedFamilyChartsProofs.norm_sub_le_of_lip hlip ht (k t v) 0
    rw [hk t ht v, hg0 t ht] at h2
    simp only [sub_zero] at h2
    rw [inv_mul_eq_div, le_div_iff₀ h1κ]
    linarith
  have hkre : ∀ t ∈ T, ∀ v, v ≠ 0 → 0 < (k t v / v).re := by
    intro t ht v hv
    have hu : k t v ≠ 0 := fun h0 ↦ hv (by rw [← hhk t ht v, h0, hh0 t ht])
    have heq : k t v / v = (h t (k t v) / k t v)⁻¹ := by rw [hhk t ht v, inv_div]
    have hpos := hhre t ht _ hu
    have hne : h t (k t v) / k t v ≠ 0 := fun h0 ↦ by
      rw [h0, Complex.zero_re] at hpos
      exact lt_irrefl _ hpos
    rw [heq, Complex.inv_re]
    exact div_pos hpos (Complex.normSq_pos.mpr hne)
  have hhc : ContinuousOn (fun q : E × ℂ ↦ h q.1 q.2) (T ×ˢ Set.univ) := by
    have he : (fun q : E × ℂ ↦ h q.1 q.2) = fun q ↦ q.2 - g q.1 q.2 := funext fun q ↦ hh _ _
    rw [he]
    exact continuousOn_snd.sub hg
  have hkc := BranchedFamilyChartsProofs.continuousOn_sub_inverse hg hκ hlip hk
  let M : OpenPartialHomeomorph (E × ℂ) (E × ℂ) :=
    { toFun := fun q ↦ (q.1, BranchedFamilyChartsProofs.rootMap n h q.1 q.2)
      invFun := fun q ↦ (q.1, BranchedFamilyChartsProofs.rootMap n k q.1 q.2)
      source := T ×ˢ Set.univ
      target := T ×ˢ Set.univ
      map_source' := fun q hq ↦ ⟨hq.1, Set.mem_univ _⟩
      map_target' := fun q hq ↦ ⟨hq.1, Set.mem_univ _⟩
      left_inv' := fun q hq ↦ Prod.ext rfl
        (BranchedFamilyChartsProofs.rootMap_rootMap hn' h k q.1 (hh0 q.1 hq.1) (hkh q.1 hq.1)
          (hhre q.1 hq.1) q.2)
      right_inv' := fun q hq ↦ Prod.ext rfl
        (BranchedFamilyChartsProofs.rootMap_rootMap hn' k h q.1 (hk0 q.1 hq.1) (hhk q.1 hq.1)
          (hkre q.1 hq.1) q.2)
      open_source := hT.prod isOpen_univ
      open_target := hT.prod isOpen_univ
      continuousOn_toFun := continuousOn_fst.prodMk
        (BranchedFamilyChartsProofs.continuousOn_rootMap hn' h hhc hhC hhre)
      continuousOn_invFun := continuousOn_fst.prodMk
        (BranchedFamilyChartsProofs.continuousOn_rootMap hn' k hkc hkC hkre) }
  have hMs : M.source = T ×ˢ Set.univ := rfl
  have hsrc : ((Ψ.restrOpen W hW).trans M).source = (Ψ.source ∩ W) ∩ Ψ ⁻¹' (T ×ˢ Set.univ) := by
    rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.restrOpen_source,
      OpenPartialHomeomorph.coe_restrOpen, hMs]
  have happ : ∀ x, ((Ψ.restrOpen W hW).trans M) x =
      ((Ψ x).1, BranchedFamilyChartsProofs.rootMap n h (Ψ x).1 (Ψ x).2) := by
    intro x
    rw [OpenPartialHomeomorph.coe_trans, OpenPartialHomeomorph.coe_restrOpen]
    rfl
  refine ⟨(Ψ.restrOpen W hW).trans M, ?_, ?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rw [hsrc]
    refine ⟨⟨hyΨ, hyW⟩, ?_⟩
    rw [Set.mem_preimage, Set.mem_prod, hΨ y hyΨ]
    exact ⟨(hσ y hyΨ).1, Set.mem_univ _⟩
  · rw [hsrc]
    exact fun x hx ↦ ⟨hx.1.2, hx.1.1⟩
  · rw [hsrc] at hx
    rw [happ]
    exact hΨ x hx.1.1
  · rw [hsrc] at hx
    have hxΨ := hx.1.1
    have hxT := (hσ x hxΨ).1
    rw [happ, (hσ x hxΨ).2]
    dsimp only
    rw [hΨ x hxΨ, BranchedFamilyChartsProofs.rootMap_pow hn' h _ (hh0 _ hxT), hh]

namespace BranchedFamilyChartsProofs

/-- A continuous nonvanishing `e`-th root of an analytic function is analytic (local copy of
`contDiffOn_of_continuousOn_pow_eq`, `HurwitzFamilyAnalyticB62bRoot.lean`, kept here so that the
general chart files import only Mathlib and `HurwitzFamilyAtlasDefs`). Source: the holomorphic
inverse function theorem for `z ↦ zᵉ` at a nonzero point (Forster, *Lectures on Riemann Surfaces*,
Springer GTM 81 (1981), Thm. 2.1; citation not checked against the text). -/
theorem contDiffOn_root (s : Set E) (hs : IsOpen s) (h r : E → ℂ) (hh : ContDiffOn ℂ ω h s)
    (hr : ContinuousOn r s) (e : ℕ) (he : 0 < e)
    (hne : ∀ q ∈ s, r q ≠ 0) (hpow : ∀ q ∈ s, r q ^ e = h q) :
    ContDiffOn ℂ ω r s := by
  intro q hq
  have hs_q : s ∈ nhds q := hs.mem_nhds hq
  have hhq : ContDiffAt ℂ ω h q := (hh q hq).contDiffAt hs_q
  have hrq : ContinuousAt r q := (hr q hq).continuousAt hs_q
  let p : ℂ → ℂ := fun z ↦ z ^ e
  have hp : ContDiffAt ℂ ω p (r q) := by
    dsimp [p]
    fun_prop
  have hcoef : (e : ℂ) * r q ^ (e - 1) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.ne_of_gt he)) (pow_ne_zero _ (hne q hq))
  let d : ℂ ≃L[ℂ] ℂ := ContinuousLinearEquiv.unitsEquivAut ℂ
    (Units.mk0 ((e : ℂ) * r q ^ (e - 1)) hcoef)
  have hpd : HasFDerivAt p (d : ℂ →L[ℂ] ℂ) (r q) := by
    dsimp [p, d]
    exact (hasDerivAt_pow e (r q)).hasFDerivAt_equiv hcoef
  let l : ℂ → ℂ := hp.localInverse hpd (by simp)
  have hl : ContDiffAt ℂ ω l (h q) := by
    rw [← hpow q hq]
    exact hp.to_localInverse hpd (by simp)
  have hlh : ContDiffAt ℂ ω (l ∘ h) q := hl.comp q hhq
  apply ContDiffAt.contDiffWithinAt
  apply hlh.congr_of_eventuallyEq
  have hleft : ∀ᶠ z in nhds (r q), l (p z) = z := by
    exact hp.hasStrictFDerivAt' hpd (by simp) |>.eventually_left_inverse
  filter_upwards [hrq hleft, hs_q] with x hx hxs
  rw [Function.comp_apply, ← hpow x hxs]
  exact hx.symm

/-- If `sphInv w = c` with `c` finite, then `w ≠ 0` and `c = w⁻¹`.
Source: `b4cov_sphInv_zero`, `b4cov_sphInv_coe` (`HurwitzPrymCovSphere.lean`). -/
theorem sphInv_coe_eq_coe {w c : ℂ}
    (h : b4cov_sphInv (w : OnePoint ℂ) = (c : OnePoint ℂ)) : w ≠ 0 ∧ c = w⁻¹ := by
  have hw : w ≠ 0 := by
    rintro rfl
    rw [b4cov_sphInv_zero] at h
    exact OnePoint.infty_ne_coe c h
  rw [b4cov_sphInv_coe hw] at h
  exact ⟨hw, (OnePoint.coe_injective h).symm⟩

/-- The transition between two fibred charts is analytic once its fibre component is.
Source: the `fibred` field of `HolomorphicFamilyAtlas`; Kodaira, *Complex Manifolds and
Deformation of Complex Structures*, §2.1 (citation not checked against the text). -/
theorem transition_contDiffOn_of_snd {β : B → E} {π : X → B}
    {φ ψ : OpenPartialHomeomorph X (E × ℂ)} (hφ : IsFibredChart β π φ)
    (hψ : IsFibredChart β π ψ) {F : E × ℂ → ℂ}
    (hF : ContDiffOn ℂ ω F (φ.symm.trans ψ).source)
    (hFeq : ∀ q ∈ (φ.symm.trans ψ).source, (ψ (φ.symm q)).2 = F q) :
    ContDiffOn ℂ ω (φ.symm.trans ψ) (φ.symm.trans ψ).source := by
  refine (contDiffOn_fst.prodMk hF).congr fun q hq ↦ ?_
  have hq' := hq
  rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source] at hq'
  have hx : φ.symm q ∈ φ.source := φ.map_target hq'.1
  show ψ (φ.symm q) = (q.1, F q)
  refine Prod.ext ?_ (hFeq q hq)
  show (ψ (φ.symm q)).1 = q.1
  rw [hψ _ hq'.2, ← hφ _ hx, φ.right_inv hq'.1]

end BranchedFamilyChartsProofs

theorem branchedChartSet_sheet_transition_aux {β : B → E} {π : X → B} {σ : X → OnePoint ℂ}
    {C : B → Type} [∀ b, TopologicalSpace (C b)] [∀ b, ChartedSpace ℂ (C b)]
    [∀ b, IsManifold 𝓘(ℂ, ℂ) ω (C b)] {e : ∀ b, C b ≃ₜ {x // π x = b}} {r : ℕ}
    (f : ∀ b, C b → OnePoint ℂ) (hf : ∀ b, ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (f b))
    (hσf : ∀ b (x : C b), σ (e b x).val = f b x)
    (p : E → Fin r → ℂ) (hp : AnalyticOnNhd ℂ p (Set.range β)) :
    ∀ φ ∈ branchedChartSet β π σ p, ∀ ψ ∈ branchedChartSet β π σ p,
      (((IsSheetChart β π σ φ ∨ IsInfinitySheetChart β π σ φ) ∧
          φ.source ⊆ unbranchedSet β π σ p) ∨
        ((IsSheetChart β π σ ψ ∨ IsInfinitySheetChart β π σ ψ) ∧
          ψ.source ⊆ unbranchedSet β π σ p)) →
      ContDiffOn ℂ ω (φ.symm.trans ψ) (φ.symm.trans ψ).source := by
  intro φ hφ ψ hψ hsheet
  have hfib : ∀ χ ∈ branchedChartSet β π σ p, IsFibredChart β π χ := by
    rintro χ (⟨h | h, -⟩ | ⟨j, n, -, h, -⟩)
    · exact h.1
    · exact h.1
    · exact h.1
  have hUo : IsOpen (φ.symm.trans ψ).source := (φ.symm.trans ψ).open_source
  have hmem : ∀ q ∈ (φ.symm.trans ψ).source, q ∈ φ.target ∧ φ.symm q ∈ ψ.source := by
    intro q hq
    rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source] at hq
    exact hq
  have hx : ∀ q ∈ (φ.symm.trans ψ).source, φ.symm q ∈ φ.source :=
    fun q hq ↦ φ.map_target (hmem q hq).1
  have hφq : ∀ q ∈ (φ.symm.trans ψ).source, φ (φ.symm q) = q :=
    fun q hq ↦ φ.right_inv (hmem q hq).1
  have ht : ∀ q ∈ (φ.symm.trans ψ).source, β (π (φ.symm q)) = q.1 := fun q hq ↦ by
    rw [← hfib φ hφ _ (hx q hq), hφq q hq]
  have hpj : ∀ q ∈ (φ.symm.trans ψ).source, ∀ j,
      ContDiffAt ℂ ω (fun q : E × ℂ ↦ p q.1 j) q := by
    intro q hq j
    have h1 : ContDiffAt ℂ ω p q.1 := (hp q.1 ⟨_, ht q hq⟩).contDiffAt
    exact (contDiffAt_pi.mp h1 j).comp q contDiffAt_fst
  have hwc : ContinuousOn (fun q ↦ (ψ (φ.symm q)).2) (φ.symm.trans ψ).source :=
    continuous_snd.comp_continuousOn (φ.symm.trans ψ).continuousOn
  have hon : ∀ F : E × ℂ → ℂ, (∀ q ∈ (φ.symm.trans ψ).source, ContDiffAt ℂ ω F q) →
      (∀ q ∈ (φ.symm.trans ψ).source, (ψ (φ.symm q)).2 = F q) →
      ContDiffOn ℂ ω (φ.symm.trans ψ) (φ.symm.trans ψ).source := fun F hF hFeq ↦
    BranchedFamilyChartsProofs.transition_contDiffOn_of_snd (hfib φ hφ) (hfib ψ hψ)
      (fun q hq ↦ (hF q hq).contDiffWithinAt) hFeq
  have hroot : ∀ (h : E × ℂ → ℂ) (m : ℕ), 0 < m →
      (∀ q ∈ (φ.symm.trans ψ).source, ContDiffAt ℂ ω h q) →
      (∀ q ∈ (φ.symm.trans ψ).source, (ψ (φ.symm q)).2 ^ m = h q ∧ h q ≠ 0) →
      ContDiffOn ℂ ω (φ.symm.trans ψ) (φ.symm.trans ψ).source := by
    intro h m hm hh hrel
    refine BranchedFamilyChartsProofs.transition_contDiffOn_of_snd (hfib φ hφ) (hfib ψ hψ)
      (BranchedFamilyChartsProofs.contDiffOn_root _ hUo h _
        (fun q hq ↦ (hh q hq).contDiffWithinAt) hwc m hm (fun q hq h0 ↦ ?_)
        fun q hq ↦ (hrel q hq).1) fun _ _ ↦ rfl
    apply (hrel q hq).2
    rw [← (hrel q hq).1]
    exact (congrArg (· ^ m) h0).trans (zero_pow hm.ne')
  have caseA : ((IsSheetChart β π σ φ ∨ IsInfinitySheetChart β π σ φ) ∧
      φ.source ⊆ unbranchedSet β π σ p) →
      ContDiffOn ℂ ω (φ.symm.trans ψ) (φ.symm.trans ψ).source := by
    rintro ⟨hφS | hφI, hφu⟩
    · have hσ : ∀ q ∈ (φ.symm.trans ψ).source, σ (φ.symm q) = (q.2 : OnePoint ℂ) :=
        fun q hq ↦ by rw [hφS.2 _ (hx q hq), hφq q hq]
      rcases hψ with ⟨hψS | hψI, -⟩ | ⟨k, m, hm, hψP, -⟩
      · refine hon (fun q ↦ q.2) (fun q _ ↦ contDiffAt_snd) fun q hq ↦ ?_
        show (ψ (φ.symm q)).2 = q.2
        apply OnePoint.coe_injective
        rw [← hψS.2 _ (hmem q hq).2, hσ q hq]
      · have hrel : ∀ q ∈ (φ.symm.trans ψ).source, q.2 ≠ 0 ∧ (ψ (φ.symm q)).2 = q.2⁻¹ := by
          intro q hq
          have h1 := hψI.2 _ (hmem q hq).2
          rw [hσ q hq] at h1
          obtain ⟨hw, hc⟩ := BranchedFamilyChartsProofs.sphInv_coe_eq_coe h1.symm
          exact ⟨by rw [hc]; exact inv_ne_zero hw, by rw [hc, inv_inv]⟩
        exact hon (fun q ↦ q.2⁻¹) (fun q hq ↦ contDiffAt_snd.inv (hrel q hq).1)
          fun q hq ↦ (hrel q hq).2
      · refine hroot (fun q ↦ q.2 - p q.1 k) m hm
          (fun q hq ↦ contDiffAt_snd.sub (hpj q hq k)) fun q hq ↦ ?_
        have h1 := hψP.2 _ (hmem q hq).2
        beta_reduce at h1
        rw [hσ q hq, ht q hq] at h1
        have h2 := OnePoint.coe_injective h1
        have h3 : σ (φ.symm q) ≠ ((p (β (π (φ.symm q))) k : ℂ) : OnePoint ℂ) := hφu (hx q hq) k
        rw [hσ q hq, ht q hq] at h3
        refine ⟨?_, fun h0 ↦ h3 ?_⟩
        · show (ψ (φ.symm q)).2 ^ m = q.2 - p q.1 k
          linear_combination -h2
        · rw [sub_eq_zero.mp h0]
    · have hσ : ∀ q ∈ (φ.symm.trans ψ).source,
          σ (φ.symm q) = b4cov_sphInv (q.2 : OnePoint ℂ) :=
        fun q hq ↦ by rw [hφI.2 _ (hx q hq), hφq q hq]
      rcases hψ with ⟨hψS | hψI, -⟩ | ⟨k, m, hm, hψP, -⟩
      · have hrel : ∀ q ∈ (φ.symm.trans ψ).source, q.2 ≠ 0 ∧ (ψ (φ.symm q)).2 = q.2⁻¹ := by
          intro q hq
          have h1 := hψS.2 _ (hmem q hq).2
          rw [hσ q hq] at h1
          exact BranchedFamilyChartsProofs.sphInv_coe_eq_coe h1
        exact hon (fun q ↦ q.2⁻¹) (fun q hq ↦ contDiffAt_snd.inv (hrel q hq).1)
          fun q hq ↦ (hrel q hq).2
      · refine hon (fun q ↦ q.2) (fun q _ ↦ contDiffAt_snd) fun q hq ↦ ?_
        show (ψ (φ.symm q)).2 = q.2
        have h1 := hψI.2 _ (hmem q hq).2
        rw [hσ q hq] at h1
        exact (OnePoint.coe_injective (b4cov_sphInv_involutive.injective h1)).symm
      · have hrel : ∀ q ∈ (φ.symm.trans ψ).source, q.2 ≠ 0 ∧
            (ψ (φ.symm q)).2 ^ m = q.2⁻¹ - p q.1 k ∧ q.2⁻¹ - p q.1 k ≠ 0 := by
          intro q hq
          have h1 := hψP.2 _ (hmem q hq).2
          beta_reduce at h1
          rw [hσ q hq, ht q hq] at h1
          obtain ⟨hz, hc⟩ := BranchedFamilyChartsProofs.sphInv_coe_eq_coe h1
          have h3 : σ (φ.symm q) ≠ ((p (β (π (φ.symm q))) k : ℂ) : OnePoint ℂ) :=
            hφu (hx q hq) k
          rw [hσ q hq, ht q hq, b4cov_sphInv_coe hz] at h3
          refine ⟨hz, by linear_combination hc, fun h0 ↦ h3 ?_⟩
          rw [sub_eq_zero.mp h0]
        exact hroot (fun q ↦ q.2⁻¹ - p q.1 k) m hm
          (fun q hq ↦ (contDiffAt_snd.inv (hrel q hq).1).sub (hpj q hq k))
          fun q hq ↦ ⟨(hrel q hq).2.1, (hrel q hq).2.2⟩
  rcases hsheet with hφs | ⟨hψk, -⟩
  · exact caseA hφs
  · rcases hφ with hφs | ⟨j, n, hn, hφP, -⟩
    · exact caseA hφs
    · have hσ : ∀ q ∈ (φ.symm.trans ψ).source,
          σ (φ.symm q) = ((p q.1 j + q.2 ^ n : ℂ) : OnePoint ℂ) := fun q hq ↦ by
        have h1 := hφP.2 _ (hx q hq)
        beta_reduce at h1
        rw [h1, ht q hq, hφq q hq]
      rcases hψk with hψS | hψI
      · refine hon (fun q ↦ p q.1 j + q.2 ^ n)
          (fun q hq ↦ (hpj q hq j).add (contDiffAt_snd.pow n)) fun q hq ↦ ?_
        show (ψ (φ.symm q)).2 = p q.1 j + q.2 ^ n
        apply OnePoint.coe_injective
        rw [← hψS.2 _ (hmem q hq).2, hσ q hq]
      · have hrel : ∀ q ∈ (φ.symm.trans ψ).source, p q.1 j + q.2 ^ n ≠ 0 ∧
            (ψ (φ.symm q)).2 = (p q.1 j + q.2 ^ n)⁻¹ := by
          intro q hq
          have h1 := hψI.2 _ (hmem q hq).2
          rw [hσ q hq] at h1
          obtain ⟨hw, hc⟩ := BranchedFamilyChartsProofs.sphInv_coe_eq_coe h1.symm
          exact ⟨by rw [hc]; exact inv_ne_zero hw, by rw [hc, inv_inv]⟩
        exact hon (fun q ↦ (p q.1 j + q.2 ^ n)⁻¹)
          (fun q hq ↦ ((hpj q hq j).add (contDiffAt_snd.pow n)).inv (hrel q hq).1)
          fun q hq ↦ (hrel q hq).2

namespace BranchedFamilyChartsProofs

/-- A transition between two fibred charts is `(t, z) ↦ (t, fibre component)`.
Source: the `fibred` field of `HolomorphicFamilyAtlas` (citation not checked against the text). -/
theorem transition_apply {β : B → E} {π : X → B} {φ ψ : OpenPartialHomeomorph X (E × ℂ)}
    (hφ : IsFibredChart β π φ) (hψ : IsFibredChart β π ψ) {q : E × ℂ}
    (hq : q ∈ (φ.symm.trans ψ).source) : (φ.symm.trans ψ) q = (q.1, (ψ (φ.symm q)).2) := by
  rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source] at hq
  rw [OpenPartialHomeomorph.coe_trans, Function.comp_apply]
  refine Prod.ext ?_ rfl
  show (ψ (φ.symm q)).1 = q.1
  rw [hψ _ hq.2, ← hφ _ (φ.map_target hq.1), φ.right_inv hq.1]

/-- Two moving power charts about the same branch value `a` have fibre components related by
`w'ᵐ = wⁿ` on the source of their transition.
Source: `IsMovingPowerChart` (citation not checked against the text). -/
theorem transition_pow_eq {β : B → E} {π : X → B} {σ : X → OnePoint ℂ} {a : E → ℂ}
    {φ ψ : OpenPartialHomeomorph X (E × ℂ)} {n m : ℕ} (hφ : IsMovingPowerChart β π σ a n φ)
    (hψ : IsMovingPowerChart β π σ a m ψ) :
    ∀ q ∈ (φ.symm.trans ψ).source, (ψ (φ.symm q)).2 ^ m = q.2 ^ n := by
  intro q hq
  rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source] at hq
  have h1 := hφ.2 _ (φ.map_target hq.1)
  rw [hψ.2 _ hq.2, φ.right_inv hq.1] at h1
  exact add_left_cancel (OnePoint.coe_injective h1)

/-- **Counting.** If `F` is injective on the fibres of an open `U ⊆ E × ℂ` and `Fᵐ = zⁿ` there,
then `n ≤ m` at a point of `U` with `z = 0`: the `n` points `r ζⁱ` of a small fibre circle have
pairwise distinct `F`-values among the at most `m` roots of `rⁿ`.
Source: Forster, *Lectures on Riemann Surfaces*, Springer GTM 81 (1981), Thm. 2.1 and §4
(multiplicity of `z ↦ zⁿ`; citation not checked against the text). -/
theorem le_of_pow_eq_pow_of_injOn {U : Set (E × ℂ)} (hU : IsOpen U) {F : E × ℂ → ℂ} {n m : ℕ}
    (hn : 0 < n) (hm : 0 < m) (hpow : ∀ q ∈ U, F q ^ m = q.2 ^ n)
    (hinj : ∀ q₁ ∈ U, ∀ q₂ ∈ U, q₁.1 = q₂.1 → F q₁ = F q₂ → q₁ = q₂) {q₀ : E × ℂ}
    (hq₀ : q₀ ∈ U) (h0 : q₀.2 = 0) : n ≤ m := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hU q₀ hq₀
  have hζ : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / n)) n :=
    Complex.isPrimitiveRoot_exp n hn.ne'
  obtain ⟨ζ, hζdef⟩ : ∃ ζ : ℂ, ζ = Complex.exp (2 * Real.pi * Complex.I / n) := ⟨_, rfl⟩
  rw [← hζdef] at hζ
  have hζn : ‖ζ‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg _) hn.ne').mp
    (by rw [← norm_pow, hζ.pow_eq_one, norm_one])
  have hr0 : 0 < δ / 2 := half_pos hδ
  obtain ⟨z, hz⟩ : ∃ z : ℕ → ℂ, ∀ i, z i = ((δ / 2 : ℝ) : ℂ) * ζ ^ i := ⟨_, fun _ ↦ rfl⟩
  have hzU : ∀ i, (q₀.1, z i) ∈ U := by
    intro i
    apply hball
    rw [Metric.mem_ball, Prod.dist_eq]
    dsimp only
    rw [dist_self, dist_eq_norm, h0, sub_zero, hz, norm_mul, norm_pow, hζn, one_pow, mul_one,
      Complex.norm_of_nonneg hr0.le]
    exact max_lt hδ (half_lt_self hδ)
  have hzpow : ∀ i, z i ^ n = ((δ / 2 : ℝ) : ℂ) ^ n := by
    intro i
    rw [hz, mul_pow, ← pow_mul, mul_comm i n, pow_mul, hζ.pow_eq_one, one_pow, mul_one]
  have hmaps : Set.MapsTo (fun i ↦ F (q₀.1, z i)) (Finset.range n : Set ℕ)
      ((Polynomial.nthRoots m (((δ / 2 : ℝ) : ℂ) ^ n)).toFinset : Set ℂ) := by
    intro i _
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_nthRoots hm, hpow _ (hzU i)]
    exact hzpow i
  have hinjOn : Set.InjOn (fun i ↦ F (q₀.1, z i)) (Finset.range n : Set ℕ) := by
    intro i hi k hk hik
    have h1 := hinj _ (hzU i) _ (hzU k) rfl hik
    have h2 : z i = z k := congrArg Prod.snd h1
    rw [hz, hz] at h2
    have h3 : ζ ^ i = ζ ^ k :=
      mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hr0.ne') h2
    exact hζ.pow_inj (Finset.mem_range.mp hi) (Finset.mem_range.mp hk) h3
  have hcard := Finset.card_le_card_of_injOn _ hmaps hinjOn
  rw [Finset.card_range] at hcard
  exact hcard.trans ((Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots _ _))

/-- **Local constancy.** A continuous `F` on an open `U ⊆ E × ℂ` with `Fⁿ = zⁿ` is `ζ · z` near a
point of `U` with `z = 0`, for one `n`-th root of unity `ζ`, hence analytic there: `F / z` is a
continuous map to the finite set of `n`-th roots of unity on the preconnected set
`ball × (punctured disc)`. Source: Forster, *Lectures on Riemann Surfaces*, Springer GTM 81 (1981),
Thm. 2.1 (citation not checked against the text). -/
theorem contDiffAt_of_pow_eq_pow {U : Set (E × ℂ)} (hU : IsOpen U) {F : E × ℂ → ℂ} {n : ℕ}
    (hn : 0 < n) (hF : ContinuousOn F U) (hpow : ∀ q ∈ U, F q ^ n = q.2 ^ n) {q₀ : E × ℂ}
    (hq₀ : q₀ ∈ U) (h0 : q₀.2 = 0) : ContDiffAt ℂ ω F q₀ := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hU q₀ hq₀
  obtain ⟨P, hP⟩ : ∃ P : E × (ℝ × ℝ) → E × ℂ,
      ∀ x, P x = (x.1, (x.2.1 : ℂ) * Complex.exp (x.2.2 * Complex.I)) := ⟨_, fun _ ↦ rfl⟩
  have hPc : Continuous P := by
    have he : P = fun x : E × (ℝ × ℝ) ↦
        (x.1, (x.2.1 : ℂ) * Complex.exp (x.2.2 * Complex.I)) := funext hP
    rw [he]
    exact continuous_fst.prodMk ((Complex.continuous_ofReal.comp (continuous_fst.comp
      continuous_snd)).mul (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
        (continuous_snd.comp continuous_snd)).mul continuous_const)))
  have hS : IsPreconnected (Metric.ball q₀.1 δ ×ˢ (Set.Ioo 0 δ ×ˢ (Set.univ : Set ℝ))) :=
    Metric.isPreconnected_ball.prod (isPreconnected_Ioo.prod isPreconnected_univ)
  have hV := hS.image P hPc.continuousOn
  have hVsub : ∀ v ∈ P '' (Metric.ball q₀.1 δ ×ˢ (Set.Ioo 0 δ ×ˢ (Set.univ : Set ℝ))),
      v ∈ U ∧ v.2 ≠ 0 := by
    rintro v ⟨x, ⟨hx1, ⟨hr1, hr2⟩, -⟩, rfl⟩
    have hnorm : ‖(P x).2‖ = x.2.1 := by
      rw [hP, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_of_nonneg hr1.le]
    refine ⟨hball ?_, fun h ↦ ?_⟩
    · rw [Metric.mem_ball, Prod.dist_eq, dist_eq_norm (P x).2, h0, sub_zero, hnorm]
      refine max_lt ?_ hr2
      rw [hP]
      exact hx1
    · rw [h, norm_zero] at hnorm
      exact hr1.ne hnorm
  have hG : ContinuousOn (fun v ↦ F v / v.2)
      (P '' (Metric.ball q₀.1 δ ×ˢ (Set.Ioo 0 δ ×ˢ (Set.univ : Set ℝ)))) :=
    (hF.mono fun v hv ↦ (hVsub v hv).1).div continuousOn_snd fun v hv ↦ (hVsub v hv).2
  have hGT : Set.MapsTo (fun v ↦ F v / v.2)
      (P '' (Metric.ball q₀.1 δ ×ˢ (Set.Ioo 0 δ ×ˢ (Set.univ : Set ℝ)))) {ζ : ℂ | ζ ^ n = 1} := by
    intro v hv
    show (F v / v.2) ^ n = 1
    rw [div_pow, hpow v (hVsub v hv).1, div_self (pow_ne_zero _ (hVsub v hv).2)]
  have hTf : {ζ : ℂ | ζ ^ n = 1}.Finite :=
    (Polynomial.nthRoots n (1 : ℂ)).toFinset.finite_toSet.subset fun ζ hζ ↦ by
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_nthRoots hn]
      exact hζ
  have hv₀ : P (q₀.1, (δ / 2, 0)) ∈
      P '' (Metric.ball q₀.1 δ ×ˢ (Set.Ioo 0 δ ×ˢ (Set.univ : Set ℝ))) :=
    Set.mem_image_of_mem _ ⟨Metric.mem_ball_self hδ, ⟨half_pos hδ, half_lt_self hδ⟩,
      Set.mem_univ _⟩
  have heq : ∀ q ∈ Metric.ball q₀ δ,
      F q = (F (P (q₀.1, (δ / 2, 0))) / (P (q₀.1, (δ / 2, 0))).2) * q.2 := by
    intro q hq
    by_cases hq2 : q.2 = 0
    · have h1 := hpow q (hball hq)
      rw [hq2, zero_pow hn.ne'] at h1
      rw [hq2, mul_zero]
      exact (pow_eq_zero_iff hn.ne').mp h1
    · rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, h0, dist_zero_right] at hq
      have hqV : q ∈ P '' (Metric.ball q₀.1 δ ×ˢ (Set.Ioo 0 δ ×ˢ (Set.univ : Set ℝ))) := by
        refine ⟨(q.1, (‖q.2‖, Complex.arg q.2)), ⟨hq.1, ⟨norm_pos_iff.mpr hq2, hq.2⟩,
          Set.mem_univ _⟩, ?_⟩
        rw [hP]
        exact Prod.ext rfl (Complex.norm_mul_exp_arg_mul_I q.2)
      have hc := hV.constant_of_mapsTo hTf.isDiscrete hG hGT hqV hv₀
      rw [← hc, div_mul_cancel₀ _ hq2]
  exact (contDiffAt_const.mul contDiffAt_snd).congr_of_eventuallyEq
    (Filter.eventually_of_mem (Metric.ball_mem_nhds q₀ hδ) heq)

/-- At a point over the common branch value, two moving power charts about the same branch value
have `n ≤ m` (and so, by symmetry, equal exponents).
Source: `le_of_pow_eq_pow_of_injOn` (citation not checked against the text). -/
theorem transition_pow_le {β : B → E} {π : X → B} {σ : X → OnePoint ℂ} {a : E → ℂ}
    {φ ψ : OpenPartialHomeomorph X (E × ℂ)} {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hφ : IsMovingPowerChart β π σ a n φ) (hψ : IsMovingPowerChart β π σ a m ψ)
    {q : E × ℂ} (hq : q ∈ (φ.symm.trans ψ).source) (h0 : q.2 = 0) : n ≤ m := by
  refine le_of_pow_eq_pow_of_injOn (φ.symm.trans ψ).open_source (F := fun q ↦ (ψ (φ.symm q)).2)
    hn hm (transition_pow_eq hφ hψ) (fun q₁ h₁ q₂ h₂ h1 h2 ↦ ?_) hq h0
  apply (φ.symm.trans ψ).injOn h₁ h₂
  rw [transition_apply hφ.1 hψ.1 h₁, transition_apply hφ.1 hψ.1 h₂, h1]
  exact congrArg _ h2

end BranchedFamilyChartsProofs

theorem branchedChartSet_power_transition_aux {β : B → E} {π : X → B} {σ : X → OnePoint ℂ}
    {C : B → Type} [∀ b, TopologicalSpace (C b)] [∀ b, ChartedSpace ℂ (C b)]
    [∀ b, IsManifold 𝓘(ℂ, ℂ) ω (C b)] {e : ∀ b, C b ≃ₜ {x // π x = b}} {r : ℕ}
    (f : ∀ b, C b → OnePoint ℂ) (hf : ∀ b, ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (f b))
    (hσf : ∀ b (x : C b), σ (e b x).val = f b x)
    (p : E → Fin r → ℂ) (hp : AnalyticOnNhd ℂ p (Set.range β)) :
    ∀ φ ψ : OpenPartialHomeomorph X (E × ℂ),
      (∃ j n, 0 < n ∧ IsMovingPowerChart β π σ (fun t ↦ p t j) n φ ∧
          φ.source ⊆ otherBranchFree β π σ p j) →
      (∃ k m, 0 < m ∧ IsMovingPowerChart β π σ (fun t ↦ p t k) m ψ ∧
          ψ.source ⊆ otherBranchFree β π σ p k) →
      ContDiffOn ℂ ω (φ.symm.trans ψ) (φ.symm.trans ψ).source := by
  rintro φ ψ ⟨j, n, hn, hφP, hφo⟩ ⟨k, m, hm, hψP, hψo⟩
  have hUo : IsOpen (φ.symm.trans ψ).source := (φ.symm.trans ψ).open_source
  have hmem : ∀ q ∈ (φ.symm.trans ψ).source, q ∈ φ.target ∧ φ.symm q ∈ ψ.source := by
    intro q hq
    rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source] at hq
    exact hq
  have hx : ∀ q ∈ (φ.symm.trans ψ).source, φ.symm q ∈ φ.source :=
    fun q hq ↦ φ.map_target (hmem q hq).1
  have hφq : ∀ q ∈ (φ.symm.trans ψ).source, φ (φ.symm q) = q :=
    fun q hq ↦ φ.right_inv (hmem q hq).1
  have ht : ∀ q ∈ (φ.symm.trans ψ).source, β (π (φ.symm q)) = q.1 := fun q hq ↦ by
    rw [← hφP.1 _ (hx q hq), hφq q hq]
  have hpj : ∀ q ∈ (φ.symm.trans ψ).source, ∀ j,
      ContDiffAt ℂ ω (fun q : E × ℂ ↦ p q.1 j) q := by
    intro q hq j
    have h1 : ContDiffAt ℂ ω p q.1 := (hp q.1 ⟨_, ht q hq⟩).contDiffAt
    exact (contDiffAt_pi.mp h1 j).comp q contDiffAt_fst
  have hwc : ContinuousOn (fun q ↦ (ψ (φ.symm q)).2) (φ.symm.trans ψ).source :=
    continuous_snd.comp_continuousOn (φ.symm.trans ψ).continuousOn
  have hσ : ∀ q ∈ (φ.symm.trans ψ).source,
      σ (φ.symm q) = ((p q.1 j + q.2 ^ n : ℂ) : OnePoint ℂ) := fun q hq ↦ by
    have h1 := hφP.2 _ (hx q hq)
    beta_reduce at h1
    rw [h1, ht q hq, hφq q hq]
  by_cases hkj : k = j
  · subst hkj
    have hFpow := BranchedFamilyChartsProofs.transition_pow_eq hφP hψP
    have hsrc' : (ψ.symm.trans φ).source = (φ.symm.trans ψ).target := by
      rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
        OpenPartialHomeomorph.trans_target, OpenPartialHomeomorph.symm_target]
    refine BranchedFamilyChartsProofs.transition_contDiffOn_of_snd hφP.1 hψP.1
      (F := fun q ↦ (ψ (φ.symm q)).2) (fun q hq ↦ ?_) fun _ _ ↦ rfl
    by_cases hq2 : q.2 = 0
    · have hle := BranchedFamilyChartsProofs.transition_pow_le hn hm hφP hψP hq hq2
      have hq' : (φ.symm.trans ψ) q ∈ (ψ.symm.trans φ).source := by
        rw [hsrc']
        exact (φ.symm.trans ψ).map_source hq
      have h0' : ((φ.symm.trans ψ) q).2 = 0 := by
        rw [OpenPartialHomeomorph.coe_trans, Function.comp_apply]
        have h1 := hFpow q hq
        rw [hq2, zero_pow hn.ne'] at h1
        exact (pow_eq_zero_iff hm.ne').mp h1
      have hge := BranchedFamilyChartsProofs.transition_pow_le hm hn hψP hφP hq' h0'
      obtain rfl : m = n := le_antisymm hge hle
      exact (BranchedFamilyChartsProofs.contDiffAt_of_pow_eq_pow hUo hm hwc hFpow hq
        hq2).contDiffWithinAt
    · have hU' : IsOpen ((φ.symm.trans ψ).source ∩ {q : E × ℂ | q.2 ≠ 0}) :=
        hUo.inter (isOpen_ne_fun continuous_snd continuous_const)
      have hcd := BranchedFamilyChartsProofs.contDiffOn_root _ hU' (fun q ↦ q.2 ^ n)
        (fun q ↦ (ψ (φ.symm q)).2) (contDiff_snd.pow n).contDiffOn
        (hwc.mono Set.inter_subset_left) m hm (fun q hq h0 ↦ ?_) fun q hq ↦ hFpow q hq.1
      · exact ((hcd q ⟨hq, hq2⟩).contDiffAt (hU'.mem_nhds ⟨hq, hq2⟩)).contDiffWithinAt
      · apply hq.2
        have h1 := hFpow q hq.1
        rw [show (ψ (φ.symm q)).2 = 0 from h0, zero_pow hm.ne'] at h1
        exact (pow_eq_zero_iff hn.ne').mp h1.symm
  · have hrel : ∀ q ∈ (φ.symm.trans ψ).source,
        (ψ (φ.symm q)).2 ^ m = p q.1 j - p q.1 k + q.2 ^ n ∧
          p q.1 j - p q.1 k + q.2 ^ n ≠ 0 := by
      intro q hq
      have h1 := hψP.2 _ (hmem q hq).2
      beta_reduce at h1
      rw [hσ q hq, ht q hq] at h1
      have h2 := OnePoint.coe_injective h1
      have h3 : σ (φ.symm q) ≠ ((p (β (π (φ.symm q))) k : ℂ) : OnePoint ℂ) :=
        hφo (hx q hq) k hkj
      rw [hσ q hq, ht q hq] at h3
      refine ⟨by linear_combination -h2, fun h0 ↦ h3 ?_⟩
      congr 1
      linear_combination h0
    refine BranchedFamilyChartsProofs.transition_contDiffOn_of_snd hφP.1 hψP.1
      (BranchedFamilyChartsProofs.contDiffOn_root _ hUo
        (fun q ↦ p q.1 j - p q.1 k + q.2 ^ n) _
        (fun q hq ↦ (((hpj q hq j).sub (hpj q hq k)).add
          (contDiffAt_snd.pow n)).contDiffWithinAt) hwc m hm (fun q hq h0 ↦ ?_)
        fun q hq ↦ (hrel q hq).1) fun _ _ ↦ rfl
    apply (hrel q hq).2
    rw [← (hrel q hq).1]
    exact (congrArg (· ^ m) h0).trans (zero_pow hm.ne')

theorem branchedChartSet_fibreCoord_aux {β : B → E} {π : X → B} {σ : X → OnePoint ℂ}
    {C : B → Type} [∀ b, TopologicalSpace (C b)] [∀ b, ChartedSpace ℂ (C b)]
    [∀ b, IsManifold 𝓘(ℂ, ℂ) ω (C b)] {e : ∀ b, C b ≃ₜ {x // π x = b}} {r : ℕ}
    (f : ∀ b, C b → OnePoint ℂ) (hf : ∀ b, ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (f b))
    (hσf : ∀ b (x : C b), σ (e b x).val = f b x)
    (p : E → Fin r → ℂ) (hp : AnalyticOnNhd ℂ p (Set.range β)) :
    ∀ φ ∈ branchedChartSet β π σ p, ∀ b, ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω
      (fun x : C b ↦ (φ (e b x).val).2) {x | (e b x).val ∈ φ.source} := by
  intro φ hφ b
  have hcont : Continuous fun x : C b ↦ (e b x).val := continuous_subtype_val.comp (e b).continuous
  have hO : IsOpen {x : C b | (e b x).val ∈ φ.source} := φ.open_source.preimage hcont
  have hw : ContinuousOn (fun x : C b ↦ (φ (e b x).val).2) {x | (e b x).val ∈ φ.source} :=
    continuous_snd.comp_continuousOn (φ.continuousOn.comp hcont.continuousOn fun _ hx ↦ hx)
  have h0 : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (b4cov_chart0 ∘ f b) (f b ⁻¹' b4cov_chart0.source) := by
    have h := (contMDiffOn_chart (I := 𝓘(ℂ, ℂ)) (n := ω) (x := ((0 : ℂ) : OnePoint ℂ))).comp
      (hf b).contMDiffOn (Set.Subset.refl _)
    rwa [b4cov_chartAt_coe] at h
  have hI : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (b4cov_chartInf ∘ f b)
      (f b ⁻¹' b4cov_chartInf.source) := by
    have h := (contMDiffOn_chart (I := 𝓘(ℂ, ℂ)) (n := ω)
      (x := (OnePoint.infty : OnePoint ℂ))).comp (hf b).contMDiffOn (Set.Subset.refl _)
    rwa [b4cov_chartAt_infty] at h
  rcases hφ with ⟨⟨-, hσ⟩ | ⟨-, hσ⟩, -⟩ | ⟨j, n, hn, ⟨-, hσ⟩, -⟩
  · refine (h0.mono fun x hx ↦ ?_).congr fun x hx ↦ ?_
    · show f b x ∈ b4cov_chart0.source
      rw [← hσf b x, hσ _ hx, b4cov_chart0_source]
      exact Set.mem_range_self _
    · show (φ (e b x).val).2 = b4cov_chart0 (f b x)
      rw [← hσf b x, hσ _ hx, b4cov_chart0_coe]
  · refine (hI.mono fun x hx ↦ ?_).congr fun x hx ↦ ?_
    · show f b x ∈ b4cov_chartInf.source
      rw [← hσf b x, hσ _ hx, b4cov_chartInf_source, Set.mem_setOf_eq,
        b4cov_sphInv_involutive _]
      exact OnePoint.coe_ne_infty _
    · show (φ (e b x).val).2 = b4cov_chartInf (f b x)
      rw [← hσf b x, hσ _ hx, b4cov_chartInf_apply, b4cov_sphInv_involutive _, b4cov_chart0_coe]
  · beta_reduce at hσ
    have hsub : {x : C b | (e b x).val ∈ φ.source} ⊆ f b ⁻¹' b4cov_chart0.source := by
      intro x hx
      rw [Set.mem_preimage, ← hσf b x, hσ _ hx, b4cov_chart0_source]
      exact Set.mem_range_self _
    have hsm : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun x ↦ b4cov_chart0 (f b x) - p (β b) j)
        {x : C b | (e b x).val ∈ φ.source} :=
      ((contDiff_id.sub (contDiff_const (c := p (β b) j))).contMDiff).comp_contMDiffOn
        (h0.mono hsub)
    refine HodgeLean.Foundations.Library.Families.HolomorphicCurveFamily.root_contMDiffOn_of_pow_eq
      hO hsm hw hn fun x hx ↦ ?_
    rw [← hσf b x, hσ _ hx, b4cov_chart0_coe, (e b x).property]
    ring

theorem branchedChartSet_fibredCharts_aux {β : B → E} {π : X → B} {σ : X → OnePoint ℂ}
    {C : B → Type} [∀ b, TopologicalSpace (C b)] [∀ b, ChartedSpace ℂ (C b)]
    [∀ b, IsManifold 𝓘(ℂ, ℂ) ω (C b)] {e : ∀ b, C b ≃ₜ {x // π x = b}} {r : ℕ}
    (f : ∀ b, C b → OnePoint ℂ) (hf : ∀ b, ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (f b))
    (hσf : ∀ b (x : C b), σ (e b x).val = f b x)
    (p : E → Fin r → ℂ) (hp : AnalyticOnNhd ℂ p (Set.range β)) :
    (∀ φ ∈ branchedChartSet β π σ p, ∀ y ∈ φ.source, (φ y).1 = β (π y)) ∧
      (∀ φ ∈ branchedChartSet β π σ p, ∀ ψ ∈ branchedChartSet β π σ p,
        ContDiffOn ℂ ω (φ.symm.trans ψ) (φ.symm.trans ψ).source) ∧
      ∀ φ ∈ branchedChartSet β π σ p, ∀ b, ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω
        (fun x : C b ↦ (φ (e b x).val).2) {x | (e b x).val ∈ φ.source} := by
  refine ⟨fun φ hφ y hy ↦ ?_, fun φ hφ ψ hψ ↦ ?_, branchedChartSet_fibreCoord_aux f hf hσf p hp⟩
  · rcases hφ with ⟨h | h, -⟩ | ⟨j, n, -, h, -⟩
    · exact h.1 y hy
    · exact h.1 y hy
    · exact h.1 y hy
  · rcases hφ with hφs | hφp
    · exact branchedChartSet_sheet_transition_aux f hf hσf p hp φ (Or.inl hφs) ψ hψ (Or.inl hφs)
    · rcases hψ with hψs | hψp
      · exact branchedChartSet_sheet_transition_aux f hf hσf p hp φ (Or.inr hφp) ψ (Or.inl hψs)
          (Or.inr hψs)
      · exact branchedChartSet_power_transition_aux f hf hσf p hp φ ψ hφp hψp

end HodgeLean.Foundations.Program.BranchedFamilyCharts
