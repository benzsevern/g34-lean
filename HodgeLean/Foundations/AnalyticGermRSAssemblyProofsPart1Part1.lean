module

public import HodgeLean.Foundations.AnalyticGermRSAssemblyDefs
public import HodgeLean.Foundations.AnalyticGermLyingOver
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Topology.DerivedSet
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Topology.Covering.Basic
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Analysis.Complex.CoveringMap
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Algebra.Module.Submodule.Union

@[expose] public section


/-! # Homogeneous cone projection and vertex extension

Implication from punctured homogeneous analytic cone data to a finite pure
cover of the cone, from a pure cone to a surjective finite proper whole-cone
projection, and from such a projection to vertex analyticity, glued over the
finite cover. The six confinement and sheet interfaces and the attained
dimension projection are preserved.
-/

noncomputable section
open Set Filter Topology Polynomial
open HodgeLean.Foundations.AnalyticDivisorAlgebraic6
open scoped NNReal ENNReal MeasureTheory
namespace HodgeLean.Foundations

theorem adim9_closed_insert_zero_of_closed_punctured {N : Type*}
    [NormedAddCommGroup N] (C : Set N)
    (hclosed : IsClosed {z : {z : N // z ≠ 0} | z.val ∈ C}) :
    IsClosed (insert 0 C) := by
  rw [isClosed_iff_clusterPt]
  intro x hx
  by_cases hx0 : x = 0
  · exact hx0 ▸ mem_insert 0 C
  · have hopen : IsOpen {z : N | z ≠ 0} := isOpen_ne
    have hsubopen : IsOpen
        ({z : {z : N // z ≠ 0} | z.val ∉ C}) := hclosed.isOpen_compl
    by_contra hxC
    have hxnot : x ∉ insert 0 C := by simpa [hx0] using hxC
    have hxsub : (⟨x, hx0⟩ : {z : N // z ≠ 0}) ∈
        {z : {z : N // z ≠ 0} | z.val ∉ C} := by simpa [hx0] using hxnot
    obtain ⟨V, hVo, hV⟩ := isOpen_induced_iff.mp hsubopen
    have hxV : x ∈ V := by
      have : (⟨x, hx0⟩ : {z : N // z ≠ 0}) ∈ Subtype.val ⁻¹' V := by
        rw [hV]
        exact hxsub
      exact this
    have hVn : V ∩ {z : N | z ≠ 0} ∈ nhds x :=
      (hVo.inter hopen).mem_nhds ⟨hxV, hx0⟩
    have hfreq := hx.frequently hVn
    obtain ⟨y, hyins, hyV, hy0⟩ := Filter.frequently_principal.mp hfreq
    have hySub : (⟨y, hy0⟩ : {z : N // z ≠ 0}) ∈
        {z : {z : N // z ≠ 0} | z.val ∉ C} := by
      rw [← hV]
      exact hyV
    rcases hyins with (rfl | hyC)
    · exact hy0 rfl
    · exact hySub hyC

private theorem adim9_local_insert_zero_away (n : ℕ) (C : Set (Fin n → ℂ))
    (hloc : ∀ x ∈ C, ∃ U : Set (Fin n → ℂ), IsOpen U ∧ x ∈ U ∧
      U ⊆ {z | z ≠ 0} ∧ ∃ (m : ℕ) (f : Fin m → (Fin n → ℂ) → ℂ),
        (∀ j, AnalyticOnNhd ℂ (f j) U) ∧
        ∀ z ∈ U, (z ∈ C ↔ ∀ j, f j z = 0))
    (x : Fin n → ℂ) (hx : x ∈ insert 0 C) (hx0 : x ≠ 0) :
    ∃ U : Set (Fin n → ℂ), IsOpen U ∧ chartAt (Fin n → ℂ) x x ∈ U ∧
      U ⊆ (chartAt (Fin n → ℂ) x).target ∧
      ∃ (m : ℕ) (f : Fin m → (Fin n → ℂ) → ℂ),
        (∀ j, AnalyticOnNhd ℂ (f j) U) ∧
        ∀ z ∈ U, ((chartAt (Fin n → ℂ) x).symm z ∈ insert 0 C ↔
          ∀ j, f j z = 0) := by
  have hxC : x ∈ C := by rcases hx with (rfl | hxC) <;> simp_all
  obtain ⟨U, hUo, hxU, hUnz, m, f, hf, hCf⟩ := hloc x hxC
  refine ⟨U, hUo, ?_, ?_, m, f, hf, ?_⟩
  · simpa only [chartAt_self_eq, OpenPartialHomeomorph.refl_apply, id_eq] using hxU
  · simp only [chartAt_self_eq, OpenPartialHomeomorph.refl_target, subset_univ]
  · intro z hz
    simp only [chartAt_self_eq, OpenPartialHomeomorph.refl_symm,
      OpenPartialHomeomorph.refl_apply, id_eq]
    rw [mem_insert_iff, or_iff_right (hUnz hz), hCf z hz]

theorem adim9_closed_analytic_of_vertex_equations (n : ℕ)
    (C : Set (Fin n → ℂ))
    (hclosed : IsClosed {z : {z : Fin n → ℂ // z ≠ 0} | z.val ∈ C})
    (hloc : ∀ x ∈ C, ∃ U : Set (Fin n → ℂ), IsOpen U ∧ x ∈ U ∧
      U ⊆ {z | z ≠ 0} ∧ ∃ (m : ℕ) (f : Fin m → (Fin n → ℂ) → ℂ),
        (∀ j, AnalyticOnNhd ℂ (f j) U) ∧
        ∀ z ∈ U, (z ∈ C ↔ ∀ j, f j z = 0))
    (hvertex : ∃ U : Set (Fin n → ℂ), IsOpen U ∧
      chartAt (Fin n → ℂ) (0 : Fin n → ℂ) 0 ∈ U ∧
      U ⊆ (chartAt (Fin n → ℂ) (0 : Fin n → ℂ)).target ∧
      ∃ (m : ℕ) (f : Fin m → (Fin n → ℂ) → ℂ),
        (∀ j, AnalyticOnNhd ℂ (f j) U) ∧
        ∀ z ∈ U, ((chartAt (Fin n → ℂ) (0 : Fin n → ℂ)).symm z ∈ insert 0 C ↔
          ∀ j, f j z = 0)) :
    IsClosedAnalytic (Fin n → ℂ) (insert 0 C) := by
  refine ⟨adim9_closed_insert_zero_of_closed_punctured C hclosed, ?_⟩
  intro x hx
  by_cases hx0 : x = 0
  · simpa only [hx0] using hvertex
  · exact adim9_local_insert_zero_away n C hloc x hx hx0

private theorem adim9_eqOn_of_analytic_mapsTo_max
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (U : Set E) (K : Set E) (f : E → ℂ) (c : E)
    (hU : IsOpen U) (hconn : IsPreconnected U) (hc : c ∈ U)
    (hf : AnalyticOnNhd ℂ f U) (hUK : U ⊆ K)
    (hmax : ∀ z ∈ K, ‖f z‖ ≤ ‖f c‖) :
    Set.EqOn f (Function.const E (f c)) U := by
  apply Complex.eqOn_of_isPreconnected_of_isMaxOn_norm hconn hU hf.differentiableOn hc
  intro z hz
  exact hmax z (hUK hz)

private theorem adim9_exists_linear_norm_max {n : ℕ} {K : Set (Fin n → ℂ)}
    (hK : IsCompact K) (hne : K.Nonempty) (ℓ : (Fin n → ℂ) →L[ℂ] ℂ) :
    ∃ x ∈ K, ∀ z ∈ K, ‖ℓ z‖ ≤ ‖ℓ x‖ := by
  obtain ⟨x, hx, hmax⟩ := hK.exists_isMaxOn hne ℓ.continuous.continuousOn.norm
  exact ⟨x, hx, fun z hz ↦ hmax hz⟩

/-- A Euclidean norm maximizer forces every analytic disc through it in the compact
set to be constant. The point is chosen before any local projection. -/
private theorem adim9_exists_disc_rigid_point {n : ℕ} {K : Set (Fin n → ℂ)}
    (hK : IsCompact K) (hne : K.Nonempty) :
    ∃ x ∈ K, ∀ (U : Set ℂ) (c : ℂ) (g : ℂ → (Fin n → ℂ)),
      IsOpen U → IsPreconnected U → c ∈ U → AnalyticOnNhd ℂ g U →
      MapsTo g U K → g c = x → EqOn g (Function.const ℂ x) U := by
  let e := (EuclideanSpace.equiv (Fin n) ℂ).symm
  obtain ⟨x, hx, hmax⟩ := hK.exists_isMaxOn hne e.continuous.continuousOn.norm
  refine ⟨x, hx, ?_⟩
  intro U c g hU hconn hc hg hmaps hgc
  have hd : DifferentiableOn ℂ (fun t ↦ e (g t)) U :=
    e.differentiable.comp_differentiableOn hg.differentiableOn
  have hm : IsMaxOn (norm ∘ (fun t ↦ e (g t))) U c := by
    intro t ht
    change ‖e (g t)‖ ≤ ‖e (g c)‖
    rw [hgc]
    exact hmax (hmaps ht)
  have heq := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm hconn hU hd hc hm
  intro t ht
  apply e.injective
  simpa only [Function.const_apply, hgc] using heq ht

/-- A nonconstant analytic disc cannot pass through an isolated point of its
containing set, including away from its chosen central parameter. -/
private theorem adim9_disc_mapsTo_derivedSet {n : ℕ} {K : Set (Fin n → ℂ)}
    {U : Set ℂ} {g : ℂ → (Fin n → ℂ)}
    (hU : IsOpen U) (hconn : IsPreconnected U) (hg : AnalyticOnNhd ℂ g U)
    (hmaps : MapsTo g U K)
    (hne : ∃ a ∈ U, ∃ b ∈ U, g a ≠ g b) :
    MapsTo g U (derivedSet K) := by
  intro t ht
  by_contra hacc
  have he : ∀ᶠ y in 𝓝 (g t), y ∈ K → y = g t := by
    have h := not_frequently.mp (mt accPt_iff_frequently.mpr hacc)
    filter_upwards [h] with y hy hyK
    by_contra hne
    exact hy ⟨hne, hyK⟩
  have hc := (hg t ht).continuousAt
  have heq : g =ᶠ[𝓝 t] Function.const ℂ (g t) := by
    filter_upwards [hc.eventually he, hU.mem_nhds ht] with z hz hzU
    exact hz (hmaps hzU)
  have hall := hg.eqOn_of_preconnected_of_eventuallyEq
    analyticOnNhd_const hconn ht heq
  obtain ⟨a, ha, b, hb, hab⟩ := hne
  exact hab ((hall ha).trans (hall hb).symm)

namespace AnalyticGermRSAssemblyProofsPart1Part1

/-- The compact analytic-set argument reduces to constructing a nonconstant
analytic disc at each accumulation point. No local equations are assumed here. -/
theorem adim9_finite_of_discs_at_accumulation_points
    {n : ℕ} {K : Set (Fin n → ℂ)} (hK : IsCompact K)
    (hdisc : ∀ x ∈ K, AccPt x (𝓟 K) →
      ∃ (U : Set ℂ) (c : ℂ) (g : ℂ → (Fin n → ℂ)),
        IsOpen U ∧ IsPreconnected U ∧ c ∈ U ∧ AnalyticOnNhd ℂ g U ∧
        MapsTo g U K ∧ g c = x ∧ ∃ a ∈ U, ∃ b ∈ U, g a ≠ g b) :
    K.Finite := by
  by_contra hinf
  obtain ⟨x, _, hx⟩ := (show K.Infinite from hinf).exists_accPt_of_subset_isCompact hK Subset.rfl
  have hsub : derivedSet K ⊆ K := (isClosed_iff_derivedSet_subset K).mp hK.isClosed
  have hcompact : IsCompact (derivedSet K) :=
    hK.of_isClosed_subset (isClosed_derivedSet K) hsub
  obtain ⟨y, hy, hrigid⟩ := adim9_exists_disc_rigid_point hcompact ⟨x, hx⟩
  obtain ⟨U, c, g, hU, hconn, hc, hg, hmaps, hgc, hne⟩ := hdisc y (hsub hy) hy
  have hmaps' := adim9_disc_mapsTo_derivedSet hU hconn hg hmaps hne
  have heq := hrigid U c g hU hconn hc hg hmaps' hgc
  obtain ⟨a, ha, b, hb, hab⟩ := hne
  exact hab ((heq ha).trans (heq hb).symm)

end AnalyticGermRSAssemblyProofsPart1Part1

/-- A punctured analytic sheet with image in a compact set extends analytically,
and closedness keeps the extension inside that set. -/

private theorem adim9_extend_compact_sheet {n : ℕ} {K : Set (Fin n → ℂ)}
    (hK : IsCompact K) {U : Set ℂ} (hU : IsOpen U) (h0 : (0 : ℂ) ∈ U)
    (g : ℂ → (Fin n → ℂ)) (hg : AnalyticOnNhd ℂ g (U \ {0}))
    (hmaps : MapsTo g (U \ {0}) K) :
    ∃ G : ℂ → (Fin n → ℂ), AnalyticOnNhd ℂ G U ∧ MapsTo G U K ∧
      EqOn G g (U \ {0}) := by
  classical
  obtain ⟨C, hC⟩ := hK.isBounded.exists_norm_le
  have hb : BddAbove ((norm ∘ g) '' (U \ {0})) := by
    refine ⟨C, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    exact hC _ (hmaps ht)
  let G := Function.update g 0 (limUnder (𝓝[≠] 0) g)
  have hd : DifferentiableOn ℂ G U :=
    Complex.differentiableOn_update_limUnder_of_bddAbove
      (hU.mem_nhds h0) hg.differentiableOn hb
  have hG : AnalyticOnNhd ℂ G U :=
    (Complex.analyticOnNhd_iff_differentiableOn hU).mpr hd
  have heq : EqOn G g (U \ {0}) := by
    intro t ht
    exact Function.update_of_ne ht.2 _ _
  have hpunct : ∀ᶠ t in 𝓝[≠] (0 : ℂ), t ∈ U \ {0} := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hU.mem_nhds h0),
      self_mem_nhdsWithin] with t ht hne
    exact ⟨ht, hne⟩
  refine ⟨G, hG, ?_, heq⟩
  intro t ht
  by_cases ht0 : t = 0
  · subst t
    apply hK.isClosed.mem_of_tendsto (b := 𝓝[≠] (0 : ℂ))
      ((hG 0 h0).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds)
    filter_upwards [hpunct] with t ht
    rw [heq ht]
    exact hmaps ht
  · rw [heq ⟨ht, ht0⟩]
    exact hmaps ⟨ht, ht0⟩

/-- A nonzero analytic discriminant germ vanishing at the origin admits a line
on which its only sufficiently nearby zero is the origin. -/
private theorem adim9_line_avoids_discriminant {n : ℕ}
    {U : Set (Fin n → ℂ)} (hU : IsOpen U) (h0 : (0 : Fin n → ℂ) ∈ U)
    (Δ : (Fin n → ℂ) → ℂ) (hΔ : AnalyticOnNhd ℂ Δ U) (hΔ0 : Δ 0 = 0)
    (hne : ¬ (Δ =ᶠ[𝓝 0] fun _ ↦ 0)) :
    ∃ v : Fin n → ℂ, v ≠ 0 ∧ ∀ᶠ t in 𝓝[≠] (0 : ℂ), Δ (t • v) ≠ 0 := by
  obtain ⟨R, hR, hball⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds h0)
  have hfreq : ∃ᶠ z in 𝓝 (0 : Fin n → ℂ), Δ z ≠ 0 := not_eventually.mp hne
  obtain ⟨v, hv, hvB⟩ := (hfreq.and_eventually (Metric.ball_mem_nhds _ hR)).exists
  have hv0 : v ≠ 0 := by
    rintro rfl
    exact hv hΔ0
  let L : ℂ →L[ℂ] (Fin n → ℂ) := (ContinuousLinearMap.id ℂ ℂ).smulRight v
  let D : Set ℂ := L ⁻¹' Metric.ball 0 R
  have hD0 : (0 : ℂ) ∈ D := by
    change L 0 ∈ Metric.ball 0 R
    simpa only [map_zero, Metric.mem_ball, dist_self] using hR
  have hD1 : (1 : ℂ) ∈ D := by
    simpa [D, L] using hvB
  have hconn : IsPreconnected D :=
    ((convex_ball (0 : Fin n → ℂ) R).linear_preimage
      (L.restrictScalars ℝ).toLinearMap).isPreconnected
  have han : AnalyticOnNhd ℂ (fun t ↦ Δ (L t)) D := by
    intro t ht
    exact (hΔ (L t) (hball ht)).comp (L.analyticAt t)
  refine ⟨v, hv0, ?_⟩
  change ∀ᶠ t in 𝓝[≠] (0 : ℂ), Δ (L t) ≠ 0
  apply not_frequently.mp
  intro hf
  have heq := han.eqOn_zero_of_preconnected_of_frequently_eq_zero hconn hD0 hf
  have h := heq hD1
  apply hv
  simpa [L] using h

/-- A sheet over a nonconstant power parametrization extends through the unique
central fibre point and remains nonconstant after extension. -/
private theorem adim9_extend_power_sheet {n d : ℕ} {K : Set (Fin n → ℂ)}
    (hK : IsCompact K) {U : Set ℂ} (hU : IsOpen U) (h0 : (0 : ℂ) ∈ U)
    (π : (Fin n → ℂ) →L[ℂ] (Fin d → ℂ)) (x : Fin n → ℂ)
    (hcentral : ∀ z ∈ K, π z = 0 → z = x)
    (m : ℕ) (hm : 0 < m) (e : Fin d → ℂ) (he : e ≠ 0)
    (g : ℂ → (Fin n → ℂ)) (hg : AnalyticOnNhd ℂ g (U \ {0}))
    (hmaps : MapsTo g (U \ {0}) K)
    (hproj : ∀ t ∈ U \ {0}, π (g t) = t ^ m • e) :
    ∃ G : ℂ → (Fin n → ℂ), AnalyticOnNhd ℂ G U ∧ MapsTo G U K ∧
      EqOn G g (U \ {0}) ∧ G 0 = x ∧ ∃ a ∈ U, ∃ b ∈ U, G a ≠ G b := by
  obtain ⟨G, hG, hGK, hagree⟩ := adim9_extend_compact_sheet hK hU h0 g hg hmaps
  have hpunct : ∀ᶠ t in 𝓝[≠] (0 : ℂ), t ∈ U \ {0} := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hU.mem_nhds h0),
      self_mem_nhdsWithin] with t ht hne
    exact ⟨ht, hne⟩
  have hp : ∀ t ∈ U \ {0}, π (G t) = t ^ m • e := by
    intro t ht
    rw [hagree ht]
    exact hproj t ht
  have hevent : (fun t ↦ π (G t)) =ᶠ[𝓝[≠] (0 : ℂ)] fun t ↦ t ^ m • e :=
    hpunct.mono fun t ht ↦ hp t ht
  have ht₁ : Tendsto (fun t ↦ π (G t)) (𝓝[≠] (0 : ℂ)) (𝓝 (π (G 0))) :=
    (π.continuous.continuousAt.comp (hG 0 h0).continuousAt).tendsto.mono_left
      nhdsWithin_le_nhds
  have ht₂ : Tendsto (fun t : ℂ ↦ t ^ m • e) (𝓝[≠] 0) (𝓝 0) := by
    have hc : Continuous (fun t : ℂ ↦ t ^ m • e) := by fun_prop
    simpa only [zero_pow (Nat.ne_of_gt hm), zero_smul] using
      (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := ({0} : Set ℂ)ᶜ))
  have hπ0 : π (G 0) = 0 := tendsto_nhds_unique ht₁ (ht₂.congr' hevent.symm)
  refine ⟨G, hG, hGK, hagree, hcentral _ (hGK h0) hπ0, ?_⟩
  obtain ⟨t, ht⟩ := hpunct.exists
  refine ⟨t, ht.1, 0, h0, ?_⟩
  intro heq
  have hpow : t ^ m • e = 0 := by rw [← hp t ht, heq, hπ0]
  exact (smul_ne_zero (pow_ne_zero m ht.2) he) hpow

/-- At an accumulation point every minimal component of the set germ has
positive dimension: a maximal minimal prime would force all coordinates to vanish. -/
private theorem adim9_positive_dimension_at_accumulation {n : ℕ}
    (K : Set (Fin n → ℂ)) (x : Fin n → ℂ) (hx : AccPt x (𝓟 K))
    (P : Ideal (AnalyticGerm n))
    (hP : P ∈ (adim2_ideal n (adim2_germ n K x)).minimalPrimes) :
    (1 : WithBot ℕ∞) ≤ ringKrullDim (AnalyticGerm n ⧸ P) := by
  let I := adim2_ideal n (adim2_germ n K x)
  let : IsLocalRing (AnalyticGerm n) := by
    apply IsLocalRing.of_isUnit_or_isUnit_of_isUnit_add
    intro a b hab
    rw [analyticGerm_isUnit_iff] at hab
    simp only [map_add] at hab
    by_cases ha : analyticGermValue n a = 0
    · right
      rw [analyticGerm_isUnit_iff]
      simpa [ha] using hab
    · left
      rwa [analyticGerm_isUnit_iff]
  apply le_of_not_gt
  intro hdim
  let : P.IsPrime := hP.isPrime
  have hPm : P.IsMaximal := by
    apply (Ideal.Quotient.maximal_ideal_iff_isField_quotient P).mpr
    let : Ring.KrullDimLE 0 (AnalyticGerm n ⧸ P) := Ring.krullDimLE_iff.mpr <|
      le_of_not_gt (fun hpos ↦
        not_lt_of_ge ((WithBot.one_le_iff_pos _).mpr hpos) hdim)
    exact Ring.KrullDimLE.isField_of_isDomain
  have hPeq : P = IsLocalRing.maximalIdeal (AnalyticGerm n) :=
    IsLocalRing.eq_maximalIdeal hPm
  have hIP : I = P := by
    have hunique : ∀ Q ∈ I.minimalPrimes, Q = P := by
      intro Q hQ
      have hQP : Q ≤ P := hPeq.symm ▸ IsLocalRing.le_maximalIdeal hQ.isPrime.ne_top
      exact hQP.antisymm (hP.2 hQ.1 hQP)
    have hrad : I.radical = I := adim2_radical n (adim2_germ n K x)
    rw [← hrad, ← Ideal.sInf_minimalPrimes]
    apply le_antisymm (sInf_le hP)
    exact le_sInf fun Q hQ ↦ (hunique Q hQ).ge
  have hmax : (analyticGermMaximalIdeal n).IsMaximal := by
    apply RingHom.ker_isMaximal_of_surjective
    intro c
    exact ⟨⟨Germ.ofFun (fun _ ↦ c), fun _ ↦ c, analyticAt_const, rfl⟩, rfl⟩
  have hPval : P = analyticGermMaximalIdeal n :=
    hPeq.trans (IsLocalRing.eq_maximalIdeal hmax).symm
  have hcoords : ∀ i : Fin n, ∀ᶠ z in 𝓝 (0 : Fin n → ℂ),
      x + z ∈ K → z i = 0 := by
    intro i
    let c : AnalyticGerm n := ⟨Germ.ofFun (fun z : Fin n → ℂ ↦ z i),
      (fun z : Fin n → ℂ ↦ z i),
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) i).analyticAt 0, rfl⟩
    have hc : c ∈ I := by
      rw [hIP, hPval]
      rfl
    exact hc
  have he : ∀ᶠ z in 𝓝 (0 : Fin n → ℂ), x + z ∈ K → z = 0 := by
    filter_upwards [Filter.eventually_all.mpr hcoords] with z hz hzK
    ext i
    exact hz i hzK
  have ht : Tendsto (fun z : Fin n → ℂ ↦ z - x) (𝓝 x) (𝓝 0) := by
    have hc : Continuous (fun z : Fin n → ℂ ↦ z - x) := by fun_prop
    simpa only [sub_self] using hc.tendsto x
  obtain ⟨z, ⟨hzx, hzK⟩, hz⟩ :=
    ((accPt_iff_frequently.mp hx).and_eventually (ht.eventually he)).exists
  have hztrans : x + (z - x) = z := by abel
  exact hzx (sub_eq_zero.mp (hz (hztrans.symm ▸ hzK)))

/-- A continuous selection among finitely many continuous branches agrees locally
with its branch at the anchor, when those branch values are distinct. -/
private theorem adim9_selection_eventually_eq
    {X E ι : Type*} [TopologicalSpace X] [TopologicalSpace E] [T2Space E]
    [Finite ι] {x : X} (r : ι → X → E) (g : X → E)
    (hr : ∀ i, ContinuousAt (r i) x) (hg : ContinuousAt g x)
    (hinj : Function.Injective (fun i ↦ r i x))
    (hsel : ∀ᶠ y in 𝓝 x, ∃ i, g y = r i y)
    (i : ι) (hi : g x = r i x) : g =ᶠ[𝓝 x] r i := by
  have hsep : ∀ j, ∀ᶠ y in 𝓝 x, j ≠ i → g y ≠ r j y := by
    intro j
    by_cases hji : j = i
    · exact Filter.Eventually.of_forall fun _ h ↦ (h hji).elim
    · have hne : g x ≠ r j x := by
        rw [hi]
        exact fun h ↦ hji (hinj h).symm
      exact ((hg.ne_iff_eventually_ne (hr j)).mp hne).mono fun _ h _ ↦ h
  filter_upwards [Filter.eventually_all.mpr hsep, hsel] with y hy hys
  obtain ⟨j, hj⟩ := hys
  have hji : j = i := by
    by_contra h
    exact hy j h hj
  simpa only [hji] using hj


/-- Continuous lifts of analytic base maps through distinct local analytic sheets
are analytic, without making a global choice of sheet labels. -/
private theorem adim9_analytic_lift_of_local_sheets {n k : ℕ}
    {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    {D : Set B} (s : B → Finset (Fin n → ℂ))
    (hsheets : ∀ x ∈ D, ∃ (W : Set B)
      (r : Fin k → B → (Fin n → ℂ)),
      IsOpen W ∧ x ∈ W ∧ (∀ j, AnalyticOnNhd ℂ (r j) W) ∧
      ∀ y ∈ W, Function.Injective (fun j ↦ r j y) ∧
        ∀ z, z ∈ s y ↔ ∃ j, r j y = z)
    {U : Set ℂ} (hU : IsOpen U) (b : ℂ → B)
    (hb : AnalyticOnNhd ℂ b U) (hbD : MapsTo b U D)
    (g : ℂ → (Fin n → ℂ)) (hg : ContinuousOn g U)
    (hmem : ∀ t ∈ U, g t ∈ s (b t)) : AnalyticOnNhd ℂ g U := by
  intro t ht
  obtain ⟨W, r, hW, hbtW, hr, hs⟩ := hsheets (b t) (hbD ht)
  obtain ⟨i, hi⟩ := (hs (b t) hbtW).2 (g t) |>.mp (hmem t ht)
  have hnear : ∀ᶠ u in 𝓝 t, u ∈ U ∧ b u ∈ W :=
    Filter.Eventually.and (hU.mem_nhds ht)
      ((hb t ht).continuousAt.eventually (hW.mem_nhds hbtW))
  have heq : g =ᶠ[𝓝 t] fun u ↦ r i (b u) := by
    apply adim9_selection_eventually_eq (fun j u ↦ r j (b u)) g
      (fun j ↦ ((hr j (b t) hbtW).comp (hb t ht)).continuousAt)
      ((hg t ht).continuousAt (hU.mem_nhds ht)) (hs (b t) hbtW).1
      (hnear.mono fun u hu ↦ ?_) i hi.symm
    obtain ⟨j, hj⟩ := (hs (b u) hu.2).2 (g u) |>.mp (hmem u hu.1)
    exact ⟨j, hj.symm⟩
  exact ((hr i (b t) hbtW).comp (hb t ht)).congr heq.symm


/-- Finitely many distinct continuous local sheets give an actual covering map
of their incidence space. -/
private theorem adim9_covering_of_local_sheets
    {X E : Type*} [TopologicalSpace X] [TopologicalSpace E] [T2Space E]
    {k : ℕ} (s : X → Set E)
    (hsheets : ∀ x, ∃ W : Set X, IsOpen W ∧ x ∈ W ∧
      ∃ r : Fin k → W → E, (∀ i, Continuous (r i)) ∧
        ∀ y : W, Function.Injective (fun i ↦ r i y) ∧
          ∀ z, z ∈ s y ↔ ∃ i, r i y = z) :
    IsCoveringMap (fun p : {p : X × E // p.2 ∈ s p.1} ↦ p.val.1) := by
  classical
  let Z := {p : X × E // p.2 ∈ s p.1}
  let p : Z → X := fun z ↦ z.val.1
  have hp : Continuous p := continuous_fst.comp continuous_subtype_val
  intro x
  obtain ⟨W, hW, hx, r, hr, hs⟩ := hsheets x
  let b : p ⁻¹' W → W := fun z ↦ ⟨p z.val, z.property⟩
  let v : p ⁻¹' W → E := fun z ↦ z.val.val.2
  have hb : Continuous b := (hp.comp continuous_subtype_val).subtype_mk _
  have hv : Continuous v := continuous_snd.comp
    (continuous_subtype_val.comp continuous_subtype_val)
  have hsel : ∀ z : p ⁻¹' W, ∃ i, r i (b z) = v z :=
    fun z ↦ (hs (b z)).2 (v z) |>.mp z.val.property
  let label : p ⁻¹' W → Fin k := fun z ↦ (hsel z).choose
  have hlabel : ∀ z, r (label z) (b z) = v z := fun z ↦ (hsel z).choose_spec
  have hlcont : Continuous label := by
    rw [continuous_iff_continuousAt]
    intro z
    have heq := adim9_selection_eventually_eq (fun i y ↦ r i (b y)) v
      (fun i ↦ ((hr i).comp hb).continuousAt) hv.continuousAt
      (hs (b z)).1 (Filter.Eventually.of_forall fun y ↦
        ⟨label y, (hlabel y).symm⟩) (label z) (hlabel z).symm
    have hloc : (fun _ ↦ label z) =ᶠ[𝓝 z] label := by
      filter_upwards [heq] with y hy
      exact (hs (b y)).1 (hy.symm.trans (hlabel y).symm)
    exact continuousAt_const.congr hloc
  let H : p ⁻¹' W ≃ₜ W × Fin k :=
    { toFun := fun z ↦ (b z, label z)
      invFun := fun yi ↦ ⟨⟨(yi.1.val, r yi.2 yi.1),
        (hs yi.1).2 _ |>.mpr ⟨yi.2, rfl⟩⟩, yi.1.property⟩
      left_inv := by
        intro z
        apply Subtype.ext
        apply Subtype.ext
        exact Prod.ext rfl (hlabel z)
      right_inv := by
        intro yi
        apply Prod.ext
        · rfl
        · exact (hs yi.1).1 (hlabel _)
      continuous_toFun := hb.prodMk hlcont
      continuous_invFun := by
        apply Continuous.subtype_mk
        apply Continuous.subtype_mk
        apply Continuous.prodMk (continuous_subtype_val.comp continuous_fst)
        exact continuous_prod_of_discrete_right.mpr hr }
  exact (show IsEvenlyCovered p x (Fin k) from
    ⟨inferInstance, W, hx, hW, hW.preimage hp, H, fun _ ↦ rfl⟩).to_isEvenlyCovered_preimage


/-- A lift through a finite covering becomes invariant under a positive iterate
of any surjective continuous transformation preserving its projection. This is
the finite monodromy step for translation on a universal covering space. -/
private theorem adim9_finite_cover_lift_period
    {A E B : Type*} [TopologicalSpace A] [PreconnectedSpace A]
    [TopologicalSpace E] [TopologicalSpace B]
    (p : E → B) (hp : IsCoveringMap p)
    (g : A → E) (hg : Continuous g) (T : A → A)
    (hT : Continuous T) (hTsurj : Function.Surjective T)
    (hproj : ∀ a, p (g (T a)) = p (g a))
    (a₀ : A) (hfinite : (p ⁻¹' {p (g a₀)}).Finite) :
    ∃ m : ℕ, 0 < m ∧ ∀ a, g (T^[m] a) = g a := by
  have hiter : ∀ n a, p (g (T^[n] a)) = p (g a) := by
    intro n
    induction n with
    | zero => intro a; rfl
    | succ n ih =>
      intro a
      rw [Function.iterate_succ_apply', hproj, ih]
  let orbit : ℕ → p ⁻¹' {p (g a₀)} := fun n ↦ ⟨g (T^[n] a₀), hiter n a₀⟩
  letI : Finite (p ⁻¹' {p (g a₀)}) := hfinite.to_subtype
  obtain ⟨i, j, hij, he⟩ := Finite.exists_ne_map_eq_of_infinite orbit
  have hcollision : ∃ i j : ℕ, i < j ∧ g (T^[i] a₀) = g (T^[j] a₀) := by
    rcases lt_or_gt_of_ne hij with h | h
    · exact ⟨i, j, h, congrArg Subtype.val he⟩
    · exact ⟨j, i, h, (congrArg Subtype.val he).symm⟩
  obtain ⟨i, j, hij, he⟩ := hcollision
  have hall : (fun a ↦ g (T^[j] a)) = fun a ↦ g (T^[i] a) := by
    apply hp.eq_of_comp_eq (hg.comp (hT.iterate j)) (hg.comp (hT.iterate i))
      (funext fun a ↦ (hiter j a).trans (hiter i a).symm) a₀ he.symm
  refine ⟨j - i, Nat.sub_pos_of_lt hij, ?_⟩
  intro a
  obtain ⟨b, rfl⟩ := hTsurj.iterate i a
  rw [← Function.iterate_add_apply, Nat.sub_add_cancel hij.le]
  exact congrFun hall b


/-- Pulling a finite covering of the punctured unit disc back by a positive
power map admits a continuous section. The period comes from a lifted
exponential on the left half-plane. -/
private theorem adim9_punctured_disc_power_lift
    {E : Type*} [TopologicalSpace E]
    (p : E → {z : ℂ // z ≠ 0 ∧ ‖z‖ < 1}) (hp : IsCoveringMap p)
    (hsurj : Function.Surjective p) (hfinite : ∀ w, (p ⁻¹' {w}).Finite) :
    ∃ (m : ℕ) (_hm : 0 < m)
      (g : {z : ℂ // z ≠ 0 ∧ ‖z‖ < 1} → E),
      Continuous g ∧ ∀ z, (p (g z)).val = z.val ^ m := by
  classical
  let H := {z : ℂ | z.re < 0}
  let D := {z : ℂ | z ≠ 0 ∧ ‖z‖ < 1}
  have hH : IsOpen H := isOpen_lt Complex.continuous_re continuous_const
  have hD : IsOpen D := isOpen_ne_fun continuous_id continuous_const |>.inter
    (isOpen_lt continuous_norm continuous_const)
  have hconv : Convex ℝ H := convex_halfSpace_lt (.mk Complex.add_re Complex.smul_re) 0
  have hnonempty : H.Nonempty := ⟨-1, by norm_num [H]⟩
  letI := hconv.contractibleSpace hnonempty
  letI := hH.locallyPathConnectedSpace
  let q : H → D := fun z ↦ ⟨Complex.exp z.val, Complex.exp_ne_zero _, by
    rw [Complex.norm_exp, Real.exp_lt_one_iff]
    exact z.property⟩
  have hq : Continuous q := (Complex.continuous_exp.comp continuous_subtype_val).subtype_mk _
  have hqsurj : Function.Surjective q := by
    intro z
    refine ⟨⟨Complex.log z.val, ?_⟩, Subtype.ext (Complex.exp_log z.property.1)⟩
    change (Complex.log z.val).re < 0
    rw [Complex.log_re]
    exact Real.log_neg (norm_pos_iff.mpr z.property.1) z.property.2
  have hqopen : IsOpenMap q := by
    apply hD.isOpenEmbedding_subtypeVal.isOpenMap_iff.mpr
    exact Complex.isOpenMap_exp.comp hH.isOpenEmbedding_subtypeVal.isOpenMap
  have hqquot : Topology.IsQuotientMap q := hqopen.isQuotientMap hq hqsurj
  let a₀ : H := ⟨-1, by norm_num [H]⟩
  obtain ⟨e₀, he₀⟩ := hsurj (q a₀)
  obtain ⟨F, ⟨_, hF⟩, _⟩ := hp.existsUnique_continuousMap_lifts ⟨q, hq⟩ a₀ e₀ he₀
  have hFq : ∀ z, p (F z) = q z := fun z ↦ congrFun hF z
  let τ : ℂ := 2 * Real.pi * Complex.I
  have hτ : τ.re = 0 := by simp [τ]
  let T : H → H := fun z ↦ ⟨z.val + τ, by simpa only [H, Set.mem_setOf_eq, Complex.add_re, hτ, add_zero] using z.property⟩
  have hT : Continuous T := (continuous_subtype_val.add continuous_const).subtype_mk _
  have hTsurj : Function.Surjective T := by
    intro z
    exact ⟨⟨z.val - τ, by simpa only [H, Set.mem_setOf_eq, Complex.sub_re, hτ, sub_zero] using z.property⟩,
      Subtype.ext (sub_add_cancel _ _)⟩
  have hproj : ∀ z, p (F (T z)) = p (F z) := by
    intro z
    rw [hFq, hFq]
    exact Subtype.ext (Complex.exp_periodic z.val)
  obtain ⟨m, hm, hperiod⟩ := adim9_finite_cover_lift_period p hp F F.continuous
    T hT hTsurj hproj a₀ (hfinite _)
  have hiter : ∀ j (z : H), (T^[j] z).val = z.val + j * τ := by
    intro j
    induction j with
    | zero => intro z; simp
    | succ j ih =>
      intro z
      rw [Function.iterate_succ_apply']
      change (T^[j] z).val + τ = z.val + (j + 1 : ℕ) * τ
      rw [ih, Nat.cast_add, Nat.cast_one]
      ring
  let F' : ℂ → E := fun z ↦ if hz : z ∈ H then F ⟨z, hz⟩ else e₀
  have hperiod' : Function.Periodic F' (m * τ) := by
    intro z
    have hre : (z + m * τ).re = z.re := by simp [τ]
    by_cases hz : z ∈ H
    · have hz' : z + m * τ ∈ H := by change (z + m * τ).re < 0; rwa [hre]
      simp only [F', dif_pos hz, dif_pos hz']
      have hi : (⟨z + m * τ, hz'⟩ : H) = T^[m] ⟨z, hz⟩ :=
        Subtype.ext (hiter m ⟨z, hz⟩).symm
      rw [hi, hperiod]
    · have hz' : z + m * τ ∉ H := by change ¬ (z + m * τ).re < 0; rwa [hre]
      simp only [F', dif_neg hz, dif_neg hz']
  let scale : H → H := fun z ↦ ⟨m * z.val, by
    change (m * z.val).re < 0
    simpa using mul_neg_of_pos_of_neg (show (0 : ℝ) < m by exact_mod_cast hm) z.property⟩
  have hscale : Continuous scale := (continuous_const.mul continuous_subtype_val).subtype_mk _
  have hdesc : ∀ z w : H, q z = q w → F (scale z) = F (scale w) := by
    intro z w he
    obtain ⟨j, hj⟩ := Complex.exp_eq_exp_iff_exists_int.mp (congrArg Subtype.val he)
    have hs (v : H) : F' (m * v.val) = F (scale v) := dif_pos (scale v).property
    rw [← hs, ← hs, hj]
    have heq : (m : ℂ) * (w.val + j * τ) = m * w.val + j * (m * τ) := by ring
    rw [heq]
    exact hperiod'.int_mul j (m * w.val)
  let g : D → E := fun z ↦ F (scale ((hqsurj z).choose))
  have hgq : ∀ z, g (q z) = F (scale z) := fun z ↦
    hdesc _ z (hqsurj (q z)).choose_spec
  refine ⟨m, hm, g, ?_, ?_⟩
  · apply hqquot.continuous_iff.mpr
    exact (F.continuous.comp hscale).congr (fun z ↦ (hgq z).symm)
  · intro z
    obtain ⟨w, rfl⟩ := hqsurj z
    rw [hgq, hFq]
    exact Complex.exp_nat_mul w.val m


/-- Finite nonempty fibres with distinct analytic local enumerations have an
analytic single-valued sheet after a positive power substitution. -/
private theorem adim9_analytic_power_sheet {n k : ℕ}
    (s : ℂ → Finset (Fin n → ℂ))
    (hne : ∀ x : ℂ, x ≠ 0 ∧ ‖x‖ < 1 → (s x).Nonempty)
    (hsheets : ∀ x : ℂ, x ≠ 0 ∧ ‖x‖ < 1 →
      ∃ (W : Set ℂ) (r : Fin k → ℂ → (Fin n → ℂ)),
        IsOpen W ∧ x ∈ W ∧ (∀ j, AnalyticOnNhd ℂ (r j) W) ∧
        ∀ y ∈ W, Function.Injective (fun j ↦ r j y) ∧
          ∀ z, z ∈ s y ↔ ∃ j, r j y = z) :
    ∃ (m : ℕ) (_hm : 0 < m) (g : ℂ → (Fin n → ℂ)),
      AnalyticOnNhd ℂ g {t | t ≠ 0 ∧ ‖t‖ < 1} ∧
      ∀ t, t ≠ 0 ∧ ‖t‖ < 1 → g t ∈ s (t ^ m) := by
  classical
  let D := {z : ℂ | z ≠ 0 ∧ ‖z‖ < 1}
  let Z := {z : D × (Fin n → ℂ) // z.2 ∈ s z.1.val}
  let p : Z → D := fun z ↦ z.val.1
  have hp : IsCoveringMap p := by
    apply adim9_covering_of_local_sheets (fun x : D ↦ (s x.val : Set (Fin n → ℂ)))
    intro x
    obtain ⟨W, r, hW, hxW, hr, hs⟩ := hsheets x.val x.property
    refine ⟨Subtype.val ⁻¹' W, hW.preimage continuous_subtype_val, hxW,
      fun i y ↦ r i y.val.val, ?_, ?_⟩
    · intro i
      exact (hr i).continuousOn.comp_continuous
        (continuous_subtype_val.comp continuous_subtype_val) (fun y ↦ y.property)
    · intro y
      exact hs y.val.val y.property
  have hsurj : Function.Surjective p := by
    intro x
    obtain ⟨z, hz⟩ := hne x.val x.property
    exact ⟨⟨(x, z), hz⟩, rfl⟩
  have hfinite : ∀ w, (p ⁻¹' {w}).Finite := by
    intro w
    apply Set.Finite.of_injOn (f := fun z : Z ↦ z.val.2) (t := (s w.val : Set _))
    · intro z hz
      change p z = w at hz
      have hmem := z.property
      change z.val.2 ∈ s (p z).val at hmem
      rwa [hz] at hmem
    · intro z hz y hy he
      apply Subtype.ext
      exact Prod.ext (hz.trans hy.symm) he
    · exact (s w.val).finite_toSet
  obtain ⟨m, hm, G, hG, hGp⟩ := adim9_punctured_disc_power_lift p hp hsurj hfinite
  let g : ℂ → (Fin n → ℂ) := fun t ↦ if ht : t ∈ D then (G ⟨t, ht⟩).val.2 else 0
  have hgval : ∀ t : D, g t.val = (G t).val.2 := fun t ↦ dif_pos t.property
  have hg : ContinuousOn g D := by
    rw [continuousOn_iff_continuous_restrict]
    exact (continuous_snd.comp (continuous_subtype_val.comp hG)).congr
      (fun t ↦ (hgval t).symm)
  have hmem : ∀ t ∈ D, g t ∈ s (t ^ m) := by
    intro t ht
    rw [hgval ⟨t, ht⟩]
    have h := (G ⟨t, ht⟩).property
    change (G ⟨t, ht⟩).val.2 ∈ s (p (G ⟨t, ht⟩)).val at h
    rwa [hGp] at h
  have hpow : MapsTo (fun t : ℂ ↦ t ^ m) D D := by
    intro t ht
    refine ⟨pow_ne_zero m ht.1, ?_⟩
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) ht.2 (Nat.ne_of_gt hm)
  refine ⟨m, hm, g, ?_, hmem⟩
  exact adim9_analytic_lift_of_local_sheets s hsheets
    (isOpen_ne_fun continuous_id continuous_const |>.inter
      (isOpen_lt continuous_norm continuous_const))
    (fun t ↦ t ^ m) (analyticOnNhd_id.pow m) hpow g hg hmem


/-- A common power substitution enumerates all branches of a finite analytic
cover, including covers with several connected components. -/
private theorem adim9_analytic_power_enumeration {n k : ℕ}
    (s : ℂ → Finset (Fin n → ℂ))
    (hsheets : ∀ x : ℂ, x ≠ 0 ∧ ‖x‖ < 1 →
      ∃ (W : Set ℂ) (r : Fin k → ℂ → (Fin n → ℂ)),
        IsOpen W ∧ x ∈ W ∧ (∀ j, AnalyticOnNhd ℂ (r j) W) ∧
        ∀ y ∈ W, Function.Injective (fun j ↦ r j y) ∧
          ∀ z, z ∈ s y ↔ ∃ j, r j y = z) :
    ∃ (m : ℕ), 0 < m ∧ ∃ r : Fin k → ℂ → (Fin n → ℂ),
      (∀ j, AnalyticOnNhd ℂ (r j) {t | t ≠ 0 ∧ ‖t‖ < 1}) ∧
      ∀ t, t ≠ 0 ∧ ‖t‖ < 1 → ∀ z, z ∈ s (t ^ m) ↔ ∃ j, r j t = z := by
  classical
  induction k generalizing s with
  | zero =>
    refine ⟨1, zero_lt_one, Fin.elim0, (fun j ↦ Fin.elim0 j), ?_⟩
    intro t ht z
    obtain ⟨W, r, _, htW, _, hs⟩ := hsheets t ht
    simpa using (hs t htW).2 z
  | succ k ih =>
    let D := {t : ℂ | t ≠ 0 ∧ ‖t‖ < 1}
    have hD : IsOpen D := (isOpen_ne_fun continuous_id continuous_const).inter
      (isOpen_lt continuous_norm continuous_const)
    have hne : ∀ t : ℂ, t ∈ D → (s t).Nonempty := by
      intro t ht
      obtain ⟨W, r, _, htW, _, hs⟩ := hsheets t ht
      exact ⟨r 0 t, ((hs t htW).2 _).mpr ⟨0, rfl⟩⟩
    obtain ⟨m, hm, g, hg, hgmem⟩ := adim9_analytic_power_sheet s hne hsheets
    have hpow (t : ℂ) (ht : t ∈ D) : t ^ m ∈ D := by
      exact ⟨pow_ne_zero m ht.1, by
        rw [norm_pow]
        exact pow_lt_one₀ (norm_nonneg _) ht.2 (Nat.ne_of_gt hm)⟩
    let s' : ℂ → Finset (Fin n → ℂ) := fun t ↦ (s (t ^ m)).erase (g t)
    have hs' : ∀ x : ℂ, x ∈ D →
        ∃ (W : Set ℂ) (r : Fin k → ℂ → (Fin n → ℂ)),
          IsOpen W ∧ x ∈ W ∧ (∀ j, AnalyticOnNhd ℂ (r j) W) ∧
          ∀ y ∈ W, Function.Injective (fun j ↦ r j y) ∧
            ∀ z, z ∈ s' y ↔ ∃ j, r j y = z := by
      intro x hx
      obtain ⟨W, r, hW, hxW, hr, hs⟩ := hsheets (x ^ m) (hpow x hx)
      obtain ⟨i, hi⟩ := ((hs (x ^ m) hxW).2 (g x)).mp (hgmem x hx)
      have hnear : ∀ᶠ y in 𝓝 x, y ∈ D ∧ y ^ m ∈ W :=
        Filter.Eventually.and (hD.mem_nhds hx)
          ((continuousAt_id.pow m).eventually (hW.mem_nhds hxW))
      have heq : g =ᶠ[𝓝 x] fun y ↦ r i (y ^ m) := by
        apply adim9_selection_eventually_eq (fun j y ↦ r j (y ^ m)) g
          (fun j ↦ ((hr j (x ^ m) hxW).comp (f := fun z : ℂ ↦ z ^ m) (analyticAt_id.pow m)).continuousAt)
          (hg x hx).continuousAt (hs (x ^ m) hxW).1
          (hnear.mono fun y hy ↦ ?_) i hi.symm
        obtain ⟨j, hj⟩ := ((hs (y ^ m) hy.2).2 (g y)).mp (hgmem y hy.1)
        exact ⟨j, hj.symm⟩
      obtain ⟨W', hW'sub, hW', hxW'⟩ := mem_nhds_iff.mp (hnear.and heq)
      refine ⟨W', fun j y ↦ r (i.succAbove j) (y ^ m), hW', hxW', ?_, ?_⟩
      · intro j y hy
        exact (hr (i.succAbove j) (y ^ m) (hW'sub hy).1.2).comp (f := fun z : ℂ ↦ z ^ m) (analyticAt_id.pow m)
      · intro y hy
        have hyW := (hW'sub hy).1.2
        have hyEq := (hW'sub hy).2
        refine ⟨(hs (y ^ m) hyW).1.comp Fin.succAbove_right_injective, ?_⟩
        intro z
        simp only [s', Finset.mem_erase]
        constructor
        · rintro ⟨hne, hz⟩
          obtain ⟨j, hj⟩ := ((hs (y ^ m) hyW).2 z).mp hz
          have hji : j ≠ i := by
            intro hji
            exact hne (hj.symm.trans (hji ▸ hyEq.symm))
          obtain ⟨l, hl⟩ := Fin.exists_succAbove_eq hji
          exact ⟨l, hl ▸ hj⟩
        · rintro ⟨j, rfl⟩
          refine ⟨?_, ((hs (y ^ m) hyW).2 _).mpr ⟨i.succAbove j, rfl⟩⟩
          intro h
          exact Fin.succAbove_ne i j ((hs (y ^ m) hyW).1 (h.trans hyEq))
    obtain ⟨l, hl, r, hr, henum⟩ := ih s' hs'
    let R : Fin (k + 1) → ℂ → (Fin n → ℂ) := Fin.cons (fun t ↦ g (t ^ l)) r
    have hpow' (t : ℂ) (ht : t ∈ D) : t ^ l ∈ D := by
      exact ⟨pow_ne_zero l ht.1, by
        rw [norm_pow]
        exact pow_lt_one₀ (norm_nonneg _) ht.2 (Nat.ne_of_gt hl)⟩
    refine ⟨l * m, Nat.mul_pos hl hm, R, ?_, ?_⟩
    · intro j
      refine Fin.cases ?_ (fun i ↦ hr i) j
      intro t ht
      exact (hg (t ^ l) (hpow' t ht)).comp (f := fun z : ℂ ↦ z ^ l) (analyticAt_id.pow l)
    · intro t ht z
      rw [pow_mul]
      constructor
      · intro hz
        by_cases he : z = g (t ^ l)
        · exact ⟨0, he.symm⟩
        · obtain ⟨j, hj⟩ := (henum t ht z).mp (Finset.mem_erase.mpr ⟨he, hz⟩)
          exact ⟨j.succ, hj⟩
      · rintro ⟨j, hj⟩
        revert hj
        refine Fin.cases ?_ ?_ j
        · intro hj
          rw [← hj]
          exact hgmem (t ^ l) (hpow' t ht)
        · intro i hi
          exact (Finset.mem_erase.mp ((henum t ht z).mpr ⟨i, hi⟩)).2


namespace AnalyticGermRSAssemblyProofsPart1Part1

/-- A monic analytic polynomial without discriminant zeros along a punctured
line disc has a full analytic root enumeration after a positive power substitution. -/
theorem adim9_polynomial_power_roots {d k : ℕ}
    (a : Fin k → (Fin d → ℂ) → ℂ) (e : Fin d → ℂ)
    (ha : ∀ t : ℂ, t ≠ 0 ∧ ‖t‖ < 1 → ∀ j, AnalyticAt ℂ (a j) (t • e))
    (hdiscr : ∀ t : ℂ, t ≠ 0 ∧ ‖t‖ < 1 →
      AnalyticDivisorAlgebraic5.weierstrassDiscr a (t • e) ≠ 0) :
    ∃ (m : ℕ) (_hm : 0 < m) (ρ : Fin k → ℂ → ℂ),
      (∀ j, AnalyticOnNhd ℂ (ρ j) {t | t ≠ 0 ∧ ‖t‖ < 1}) ∧
      ∀ t, t ≠ 0 ∧ ‖t‖ < 1 → ∀ v,
        (AnalyticDivisorAlgebraic5.monicPoly a (t ^ m • e)).eval v = 0 ↔
          ∃ j, ρ j t = v := by
  classical
  let L : ℂ →L[ℂ] (Fin d → ℂ) := (ContinuousLinearMap.id ℂ ℂ).smulRight e
  let s : ℂ → Finset (Fin 1 → ℂ) := fun t ↦
    (AnalyticDivisorAlgebraic5.monicPoly a (L t)).roots.toFinset.image (fun z _ ↦ z)
  have hmem (t : ℂ) (z : Fin 1 → ℂ) :
      z ∈ s t ↔ (AnalyticDivisorAlgebraic5.monicPoly a (L t)).eval (z 0) = 0 := by
    simp only [s, Finset.mem_image, Multiset.mem_toFinset,
      Polynomial.mem_roots (AnalyticDivisorAlgebraic5.spec_monicPoly a (L t)).1.ne_zero,
      Polynomial.IsRoot]
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact hw
    · intro hz
      refine ⟨z 0, hz, ?_⟩
      ext i
      exact congrArg z (Subsingleton.elim 0 i)
  have hsheets : ∀ t : ℂ, t ≠ 0 ∧ ‖t‖ < 1 →
      ∃ (W : Set ℂ) (r : Fin k → ℂ → (Fin 1 → ℂ)),
        IsOpen W ∧ t ∈ W ∧ (∀ j, AnalyticOnNhd ℂ (r j) W) ∧
        ∀ y ∈ W, Function.Injective (fun j ↦ r j y) ∧
          ∀ z, z ∈ s y ↔ ∃ j, r j y = z := by
    intro t ht
    obtain ⟨φ, hφ, hfactor⟩ := AnalyticDivisorAlgebraic5.spec_exists_root_graphs
      (ha t ht) (hdiscr t ht)
    have han : ∀ᶠ y in 𝓝 t, ∀ j, AnalyticAt ℂ (fun u ↦ φ j (L u)) y :=
      Filter.eventually_all.mpr fun j ↦ ((show AnalyticAt ℂ (φ j) (L t) from hφ j).comp (L.analyticAt t)).eventually_analyticAt
    have hfac := L.continuous.continuousAt.eventually hfactor
    obtain ⟨W, hWsub, hW, htW⟩ := mem_nhds_iff.mp (han.and hfac)
    refine ⟨W, fun j u _ ↦ φ j (L u), hW, htW, ?_, ?_⟩
    · intro j y hy
      exact analyticAt_pi_iff.mpr (fun _ ↦ (hWsub hy).1 j)
    · intro y hy
      have hfy := (hWsub hy).2
      refine ⟨?_, ?_⟩
      · intro i j hij
        by_contra hne
        exact hfy.2 hne (congrFun hij 0)
      · intro z
        rw [hmem, (AnalyticDivisorAlgebraic5.spec_monicPoly a (L y)).2.2, hfy.1]
        simp only [Finset.prod_eq_zero_iff, Finset.mem_univ, true_and, sub_eq_zero]
        constructor
        · rintro ⟨j, hj⟩
          refine ⟨j, ?_⟩
          ext i
          exact hj.symm.trans (congrArg z (Subsingleton.elim 0 i))
        · rintro ⟨j, hj⟩
          exact ⟨j, (congrFun hj 0).symm⟩
  obtain ⟨m, hm, g, hg, henum⟩ := adim9_analytic_power_enumeration s hsheets
  refine ⟨m, hm, fun j t ↦ g j t 0, fun j ↦ analyticOnNhd_pi_iff.mp (hg j) 0, ?_⟩
  intro t ht v
  have h := henum t ht (fun _ ↦ v)
  rw [hmem] at h
  constructor
  · intro hv
    obtain ⟨j, hj⟩ := h.mp hv
    exact ⟨j, congrFun hj 0⟩
  · rintro ⟨j, hj⟩
    apply h.mpr
    refine ⟨j, ?_⟩
    ext i
    exact (congrArg (g j t) (Subsingleton.elim i 0)).trans hj


end AnalyticGermRSAssemblyProofsPart1Part1

/-- A positive-degree monic family has a chosen analytic power root. -/

private theorem adim9_polynomial_power_root {d k : ℕ} (hk : 0 < k)
    (a : Fin k → (Fin d → ℂ) → ℂ) (e : Fin d → ℂ)
    (ha : ∀ t : ℂ, t ≠ 0 ∧ ‖t‖ < 1 → ∀ j, AnalyticAt ℂ (a j) (t • e))
    (hdiscr : ∀ t : ℂ, t ≠ 0 ∧ ‖t‖ < 1 →
      AnalyticDivisorAlgebraic5.weierstrassDiscr a (t • e) ≠ 0) :
    ∃ (m : ℕ) (_hm : 0 < m) (ρ : ℂ → ℂ),
      AnalyticOnNhd ℂ ρ {t | t ≠ 0 ∧ ‖t‖ < 1} ∧
      ∀ t, t ≠ 0 ∧ ‖t‖ < 1 →
        (AnalyticDivisorAlgebraic5.monicPoly a (t ^ m • e)).eval (ρ t) = 0 := by
  obtain ⟨m, hm, ρ, hρ, hroots⟩ := AnalyticGermRSAssemblyProofsPart1Part1.adim9_polynomial_power_roots a e ha hdiscr
  exact ⟨m, hm, ρ ⟨0, hk⟩, hρ ⟨0, hk⟩,
    fun t ht ↦ (hroots t ht _).mpr ⟨⟨0, hk⟩, rfl⟩⟩


namespace AnalyticGermRSAssemblyProofsPart1Part1

/-- Polynomial evaluation along analytic coefficient and root functions is analytic. -/
theorem adim9_analytic_polynomial_eval {d : ℕ}
    (r : Polynomial ((Fin d → ℂ) → ℂ)) (w : ℂ → (Fin d → ℂ))
    (ρ : ℂ → ℂ) (t : ℂ) (hw : AnalyticAt ℂ w t)
    (hρ : AnalyticAt ℂ ρ t)
    (hr : ∀ i, AnalyticAt ℂ (r.coeff i) (w t)) :
    AnalyticAt ℂ (fun u ↦ r.eval₂
      (Pi.evalRingHom (fun _ : Fin d → ℂ ↦ ℂ) (w u)) (ρ u)) t := by
  classical
  simp only [Polynomial.eval₂_eq_sum, Polynomial.sum]
  convert (Finset.analyticAt_sum r.support fun i _ ↦ ((hr i).comp hw).mul (hρ.pow i)) using 1
  ext u
  simp

end AnalyticGermRSAssemblyProofsPart1Part1

/-- A punctured line condition can be rescaled to hold throughout the punctured
unit disc while staying in a prescribed parameter neighbourhood. -/

private theorem adim9_rescale_punctured_line {d : ℕ}
    (V : Set (Fin d → ℂ)) (hV : V ∈ 𝓝 (0 : Fin d → ℂ))
    (Δ : (Fin d → ℂ) → ℂ) (v : Fin d → ℂ) (hv : v ≠ 0)
    (hline : ∀ᶠ t in 𝓝[≠] (0 : ℂ), Δ (t • v) ≠ 0) :
    ∃ e : Fin d → ℂ, e ≠ 0 ∧ ∀ t : ℂ, t ≠ 0 ∧ ‖t‖ < 1 →
      t • e ∈ V ∧ Δ (t • e) ≠ 0 := by
  have hnear : ∀ᶠ t in 𝓝 (0 : ℂ), t • v ∈ V := by
    have hc : ContinuousAt (fun t : ℂ ↦ t • v) 0 :=
      continuousAt_id.smul continuousAt_const
    exact hc.preimage_mem_nhds (by simpa only [zero_smul] using hV)
  have hline' : ∀ᶠ t in 𝓝 (0 : ℂ), t ≠ 0 → Δ (t • v) ≠ 0 := by
    simpa only [eventually_nhdsWithin_iff, Set.mem_compl_iff, Set.mem_singleton_iff]
      using hline
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp (hnear.and hline')
  let c : ℂ := (ε / 2 : ℝ)
  have hcpos : 0 < ε / 2 := half_pos hε
  have hc : c ≠ 0 := by
    change ((ε / 2 : ℝ) : ℂ) ≠ 0
    exact_mod_cast (ne_of_gt hcpos)
  have hcnorm : ‖c‖ = ε / 2 := by
    simp only [c, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hcpos]
  refine ⟨c • v, smul_ne_zero hc hv, ?_⟩
  intro t ht
  have htc : t * c ≠ 0 := mul_ne_zero ht.1 hc
  have hsmall : dist (t * c) 0 < ε := by
    rw [dist_zero_right, norm_mul, hcnorm]
    have hlt := mul_lt_mul_of_pos_right ht.2 hcpos
    linarith
  simpa only [mul_smul] using
    And.intro (hball hsmall).1 ((hball hsmall).2 htc)


/-- Distinguished coordinate relations force every chosen root branch to tend
to the origin, without a uniqueness assumption on a larger compact fibre. -/
private theorem adim9_tendsto_zero_of_coordinate_relations
    {α : Type*} {l : Filter α} {n d : ℕ}
    (w : α → (Fin d → ℂ)) (g : α → (Fin n → ℂ))
    (hw : Tendsto w l (𝓝 0)) (k : Fin n → ℕ)
    (a : (i : Fin n) → Fin (k i) → (Fin d → ℂ) → ℂ)
    (ha : ∀ i j, ContinuousAt (a i j) 0) (ha0 : ∀ i j, a i j 0 = 0)
    (hrel : ∀ᶠ t in l, ∀ i,
      AnalyticDivisorAlgebraic4.monicInLast (a i) (w t, g t i) = 0) :
    Tendsto g l (𝓝 0) := by
  apply tendsto_pi_nhds.mpr
  intro i
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hsmall := hw.eventually
    (AnalyticDivisorAlgebraic4.spec_monicInLast_roots_small (ha i) (ha0 i) hε)
  filter_upwards [hsmall, hrel] with t ht hrt
  simpa only [Pi.zero_apply, dist_zero_right] using ht (g t i) (hrt i)

namespace AnalyticGermRSAssemblyProofsPart1Part1

/-- A prescribed punctured limit identifies the value of a compact-valued
analytic extension. A nonzero power projection ensures nonconstancy. -/
theorem adim9_extend_power_sheet_of_tendsto {n d : ℕ}
    {K : Set (Fin n → ℂ)} (hK : IsCompact K)
    {U : Set ℂ} (hU : IsOpen U) (h0 : (0 : ℂ) ∈ U)
    (π : (Fin n → ℂ) →L[ℂ] (Fin d → ℂ))
    (m : ℕ) (hm : 0 < m) (e : Fin d → ℂ) (he : e ≠ 0)
    (g : ℂ → (Fin n → ℂ)) (hg : AnalyticOnNhd ℂ g (U \ {0}))
    (hmaps : MapsTo g (U \ {0}) K)
    (hproj : ∀ t ∈ U \ {0}, π (g t) = t ^ m • e)
    (hx : Tendsto g (𝓝[≠] 0) (𝓝 0)) :
    ∃ G : ℂ → (Fin n → ℂ), AnalyticOnNhd ℂ G U ∧ MapsTo G U K ∧
      EqOn G g (U \ {0}) ∧ G 0 = 0 ∧ ∃ a ∈ U, ∃ b ∈ U, G a ≠ G b := by
  obtain ⟨G, hG, hGK, hagree⟩ := adim9_extend_compact_sheet hK hU h0 g hg hmaps
  have hpunct : ∀ᶠ t in 𝓝[≠] (0 : ℂ), t ∈ U \ {0} := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hU.mem_nhds h0),
      self_mem_nhdsWithin] with t ht hne
    exact ⟨ht, hne⟩
  have hevent : G =ᶠ[𝓝[≠] (0 : ℂ)] g := hpunct.mono fun t ht ↦ hagree ht
  have hG0 : G 0 = 0 := tendsto_nhds_unique
    ((hG 0 h0).continuousAt.tendsto.mono_left nhdsWithin_le_nhds) (hx.congr' hevent.symm)
  refine ⟨G, hG, hGK, hagree, hG0, ?_⟩
  obtain ⟨t, ht⟩ := hpunct.exists
  refine ⟨t, ht.1, 0, h0, ?_⟩
  intro heq
  have hpow : t ^ m • e = 0 := by
    rw [← hproj t ht, ← hagree ht, heq, hG0, map_zero]
  exact (smul_ne_zero (pow_ne_zero m ht.2) he) hpow


end AnalyticGermRSAssemblyProofsPart1Part1

/-- Rational reconstruction of a power root in a compact representative produces
an analytic disc through its unique central fibre point. -/

private theorem adim9_disc_of_reconstructed_roots {n d k : ℕ}
    (hk : 0 < k) (a : Fin k → (Fin d → ℂ) → ℂ)
    (e : Fin d → ℂ) (he : e ≠ 0)
    (r : Fin n → Polynomial ((Fin d → ℂ) → ℂ)) (Δ : (Fin d → ℂ) → ℂ)
    (ha : ∀ t : ℂ, t ≠ 0 ∧ ‖t‖ < 1 → ∀ j, AnalyticAt ℂ (a j) (t • e))
    (hdiscr : ∀ t : ℂ, t ≠ 0 ∧ ‖t‖ < 1 →
      AnalyticDivisorAlgebraic5.weierstrassDiscr a (t • e) ≠ 0)
    (hr : ∀ t : ℂ, t ≠ 0 ∧ ‖t‖ < 1 → ∀ j i,
      AnalyticAt ℂ ((r j).coeff i) (t • e))
    (hΔ : ∀ t : ℂ, t ≠ 0 ∧ ‖t‖ < 1 → AnalyticAt ℂ Δ (t • e))
    (hΔne : ∀ t : ℂ, t ≠ 0 ∧ ‖t‖ < 1 → Δ (t • e) ≠ 0)
    (K : Set (Fin n → ℂ)) (hK : IsCompact K)
    (π : (Fin n → ℂ) →L[ℂ] (Fin d → ℂ)) (x : Fin n → ℂ)
    (hcentral : ∀ z ∈ K, π z = 0 → z = x)
    (hroot : ∀ t : ℂ, t ≠ 0 ∧ ‖t‖ < 1 → ∀ v : ℂ,
      (AnalyticDivisorAlgebraic5.monicPoly a (t • e)).eval v = 0 →
      let z : Fin n → ℂ := fun i ↦
        (r i).eval₂ (Pi.evalRingHom (fun _ : Fin d → ℂ ↦ ℂ) (t • e)) v / Δ (t • e)
      z ∈ K ∧ π z = t • e) :
    ∃ G : ℂ → (Fin n → ℂ), AnalyticOnNhd ℂ G (Metric.ball 0 1) ∧
      MapsTo G (Metric.ball 0 1) K ∧ G 0 = x ∧
      ∃ u ∈ Metric.ball (0 : ℂ) 1, ∃ v ∈ Metric.ball (0 : ℂ) 1, G u ≠ G v := by
  obtain ⟨m, hm, ρ, hρ, hρroot⟩ := adim9_polynomial_power_root hk a e ha hdiscr
  let w : ℂ → (Fin d → ℂ) := fun t ↦ t ^ m • e
  let g : ℂ → (Fin n → ℂ) := fun t i ↦
    (r i).eval₂ (Pi.evalRingHom (fun _ : Fin d → ℂ ↦ ℂ) (w t)) (ρ t) / Δ (w t)
  have hpow (t : ℂ) (ht : t ≠ 0 ∧ ‖t‖ < 1) : t ^ m ≠ 0 ∧ ‖t ^ m‖ < 1 := by
    exact ⟨pow_ne_zero m ht.1, by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) ht.2 (Nat.ne_of_gt hm)⟩
  have hmem (t : ℂ) (ht : t ∈ Metric.ball (0 : ℂ) 1 \ {0}) :
      t ≠ 0 ∧ ‖t‖ < 1 := ⟨ht.2, by simpa using ht.1⟩
  have hw (t : ℂ) : AnalyticAt ℂ w t :=
    (analyticAt_id.pow m).smul analyticAt_const
  have hg : AnalyticOnNhd ℂ g (Metric.ball 0 1 \ {0}) := by
    intro t ht
    have ht' := hmem t ht
    apply analyticAt_pi_iff.mpr
    intro i
    exact (AnalyticGermRSAssemblyProofsPart1Part1.adim9_analytic_polynomial_eval (r i) w ρ t (hw t) (hρ t ht')
      (hr (t ^ m) (hpow t ht') i)).div
      ((show AnalyticAt ℂ Δ (w t) from hΔ (t ^ m) (hpow t ht')).comp (hw t)) (hΔne (t ^ m) (hpow t ht'))
  have hgK : MapsTo g (Metric.ball 0 1 \ {0}) K := by
    intro t ht
    exact (hroot (t ^ m) (hpow t (hmem t ht)) (ρ t) (hρroot t (hmem t ht))).1
  have hproj : ∀ t ∈ Metric.ball (0 : ℂ) 1 \ {0}, π (g t) = t ^ m • e := by
    intro t ht
    exact (hroot (t ^ m) (hpow t (hmem t ht)) (ρ t) (hρroot t (hmem t ht))).2
  obtain ⟨G, hG, hGK, _, hG0, hne⟩ := adim9_extend_power_sheet hK
    Metric.isOpen_ball (Metric.mem_ball_self zero_lt_one) π x hcentral m hm e he g hg hgK hproj
  exact ⟨G, hG, hGK, hG0, hne⟩


/-- Membership in a closed locally analytic set continues along an analytic
map on a connected domain once it holds on a nonempty open subset. -/
private theorem adim9_mapsTo_of_local_membership {n : ℕ}
    (K : Set (Fin n → ℂ)) (hK : IsClosed K)
    (hloc : ∀ x ∈ K, ∃ V : Set (Fin n → ℂ), IsOpen V ∧ x ∈ V ∧
      ∃ (m : ℕ) (f : Fin m → (Fin n → ℂ) → ℂ),
        (∀ j, AnalyticOnNhd ℂ (f j) V) ∧
        ∀ z ∈ V, (z ∈ K ↔ ∀ j, f j z = 0))
    (U : Set ℂ) (hU : IsOpen U) (hconn : IsPreconnected U)
    (g : ℂ → (Fin n → ℂ)) (hg : AnalyticOnNhd ℂ g U)
    (hne : (U ∩ interior (g ⁻¹' K)).Nonempty) : MapsTo g U K := by
  have hsub : U ⊆ interior (g ⁻¹' K) := by
    apply hconn.subset_of_closure_inter_subset isOpen_interior hne
    rintro t ⟨htcl, htU⟩
    have htK : g t ∈ K := by
      apply hK.mem_of_frequently_of_tendsto _ (hg t htU).continuousAt.tendsto
      exact (mem_closure_iff_frequently.mp htcl).mono fun z hz ↦ interior_subset (s := g ⁻¹' K) hz
    obtain ⟨V, hV, htV, m, f, hf, hKV⟩ := hloc (g t) htK
    have hnear : U ∩ g ⁻¹' V ∈ 𝓝 t :=
      inter_mem (hU.mem_nhds htU) ((hg t htU).continuousAt.preimage_mem_nhds (hV.mem_nhds htV))
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hnear
    have hfreq := (mem_closure_iff_frequently.mp htcl).and_eventually
      (Metric.ball_mem_nhds t hε)
    obtain ⟨y, hy, hyB⟩ := hfreq.exists
    have heq (j : Fin m) : EqOn (fun z ↦ f j (g z)) 0 (Metric.ball t ε) := by
      have han : AnalyticOnNhd ℂ (fun z ↦ f j (g z)) (Metric.ball t ε) := by
        intro z hz
        exact (hf j (g z) (hball hz).2).comp (hg z (hball hz).1)
      apply han.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        (convex_ball t ε).isPreconnected hyB
      filter_upwards [isOpen_interior.mem_nhds hy, Metric.ball_mem_nhds y
        (show 0 < ε - dist y t by linarith [Metric.mem_ball.mp hyB])] with z hzK hzB
      have hzball : z ∈ Metric.ball t ε := by
        have hzdist := Metric.mem_ball.mp hzB
        have htri := dist_triangle z y t
        exact Metric.mem_ball.mpr (by linarith)
      exact (hKV (g z) (hball hzball).2).mp (interior_subset (s := g ⁻¹' K) hzK) j
    apply mem_interior_iff_mem_nhds.mpr
    apply Filter.mem_of_superset (Metric.ball_mem_nhds t hε)
    intro z hz
    exact (hKV (g z) (hball hz).2).mpr fun j ↦ heq j hz
  exact fun _ ht ↦ interior_subset (s := g ⁻¹' K) (hsub ht)


namespace AnalyticGermRSAssemblyProofsPart1Part1

/-- If finitely many analytic branches collectively meet a closed analytic set
over every parameter, one entire branch lies in that set. -/
theorem adim9_select_admissible_analytic_branch {n k : ℕ}
    (K : Set (Fin n → ℂ)) (hK : IsClosed K)
    (hloc : ∀ x ∈ K, ∃ V : Set (Fin n → ℂ), IsOpen V ∧ x ∈ V ∧
      ∃ (m : ℕ) (f : Fin m → (Fin n → ℂ) → ℂ),
        (∀ j, AnalyticOnNhd ℂ (f j) V) ∧
        ∀ z ∈ V, (z ∈ K ↔ ∀ j, f j z = 0))
    (U : Set ℂ) (hU : IsOpen U) (hne : U.Nonempty) (hconn : IsPreconnected U)
    (g : Fin k → ℂ → (Fin n → ℂ)) (hg : ∀ i, AnalyticOnNhd ℂ (g i) U)
    (hcover : ∀ t ∈ U, ∃ i, g i t ∈ K) :
    ∃ i, MapsTo (g i) U K := by
  letI : Nonempty U := hne.to_subtype
  letI : LocallyCompactSpace U := hU.locallyCompactSpace
  have hc (i : Fin k) : IsClosed ((fun t : U ↦ g i t.val) ⁻¹' K) :=
    hK.preimage ((hg i).continuousOn.comp_continuous continuous_subtype_val
      (fun t ↦ t.property))
  have hu : (⋃ i : Fin k, (fun t : U ↦ g i t.val) ⁻¹' K) = univ := by
    apply eq_univ_of_forall
    intro t
    obtain ⟨i, hi⟩ := hcover t.val t.property
    exact mem_iUnion.mpr ⟨i, hi⟩
  obtain ⟨i, t, ht⟩ := nonempty_interior_of_iUnion_of_closed hc hu
  refine ⟨i, adim9_mapsTo_of_local_membership K hK hloc U hU hconn (g i) (hg i) ?_⟩
  refine ⟨t.val, t.property, ?_⟩
  exact hU.isOpenEmbedding_subtypeVal.isOpenMap.interior_preimage_subset_preimage_interior ht


end AnalyticGermRSAssemblyProofsPart1Part1

namespace AnalyticGermRSAssemblyProofsPart1Part1

/-- The punctured unit disc is the continuous exponential image of a convex
half-plane. -/
theorem adim9_punctured_unit_disc_preconnected :
    IsPreconnected {t : ℂ | t ≠ 0 ∧ ‖t‖ < 1} := by
  have hconv : Convex ℝ {z : ℂ | z.re < 0} :=
    convex_halfSpace_lt (.mk Complex.add_re Complex.smul_re) 0
  have heq : Complex.exp '' {z : ℂ | z.re < 0} = {t : ℂ | t ≠ 0 ∧ ‖t‖ < 1} := by
    ext t
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨Complex.exp_ne_zero _, by rwa [Complex.norm_exp, Real.exp_lt_one_iff]⟩
    · rintro ⟨ht, htn⟩
      refine ⟨Complex.log t, ?_, Complex.exp_log ht⟩
      change (Complex.log t).re < 0
      rw [Complex.log_re]
      exact Real.log_neg (norm_pos_iff.mpr ht) htn
  rw [← heq]
  exact hconv.isPreconnected.image _ Complex.continuous_exp.continuousOn

end AnalyticGermRSAssemblyProofsPart1Part1

/-- Pointwise existence of admissible candidates in a finite analytic cover
suffices to choose one analytic power sheet entirely in the closed analytic set. -/

private theorem adim9_admissible_power_sheet {n k : ℕ}
    (s : ℂ → Finset (Fin n → ℂ))
    (hsheets : ∀ x : ℂ, x ≠ 0 ∧ ‖x‖ < 1 →
      ∃ (W : Set ℂ) (r : Fin k → ℂ → (Fin n → ℂ)),
        IsOpen W ∧ x ∈ W ∧ (∀ j, AnalyticOnNhd ℂ (r j) W) ∧
        ∀ y ∈ W, Function.Injective (fun j ↦ r j y) ∧
          ∀ z, z ∈ s y ↔ ∃ j, r j y = z)
    (K : Set (Fin n → ℂ)) (hK : IsClosed K)
    (hloc : ∀ x ∈ K, ∃ V : Set (Fin n → ℂ), IsOpen V ∧ x ∈ V ∧
      ∃ (m : ℕ) (f : Fin m → (Fin n → ℂ) → ℂ),
        (∀ j, AnalyticOnNhd ℂ (f j) V) ∧
        ∀ z ∈ V, (z ∈ K ↔ ∀ j, f j z = 0))
    (hadmissible : ∀ t : ℂ, t ≠ 0 ∧ ‖t‖ < 1 → ∃ z ∈ s t, z ∈ K) :
    ∃ (m : ℕ), 0 < m ∧ ∃ g : ℂ → (Fin n → ℂ),
      AnalyticOnNhd ℂ g {t | t ≠ 0 ∧ ‖t‖ < 1} ∧
      MapsTo g {t | t ≠ 0 ∧ ‖t‖ < 1} K ∧
      ∀ t, t ≠ 0 ∧ ‖t‖ < 1 → g t ∈ s (t ^ m) := by
  obtain ⟨m, hm, r, hr, henum⟩ := adim9_analytic_power_enumeration s hsheets
  have hpow (t : ℂ) (ht : t ≠ 0 ∧ ‖t‖ < 1) : t ^ m ≠ 0 ∧ ‖t ^ m‖ < 1 := by
    exact ⟨pow_ne_zero m ht.1, by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) ht.2 (Nat.ne_of_gt hm)⟩
  have hcover : ∀ t : ℂ, t ≠ 0 ∧ ‖t‖ < 1 → ∃ i, r i t ∈ K := by
    intro t ht
    obtain ⟨z, hz, hzK⟩ := hadmissible (t ^ m) (hpow t ht)
    obtain ⟨i, hi⟩ := (henum t ht z).mp hz
    exact ⟨i, hi ▸ hzK⟩
  have hne : {t : ℂ | t ≠ 0 ∧ ‖t‖ < 1}.Nonempty := by
    refine ⟨(1 / 2 : ℂ), ?_, ?_⟩ <;> norm_num
  obtain ⟨i, hi⟩ := AnalyticGermRSAssemblyProofsPart1Part1.adim9_select_admissible_analytic_branch K hK hloc
    {t : ℂ | t ≠ 0 ∧ ‖t‖ < 1}
    ((isOpen_ne_fun continuous_id continuous_const).inter
      (isOpen_lt continuous_norm continuous_const)) hne
    AnalyticGermRSAssemblyProofsPart1Part1.adim9_punctured_unit_disc_preconnected r hr hcover
  exact ⟨m, hm, r i, hr i, hi, fun t ht ↦ (henum t ht _).mpr ⟨i, rfl⟩⟩


namespace AnalyticGermRSAssemblyProofsPart1Part1

/-- Monic germ polynomials have monic analytic coefficient representatives. -/
theorem adim9_monic_representative (d : ℕ) (Q : Polynomial (AnalyticGerm d))
    (hQ : Q.Monic) :
    ∃ q : Polynomial ((Fin d → ℂ) → ℂ), q.Monic ∧
      ∀ i, AnalyticAt ℂ (q.coeff i) 0 ∧ Germ.ofFun (q.coeff i) = (Q.coeff i).val := by
  classical
  let k := Q.natDegree
  choose a ha hrep using fun i : Fin k ↦ (Q.coeff i).property
  let q : Polynomial ((Fin d → ℂ) → ℂ) := X ^ k + ∑ i : Fin k, C (a i) * X ^ (i : ℕ)
  have hmonic : q.Monic :=
    Polynomial.monic_X_pow_add (Polynomial.degree_sum_fin_lt a)
  have hform : Q = X ^ k + ∑ i : Fin k, C (Q.coeff i) * X ^ (i : ℕ) := by
    simpa only [← Fin.sum_univ_eq_sum_range] using hQ.as_sum
  have hcoeff (i : ℕ) : q.coeff i =
      (if i = k then 1 else 0) + ∑ j : Fin k, if (j : ℕ) = i then a j else 0 := by
    simp only [q, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.finsetSum_coeff,
      Polynomial.coeff_C_mul_X_pow, eq_comm]
  have hmap : q.map (Germ.coeRingHom (𝓝 (0 : Fin d → ℂ))) =
      Q.map (analyticGermSubring d).subtype := by
    conv_rhs => rw [hform]
    simp only [q, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C,
      Germ.coe_coeRingHom, Subring.subtype_apply, hrep]
  refine ⟨q, hmonic, fun i ↦ ⟨?_, ?_⟩⟩
  · rw [hcoeff]
    apply AnalyticAt.add
    · split_ifs <;> exact analyticAt_const
    · apply Finset.analyticAt_sum
      intro j _
      split_ifs <;> first | exact ha j | exact analyticAt_const
  · simpa only [Polynomial.coeff_map, Germ.coe_coeRingHom, Subring.subtype_apply] using
      congrArg (fun F ↦ F.coeff i) hmap

end AnalyticGermRSAssemblyProofsPart1Part1

/-- Every germ polynomial has a polynomial of analytic representatives. -/

private theorem adim9_polynomial_representative {d : ℕ}
    (Q : Polynomial (AnalyticGerm d)) :
    ∃ q : Polynomial ((Fin d → ℂ) → ℂ),
      ∀ i, AnalyticAt ℂ (q.coeff i) 0 ∧
        Germ.ofFun (q.coeff i) = (Q.coeff i).val := by
  classical
  choose a ha hrep using fun i ↦ (Q.coeff i).property
  let q : Polynomial ((Fin d → ℂ) → ℂ) :=
    Q.sum fun i _ ↦ Polynomial.monomial i (a i)
  refine ⟨q, fun i ↦ ?_⟩
  have hcoeff (i : ℕ) : q.coeff i = if i ∈ Q.support then a i else 0 := by
    simp only [q, Polynomial.sum_def, Polynomial.finsetSum_coeff,
      Polynomial.coeff_monomial_apply, Finset.sum_ite_eq']
  rw [hcoeff]
  by_cases hi : i ∈ Q.support
  · rw [ite_eq_left hi]
    exact ⟨ha i, hrep i⟩
  · have hQi : Q.coeff i = 0 := by
      simpa only [Polynomial.mem_support_iff, not_not] using hi
    rw [ite_eq_right hi, hQi]
    exact ⟨analyticAt_const, rfl⟩


namespace AnalyticGermRSAssemblyProofsPart1Part1

/-- Primitive finite parameters have simultaneous analytic polynomial representatives
with a monic primitive equation and a denominator with nonzero germ. -/
theorem adim9_primitive_representatives (n d : ℕ) (P : Ideal (AnalyticGerm n))
    (hP : P.IsPrime) (π : (Fin n → ℂ) →L[ℂ] (Fin d → ℂ))
    (θ : AnalyticGerm d →+* (AnalyticGerm n ⧸ P))
    (hfinite : θ.Finite) (hinj : Function.Injective θ)
    (hcomp : ∀ (a : AnalyticGerm d) (h : (Fin d → ℂ) → ℂ),
      AnalyticAt ℂ h 0 → Germ.ofFun h = a.val → ∀ b : AnalyticGerm n,
      Germ.ofFun (fun z ↦ h (π z)) = b.val → θ a = Ideal.Quotient.mk P b)
    (c : Fin n → AnalyticGerm n)
    (hc : ∀ i, (c i).val = Germ.ofFun (fun z : Fin n → ℂ ↦ z i)) :
    ∃ (ℓ : (Fin n → ℂ) →L[ℂ] ℂ) (v : AnalyticGerm n)
      (Q : Polynomial (AnalyticGerm d)) (δ : AnalyticGerm d)
      (R : Fin n → Polynomial (AnalyticGerm d))
      (B C : Polynomial (AnalyticGerm d)),
      v.val = Germ.ofFun (fun z ↦ ℓ z) ∧
      (d < n → ∃ z, π z = 0 ∧ ℓ z ≠ 0) ∧
      IsWeierstrassPolynomial Q ∧ δ ≠ 0 ∧
      B * Q + C * Q.derivative = Polynomial.C δ ∧
      (∀ T : Polynomial (AnalyticGerm d),
        T.eval₂ θ (Ideal.Quotient.mk P v) = 0 ↔ Q ∣ T) ∧
      (∀ i, θ δ * Ideal.Quotient.mk P (c i) =
        (R i).eval₂ θ (Ideal.Quotient.mk P v)) ∧
      ∃ (q : Polynomial ((Fin d → ℂ) → ℂ)) (Δ : (Fin d → ℂ) → ℂ)
        (r : Fin n → Polynomial ((Fin d → ℂ) → ℂ)),
        q.Monic ∧
        (∀ i, AnalyticAt ℂ (q.coeff i) 0 ∧
          Germ.ofFun (q.coeff i) = (Q.coeff i).val) ∧
        AnalyticAt ℂ Δ 0 ∧ Germ.ofFun Δ = δ.val ∧
        (∀ j i, AnalyticAt ℂ ((r j).coeff i) 0 ∧
          Germ.ofFun ((r j).coeff i) = ((R j).coeff i).val) ∧
        ¬ (Δ =ᶠ[𝓝 0] fun _ ↦ 0) := by
  obtain ⟨ℓ, v, Q, δ, R, B, C, hv, hℓ, hQ, hδ, hbezout, hmin, hcoord⟩ :=
    adim7_primitive_form n d P hP π θ hfinite hinj hcomp c hc
  obtain ⟨q, hqm, hq⟩ := AnalyticGermRSAssemblyProofsPart1Part1.adim9_monic_representative d Q hQ.1
  obtain ⟨Δ, hΔ, hΔrep⟩ := δ.property
  choose r hr using fun j ↦ adim9_polynomial_representative (R j)
  refine ⟨ℓ, v, Q, δ, R, B, C, hv, hℓ, hQ, hδ, hbezout, hmin, hcoord,
    q, Δ, r, hqm, hq, hΔ, hΔrep, hr, ?_⟩
  intro he
  apply hδ
  apply Subtype.ext
  rw [← hΔrep]
  exact Filter.EventuallyEq.germ_eq he


end AnalyticGermRSAssemblyProofsPart1Part1

namespace AnalyticGermRSAssemblyProofsPart1Part1

/-- A nonzero analytic germ in positive dimension stays nonzero on a suitably
rescaled punctured complex line inside any prescribed neighbourhood. -/
theorem adim9_nonzero_germ_line {d : ℕ} (hd : 0 < d)
    (Δ : (Fin d → ℂ) → ℂ) (hΔ : AnalyticAt ℂ Δ 0)
    (hne : ¬ (Δ =ᶠ[𝓝 0] fun _ ↦ 0))
    (V : Set (Fin d → ℂ)) (hV : V ∈ 𝓝 (0 : Fin d → ℂ)) :
    ∃ e : Fin d → ℂ, e ≠ 0 ∧ ∀ t : ℂ, t ≠ 0 ∧ ‖t‖ < 1 →
      t • e ∈ V ∧ Δ (t • e) ≠ 0 := by
  have hex : ∃ v : Fin d → ℂ, v ≠ 0 ∧
      ∀ᶠ t in 𝓝[≠] (0 : ℂ), Δ (t • v) ≠ 0 := by
    by_cases hzero : Δ 0 = 0
    · obtain ⟨U, hUsub, hU, hU0⟩ := mem_nhds_iff.mp hΔ.eventually_analyticAt
      exact adim9_line_avoids_discriminant hU hU0 Δ
        (fun z hz ↦ hUsub hz) hzero hne
    · let v : Fin d → ℂ := fun _ ↦ 1
      have hv : v ≠ 0 := by
        intro h
        have := congrFun h ⟨0, hd⟩
        exact one_ne_zero this
      have hc : ContinuousAt (fun t : ℂ ↦ Δ (t • v)) 0 := by
        have houter : ContinuousAt Δ ((0 : ℂ) • v) := by
          simpa only [zero_smul] using hΔ.continuousAt
        exact houter.comp (f := fun t : ℂ ↦ t • v)
          (continuousAt_id.smul continuousAt_const)
      refine ⟨v, hv, ?_⟩
      apply Filter.Eventually.filter_mono nhdsWithin_le_nhds
      exact hc.eventually_ne (by simpa only [zero_smul] using hzero)
  obtain ⟨v, hv, hline⟩ := hex
  exact adim9_rescale_punctured_line V hV Δ v hv hline


end AnalyticGermRSAssemblyProofsPart1Part1

/-- A polynomial identity between coefficient germs holds throughout some
neighbourhood, simultaneously in the polynomial variable. -/
theorem adim9_polynomial_representatives_eq (d : ℕ)
    (p q : Polynomial ((Fin d → ℂ) → ℂ))
    (h : p.map (Germ.coeRingHom (𝓝 (0 : Fin d → ℂ))) =
      q.map (Germ.coeRingHom (𝓝 (0 : Fin d → ℂ)))) :
    ∀ᶠ w in 𝓝 (0 : Fin d → ℂ),
      p.map (Pi.evalRingHom (fun _ : Fin d → ℂ ↦ ℂ) w) =
        q.map (Pi.evalRingHom (fun _ : Fin d → ℂ ↦ ℂ) w) := by
  classical
  have hc (i : ℕ) : ∀ᶠ w in 𝓝 (0 : Fin d → ℂ), p.coeff i w = q.coeff i w := by
    apply Germ.coe_eq.mp
    simpa only [Polynomial.coeff_map, Germ.coe_coeRingHom] using congrArg (fun a ↦ a.coeff i) h
  have hs : ∀ᶠ w in 𝓝 (0 : Fin d → ℂ),
      ∀ i ∈ p.support ∪ q.support, p.coeff i w = q.coeff i w := by
    rw [Finset.eventually_all]
    exact fun i _ ↦ hc i
  filter_upwards [hs] with w hw
  ext i
  simp only [Polynomial.coeff_map, Pi.evalRingHom_apply]
  by_cases hi : i ∈ p.support ∪ q.support
  · exact hw i hi
  · have hp : p.coeff i = 0 := Polynomial.notMem_support_iff.mp
      (fun hip ↦ hi (Finset.mem_union_left _ hip))
    have hq : q.coeff i = 0 := Polynomial.notMem_support_iff.mp
      (fun hiq ↦ hi (Finset.mem_union_right _ hiq))
    rw [hp, hq]

namespace AnalyticGermRSAssemblyProofsPart1Part1

/-- The primitive Bezout denominator excludes repeated roots of every nearby
representative polynomial wherever that denominator is nonzero. -/
theorem adim9_separable_off_denominator {d : ℕ}
    (Q B C : Polynomial (AnalyticGerm d)) (δ : AnalyticGerm d)
    (hbezout : B * Q + C * Q.derivative = Polynomial.C δ)
    (q : Polynomial ((Fin d → ℂ) → ℂ)) (Δ : (Fin d → ℂ) → ℂ)
    (hq : ∀ i, Germ.ofFun (q.coeff i) = (Q.coeff i).val)
    (hΔ : Germ.ofFun Δ = δ.val) :
    ∀ᶠ w in 𝓝 (0 : Fin d → ℂ), Δ w ≠ 0 →
      (q.map (Pi.evalRingHom (fun _ : Fin d → ℂ ↦ ℂ) w)).Separable := by
  obtain ⟨b, hb⟩ := adim9_polynomial_representative B
  obtain ⟨c, hc⟩ := adim9_polynomial_representative C
  have hmap (F : Polynomial (AnalyticGerm d))
      (f : Polynomial ((Fin d → ℂ) → ℂ))
      (hf : ∀ i, Germ.ofFun (f.coeff i) = (F.coeff i).val) :
      f.map (Germ.coeRingHom (𝓝 (0 : Fin d → ℂ))) =
        F.map (analyticGermSubring d).subtype := by
    ext i
    simpa only [Polynomial.coeff_map, Germ.coe_coeRingHom, Subring.subtype_apply] using hf i
  have heq : (b * q + c * q.derivative).map (Germ.coeRingHom (𝓝 (0 : Fin d → ℂ))) =
      (Polynomial.C Δ).map (Germ.coeRingHom (𝓝 (0 : Fin d → ℂ))) := by
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul,
      ← Polynomial.derivative_map, hmap Q q hq,
      hmap B b (fun i ↦ (hb i).2), hmap C c (fun i ↦ (hc i).2),
      Polynomial.derivative_map, ← Polynomial.map_mul, ← Polynomial.map_mul,
      ← Polynomial.map_add, hbezout]
    simp only [Polynomial.map_C, Germ.coe_coeRingHom, Subring.subtype_apply, hΔ]
  filter_upwards [adim9_polynomial_representatives_eq d _ _ heq] with w hw hne
  let ev := Pi.evalRingHom (fun _ : Fin d → ℂ ↦ ℂ) w
  have hid : b.map ev * q.map ev + c.map ev * (q.map ev).derivative =
      Polynomial.C (Δ w) := by
    simpa only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.derivative_map, Pi.evalRingHom_apply] using hw
  rw [Polynomial.separable_def']
  refine ⟨Polynomial.C (Δ w)⁻¹ * b.map ev,
    Polynomial.C (Δ w)⁻¹ * c.map ev, ?_⟩
  rw [mul_assoc, mul_assoc, ← mul_add, hid, ← Polynomial.C_mul, inv_mul_cancel₀ hne,
    Polynomial.C_1]


end AnalyticGermRSAssemblyProofsPart1Part1

namespace AnalyticGermRSAssemblyProofsPart1Part1

/-- An accumulation point has a minimal component with faithful finite parameters
of positive dimension, in every ambient dimension. -/
theorem adim9_component_parameters_at_accumulation {n : ℕ}
    (K : Set (Fin n → ℂ)) (x : Fin n → ℂ) (hxK : x ∈ K)
    (hx : AccPt x (𝓟 K)) :
    ∃ P ∈ (adim2_ideal n (adim2_germ n K x)).minimalPrimes,
      ∃ (d : ℕ) (π : (Fin n → ℂ) →L[ℂ] (Fin d → ℂ))
        (θ : AnalyticGerm d →+* (AnalyticGerm n ⧸ P)),
        0 < d ∧ d ≤ n ∧ θ.Finite ∧ Function.Injective θ ∧
        (∀ (a : AnalyticGerm d) (h : (Fin d → ℂ) → ℂ),
          AnalyticAt ℂ h 0 → Germ.ofFun h = a.val → ∀ b : AnalyticGerm n,
          Germ.ofFun (fun z ↦ h (π z)) = b.val → θ a = Ideal.Quotient.mk P b) ∧
        ringKrullDim (AnalyticGerm n ⧸ P) = (d : WithBot ℕ∞) := by
  have hproper : adim2_ideal n (adim2_germ n K x) ≠ ⊤ := by
    intro htop
    have hone : (1 : AnalyticGerm n) ∈ adim2_ideal n (adim2_germ n K x) := by
      rw [htop]
      trivial
    change ∀ᶠ z in 𝓝 (0 : Fin n → ℂ), x + z ∈ K → (1 : ℂ) = 0 at hone
    exact one_ne_zero (hone.self_of_nhds (by simpa using hxK))
  obtain ⟨P, hP⟩ := Ideal.nonempty_minimalPrimes hproper
  obtain ⟨d, π, θ, hdle, hfinite, hinj, hcomp, hdim⟩ :=
    adim5_finite_parameters n P hP.isPrime
  have hquot : ringKrullDim (AnalyticGerm n ⧸ P) = (d : WithBot ℕ∞) := by
    rw [← adim6_parameter_dimension d]
    exact hdim.symm
  have hd : 0 < d := by
    have hpos := adim9_positive_dimension_at_accumulation K x hx P hP
    rw [hquot] at hpos
    have : 1 ≤ d := by exact_mod_cast hpos
    omega
  exact ⟨P, hP, d, π, θ, hd, hdle, hfinite, hinj, hcomp, hquot⟩

end AnalyticGermRSAssemblyProofsPart1Part1

namespace AnalyticGermRSAssemblyProofsPart1Part1

theorem adim9_polynomial_roots_of_germ_dvd (d : ℕ)
    (p q : Polynomial ((Fin d → ℂ) → ℂ))
    (h : q.map (Germ.coeRingHom (𝓝 (0 : Fin d → ℂ))) ∣
      p.map (Germ.coeRingHom (𝓝 (0 : Fin d → ℂ)))) :
    ∀ᶠ w in 𝓝 (0 : Fin d → ℂ), ∀ t : ℂ,
      q.eval₂ (Pi.evalRingHom (fun _ : Fin d → ℂ ↦ ℂ) w) t = 0 →
        p.eval₂ (Pi.evalRingHom (fun _ : Fin d → ℂ ↦ ℂ) w) t = 0 := by
  obtain ⟨S, hS⟩ := h
  have hsurj : Function.Surjective (Germ.coeRingHom (R := ℂ) (𝓝 (0 : Fin d → ℂ))) :=
    Quot.mk_surjective
  obtain ⟨s, hs⟩ := Polynomial.map_surjective _ hsurj S
  have heq : p.map (Germ.coeRingHom (𝓝 (0 : Fin d → ℂ))) =
      (q * s).map (Germ.coeRingHom (𝓝 (0 : Fin d → ℂ))) := by
    rw [Polynomial.map_mul, hs, hS]
  filter_upwards [adim9_polynomial_representatives_eq d p (q * s) heq] with w hw
  intro t ht
  have := congrArg (fun a : Polynomial ℂ ↦ a.eval t) hw
  simpa only [Polynomial.eval_map, Polynomial.eval₂_mul, ht, zero_mul] using this

end AnalyticGermRSAssemblyProofsPart1Part1

end HodgeLean.Foundations
end
