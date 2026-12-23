module

public import HodgeLean.Foundations.Program.SchoenCycleCanonicalFamilyPart1

@[expose] public section

noncomputable section
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000
open Manifold Filter Topology
open scoped BigOperators ContDiff
namespace HodgeLean.Foundations.Program

variable {E C : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace C] [ChartedSpace E C] [IsManifold 𝓘(ℂ, E) ω C]

open HodgeLean.Foundations.AnalyticDivisorAlgebraic5

/-- A sufficiently small curve chart disc lies in any prescribed neighbourhood of its centre. -/
theorem s2e_curve_chart_disc_inside (hE : Module.finrank ℂ E = 1) (p : C)
    (U : Set C) (hU : U ∈ nhds p) :
    ∃ r > 0, ∀ w ∈ Metric.ball (0 : ℂ) r,
      extChartAt 𝓘(ℂ, E) p p + b4cov_lineEquiv hE w ∈ (extChartAt 𝓘(ℂ, E) p).target ∧
      (extChartAt 𝓘(ℂ, E) p).symm
        (extChartAt 𝓘(ℂ, E) p p + b4cov_lineEquiv hE w) ∈ U := by
  have hl : ContinuousAt (fun w : ℂ => extChartAt 𝓘(ℂ, E) p p + b4cov_lineEquiv hE w) 0 :=
    continuousAt_const.add (b4cov_lineEquiv hE).continuousAt
  have hc := (continuousAt_extChartAt_symm (I := 𝓘(ℂ, E)) p).comp_of_eq hl
    (by simp only [map_zero, add_zero])
  have hp : (extChartAt 𝓘(ℂ, E) p).symm
      (extChartAt 𝓘(ℂ, E) p p + b4cov_lineEquiv hE 0) = p := by
    rw [map_zero, add_zero]
    exact extChartAt_to_inv p
  have hu : ∀ᶠ w in nhds (0 : ℂ), (extChartAt 𝓘(ℂ, E) p).symm
      (extChartAt 𝓘(ℂ, E) p p + b4cov_lineEquiv hE w) ∈ U := by
    apply hc
    simpa only [Function.comp_def, hp] using hU
  have ht0 : extChartAt 𝓘(ℂ, E) p p + b4cov_lineEquiv hE 0 ∈
      (extChartAt 𝓘(ℂ, E) p).target := by
    simpa only [map_zero, add_zero] using mem_extChartAt_target (I := 𝓘(ℂ, E)) p
  exact Metric.eventually_nhds_iff_ball.mp
    ((hl.eventually ((isOpen_extChartAt_target p).mem_nhds ht0)).and hu)

/-- Distinct finitely many curve points have pairwise disjoint valid coordinate discs. -/
theorem s2e_curve_chart_discs_disjoint [T2Space C] {ι : Type} [Fintype ι]
    (hE : Module.finrank ℂ E = 1) (p : ι → C) (hp : Function.Injective p) :
    ∃ r : ι → ℝ, (∀ i, 0 < r i) ∧
      (∀ i w, w ∈ Metric.ball (0 : ℂ) (r i) →
        extChartAt 𝓘(ℂ, E) (p i) (p i) + b4cov_lineEquiv hE w ∈
          (extChartAt 𝓘(ℂ, E) (p i)).target) ∧
      Pairwise (fun i j => Disjoint
        ((fun w => (extChartAt 𝓘(ℂ, E) (p i)).symm
          (extChartAt 𝓘(ℂ, E) (p i) (p i) + b4cov_lineEquiv hE w)) '' Metric.ball 0 (r i))
        ((fun w => (extChartAt 𝓘(ℂ, E) (p j)).symm
          (extChartAt 𝓘(ℂ, E) (p j) (p j) + b4cov_lineEquiv hE w)) '' Metric.ball 0 (r j))) := by
  obtain ⟨U, hU, hsep⟩ := (Set.finite_range p).t2_separation
  have hd (i : ι) := s2e_curve_chart_disc_inside hE (p i) (U (p i))
    ((hU (p i)).2.mem_nhds (hU (p i)).1)
  choose r hr hrt using hd
  refine ⟨r, hr, fun i w hw => (hrt i w hw).1, ?_⟩
  intro i j hij
  apply (hsep (Set.mem_range_self i) (Set.mem_range_self j) (hp.ne hij)).mono
  · rintro x ⟨w, hw, rfl⟩
    exact (hrt i w hw).2
  · rintro x ⟨w, hw, rfl⟩
    exact (hrt j w hw).2

/-- Disjoint valid local root tuples of full degree recover the actual holomorphic divisor. -/
theorem s2e_holomorphic_divisor_eq_disjoint_local_tuples
    [T2Space C] [CompactSpace C] [ConnectedSpace C] {ι : Type} [Fintype ι]
    (hE : Module.finrank ℂ E = 1) (θ : b3_HolForm E C) (hθ : θ ≠ 0)
    (p : ι → C) (r : ι → ℝ) (d : ι → ℕ) (z : (i : ι) → Fin (d i) → ℂ)
    (ht : ∀ i w, w ∈ Metric.ball (0 : ℂ) (r i) →
      extChartAt 𝓘(ℂ, E) (p i) (p i) + b4cov_lineEquiv hE w ∈
        (extChartAt 𝓘(ℂ, E) (p i)).target)
    (hz : ∀ i j, z i j ∈ Metric.ball (0 : ℂ) (r i))
    (hm : ∀ i w, w ∈ Metric.ball (0 : ℂ) (r i) →
      (Fintype.card {j : Fin (d i) // z i j = w} : ℤ) = b4c_divForm (hE := hE) θ
        ((extChartAt 𝓘(ℂ, E) (p i)).symm
          (extChartAt 𝓘(ℂ, E) (p i) (p i) + b4cov_lineEquiv hE w)))
    (hd : b4c_deg (b4c_divForm (E := E) (C := C) (hE := hE) θ) = ((∑ i, d i : ℕ) : ℤ))
    (hdis : Pairwise (fun i j => Disjoint
      ((fun w => (extChartAt 𝓘(ℂ, E) (p i)).symm
        (extChartAt 𝓘(ℂ, E) (p i) (p i) + b4cov_lineEquiv hE w)) '' Metric.ball 0 (r i))
      ((fun w => (extChartAt 𝓘(ℂ, E) (p j)).symm
        (extChartAt 𝓘(ℂ, E) (p j) (p j) + b4cov_lineEquiv hE w)) '' Metric.ball 0 (r j)))) :
    b4c_divForm (hE := hE) θ = ∑ i, ∑ j, Finsupp.single
      ((extChartAt 𝓘(ℂ, E) (p i)).symm
        (extChartAt 𝓘(ℂ, E) (p i) (p i) + b4cov_lineEquiv hE (z i j))) (1 : ℤ) := by
  classical
  let g := fun i w => (extChartAt 𝓘(ℂ, E) (p i)).symm
    (extChartAt 𝓘(ℂ, E) (p i) (p i) + b4cov_lineEquiv hE w)
  have hsub (i : ι) : ↑(∑ j, Finsupp.single (g i (z i j)) (1 : ℤ)).support ⊆
      g i '' Metric.ball 0 (r i) := by
    intro x hx
    by_contra hn
    have hne : ∀ j, g i (z i j) ≠ x := fun j he => hn ⟨z i j, hz i j, he⟩
    have hzero : (∑ j, Finsupp.single (g i (z i j)) (1 : ℤ)) x = 0 := by
      simp only [Finsupp.finsetSum_apply, Finsupp.single_apply]
      exact Finset.sum_eq_zero (fun j _ => ite_eq_right (hne j))
    exact (Finsupp.mem_support_iff.mp hx) hzero
  apply s2e_effectiveDivisor_eq_cluster_sum _ (s2e_holomorphic_divisor_effective hE θ hθ)
    d hd (fun i j => g i (z i j))
  · intro i
    exact s2e_holomorphic_divisor_local_tuple_le hE θ hθ (p i) (r i) (ht i) (z i) (hz i) (hm i)
  · intro i j hij
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact Set.disjoint_left.mp (hdis hij) (hsub i hx) (hsub j hy)

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- Finitely many actual zero clusters have simultaneous analytic polynomial presentations. -/
theorem s2e_holomorphicFamily_finite_local_polynomials
    [T2Space C] [CompactSpace C] [ConnectedSpace C] {ι : Type} [Fintype ι]
    (hE : Module.finrank ℂ E = 1) {n : ℕ} (b : Fin n → b3_HolForm E C)
    (a : Fin n → ℂ) (hne : (∑ j, a j • b j : b3_HolForm E C) ≠ 0)
    (p : ι → C) (ε : ι → ℝ) (hε : ∀ i, 0 < ε i) :
    ∃ (d : ι → ℕ) (r δ : ι → ℝ) (c : (i : ι) → Fin (d i) → (Fin n → ℂ) → ℂ),
      (∀ i, (d i : ℤ) = b4c_divForm (hE := hE) (∑ j, a j • b j : b3_HolForm E C) (p i)) ∧
      (∀ i, 0 < r i ∧ r i < ε i ∧ 0 < δ i) ∧
      (∀ i w, w ∈ Metric.closedBall (0 : ℂ) (r i) →
        extChartAt 𝓘(ℂ, E) (p i) (p i) + b4cov_lineEquiv hE w ∈
          (extChartAt 𝓘(ℂ, E) (p i)).target) ∧
      (∀ i j, AnalyticOnNhd ℂ (c i j) (Metric.ball a (δ i))) ∧
      ∀ᶠ a' in nhds a,
        (∑ j, a' j • b j : b3_HolForm E C) ≠ 0 ∧
        ∀ i (z : Fin (d i) → ℂ),
          monicPoly (c i) a' = ∏ j, (Polynomial.X - Polynomial.C (z j)) →
          (∀ j, z j ∈ Metric.ball (0 : ℂ) (r i)) ∧
          ∀ w ∈ Metric.ball (0 : ℂ) (r i),
            (Fintype.card {j : Fin (d i) // z j = w} : ℤ) =
              b4c_divForm (hE := hE) (∑ j, a' j • b j : b3_HolForm E C)
                ((extChartAt 𝓘(ℂ, E) (p i)).symm
                  (extChartAt 𝓘(ℂ, E) (p i) (p i) + b4cov_lineEquiv hE w)) := by
  choose d r δ c hd hr hre hδ ht hc he using fun i =>
    s2e_holomorphicFamily_local_root_multiplicities hE b a hne (p i) (hε i)
  refine ⟨d, r, δ, c, hd, fun i => ⟨hr i, hre i, hδ i⟩, ht, hc, ?_⟩
  filter_upwards [eventually_all.mpr he, s2e_holomorphicFamily_eventually_ne_zero b a hne]
    with a' ha' hn'
  exact ⟨hn', fun i => (ha' i).2⟩

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- Simultaneous polynomial clusters covering the initial degree recover every nearby divisor. -/
theorem s2e_holomorphicFamily_cluster_divisor_presentation
    [T2Space C] [CompactSpace C] [ConnectedSpace C] {ι : Type} [Fintype ι]
    (hE : Module.finrank ℂ E = 1) {n : ℕ} (b : Fin n → b3_HolForm E C)
    (a : Fin n → ℂ) (hne : (∑ j, a j • b j : b3_HolForm E C) ≠ 0)
    (p : ι → C) (hp : Function.Injective p)
    (hsum : (∑ i, b4c_divForm (hE := hE) (∑ j, a j • b j : b3_HolForm E C) (p i)) =
      b4c_deg (b4c_divForm (E := E) (C := C) (hE := hE) (∑ j, a j • b j : b3_HolForm E C))) :
    ∃ (d : ι → ℕ) (r δ : ι → ℝ) (c : (i : ι) → Fin (d i) → (Fin n → ℂ) → ℂ),
      (∀ i, (d i : ℤ) = b4c_divForm (hE := hE) (∑ j, a j • b j : b3_HolForm E C) (p i)) ∧
      (∀ i, 0 < r i ∧ 0 < δ i) ∧
      (∀ i w, w ∈ Metric.closedBall (0 : ℂ) (r i) →
        extChartAt 𝓘(ℂ, E) (p i) (p i) + b4cov_lineEquiv hE w ∈
          (extChartAt 𝓘(ℂ, E) (p i)).target) ∧
      (∀ i j, AnalyticOnNhd ℂ (c i j) (Metric.ball a (δ i))) ∧
      ∀ᶠ a' in nhds a,
        (∑ j, a' j • b j : b3_HolForm E C) ≠ 0 ∧
        ∀ z : (i : ι) → Fin (d i) → ℂ,
          (∀ i, monicPoly (c i) a' = ∏ j, (Polynomial.X - Polynomial.C (z i j))) →
          (∀ i j, z i j ∈ Metric.ball (0 : ℂ) (r i)) ∧
          b4c_divForm (hE := hE) (∑ j, a' j • b j : b3_HolForm E C) =
            ∑ i, ∑ j, Finsupp.single
              ((extChartAt 𝓘(ℂ, E) (p i)).symm
                (extChartAt 𝓘(ℂ, E) (p i) (p i) + b4cov_lineEquiv hE (z i j))) (1 : ℤ) := by
  obtain ⟨ε, hε, _, hsep⟩ := s2e_curve_chart_discs_disjoint hE p hp
  obtain ⟨d, r, δ, c, hd, hr, ht, hc, he⟩ :=
    s2e_holomorphicFamily_finite_local_polynomials hE b a hne p ε hε
  refine ⟨d, r, δ, c, hd, fun i => ⟨(hr i).1, (hr i).2.2⟩, ht, hc, ?_⟩
  filter_upwards [he] with a' ha'
  refine ⟨ha'.1, fun z hz => ?_⟩
  have hzi : ∀ i j, z i j ∈ Metric.ball (0 : ℂ) (r i) :=
    fun i => (ha'.2 i (z i) (hz i)).1
  refine ⟨hzi, ?_⟩
  have hdeg : b4c_deg (b4c_divForm (E := E) (C := C) (hE := hE)
      (∑ j, a' j • b j : b3_HolForm E C)) = ((∑ i, d i : ℕ) : ℤ) := by
    rw [s2e_holomorphic_divisor_degree hE _ ha'.1,
      ← s2e_holomorphic_divisor_degree hE _ hne, ← hsum]
    rw [Nat.cast_sum]
    exact Finset.sum_congr rfl (fun i _ => (hd i).symm)
  apply s2e_holomorphic_divisor_eq_disjoint_local_tuples hE _ ha'.1 p r d z
    (fun i w hw => ht i w (Metric.ball_subset_closedBall hw)) hzi
    (fun i => (ha'.2 i (z i) (hz i)).2) hdeg
  intro i j hij
  exact (hsep hij).mono
    (Set.image_mono (Metric.ball_subset_ball (hr i).2.1.le))
    (Set.image_mono (Metric.ball_subset_ball (hr j).2.1.le))

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The actual initial canonical support supplies a simultaneous presentation of nearby divisors. -/
theorem s2e_holomorphicFamily_support_divisor_presentation
    [T2Space C] [CompactSpace C] [ConnectedSpace C]
    (hE : Module.finrank ℂ E = 1) {n : ℕ} (b : Fin n → b3_HolForm E C)
    (a : Fin n → ℂ) (hne : (∑ j, a j • b j : b3_HolForm E C) ≠ 0) :
    let D := b4c_divForm (E := E) (C := C) (hE := hE) (∑ j, a j • b j : b3_HolForm E C)
    ∃ (d : D.support → ℕ) (r δ : D.support → ℝ) (c : (i : D.support) → Fin (d i) → (Fin n → ℂ) → ℂ),
      (∀ i, (d i : ℤ) = b4c_divForm (hE := hE) (∑ j, a j • b j : b3_HolForm E C) (i : C)) ∧
      (∀ i, 0 < r i ∧ 0 < δ i) ∧
      (∀ i w, w ∈ Metric.closedBall (0 : ℂ) (r i) →
        extChartAt 𝓘(ℂ, E) (i : C) (i : C) + b4cov_lineEquiv hE w ∈
          (extChartAt 𝓘(ℂ, E) (i : C)).target) ∧
      (∀ i j, AnalyticOnNhd ℂ (c i j) (Metric.ball a (δ i))) ∧
      ∀ᶠ a' in nhds a,
        (∑ j, a' j • b j : b3_HolForm E C) ≠ 0 ∧
        ∀ z : (i : D.support) → Fin (d i) → ℂ,
          (∀ i, monicPoly (c i) a' = ∏ j, (Polynomial.X - Polynomial.C (z i j))) →
          (∀ i j, z i j ∈ Metric.ball (0 : ℂ) (r i)) ∧
          b4c_divForm (hE := hE) (∑ j, a' j • b j : b3_HolForm E C) =
            ∑ i : D.support, ∑ j : Fin (d i), Finsupp.single
              ((extChartAt 𝓘(ℂ, E) (i : C)).symm
                (extChartAt 𝓘(ℂ, E) (i : C) (i : C) + b4cov_lineEquiv hE (z i j))) (1 : ℤ) := by
  dsimp only
  let D := b4c_divForm (E := E) (C := C) (hE := hE) (∑ j, a j • b j : b3_HolForm E C)
  apply s2e_holomorphicFamily_cluster_divisor_presentation hE b a hne
    (fun i : D.support => (i : C)) Subtype.val_injective
  change (∑ i : D.support, D i) = b4c_deg D
  simp [b4c_deg, Finsupp.sum, Finset.sum_attach]

/-- Simultaneous monic cluster equations have nonempty finite exact-tuple fibres. -/
theorem s2e_monic_cluster_rootTuples_finite_nonempty {ι : Type} [Fintype ι] {n : ℕ}
    (d : ι → ℕ) (c : (i : ι) → Fin (d i) → (Fin n → ℂ) → ℂ) (a : Fin n → ℂ) :
    Set.Finite {z : (i : ι) → Fin (d i) → ℂ |
      ∀ i, monicPoly (c i) a = ∏ j, (Polynomial.X - Polynomial.C (z i j))} ∧
    ∃ z : (i : ι) → Fin (d i) → ℂ,
      ∀ i, monicPoly (c i) a = ∏ j, (Polynomial.X - Polynomial.C (z i j)) := by
  classical
  have hf : (Set.univ.pi (fun i => {z : Fin (d i) → ℂ |
      monicPoly (c i) a = ∏ j, (Polynomial.X - Polynomial.C (z j))})).Finite :=
    Set.Finite.pi fun i => s2e_polynomial_root_tuples_finite _ (spec_monicPoly_aux (c i) a).1.ne_zero
  refine ⟨hf.subset (fun z hz i _ => hz i), ?_⟩
  choose z hz using fun i => s2e_monic_polynomial_exists_root_tuple (monicPoly (c i) a)
    (spec_monicPoly_aux (c i) a).1 (spec_monicPoly_aux (c i) a).2.1
  exact ⟨z, hz⟩

/-- Finite simultaneous local analytic conditions are locally analytic. -/
theorem s2e_analyticNear_finite_inter {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {ι : Type} [Fintype ι] (S : ι → Set V) (x : V)
    (hS : ∀ i, HodgeLean.Foundations.Analytic.anf_IsAnalyticNear (S i) x) :
    HodgeLean.Foundations.Analytic.anf_IsAnalyticNear (⋂ i, S i) x := by
  classical
  choose U hU hx κ hκ g hg he using hS
  letI : ∀ i, Finite (κ i) := hκ
  refine ⟨⋂ i, U i, isOpen_iInter_of_finite hU, Set.mem_iInter.mpr hx,
    (i : ι) × κ i, inferInstance, (fun j => g j.1 j.2), ?_, ?_⟩
  · intro j y hy
    exact hg j.1 j.2 y (Set.mem_iInter.mp hy j.1)
  · intro y hy
    constructor
    · intro h j
      exact (he j.1 y (Set.mem_iInter.mp hy j.1)).mp (Set.mem_iInter.mp h j.1) j.2
    · intro h
      apply Set.mem_iInter.mpr
      intro i
      exact (he i y (Set.mem_iInter.mp hy i)).mpr (fun j => h ⟨i, j⟩)

/-- The simultaneous monic root-cluster incidence is locally analytic at every tuple. -/
theorem s2e_monic_cluster_incidence_analytic {ι : Type} [Fintype ι] {n : ℕ}
    (d : ι → ℕ) (c : (i : ι) → Fin (d i) → (Fin n → ℂ) → ℂ) (a : Fin n → ℂ)
    (hc : ∀ i j, AnalyticAt ℂ (c i j) a) (z : (i : ι) → Fin (d i) → ℂ) :
    HodgeLean.Foundations.Analytic.anf_IsAnalyticNear
      {az : (Fin n → ℂ) × ((i : ι) → Fin (d i) → ℂ) |
        ∀ i, monicPoly (c i) az.1 = ∏ j, (Polynomial.X - Polynomial.C (az.2 i j))} (a, z) := by
  let S := fun i : ι => {az : (Fin n → ℂ) × ((j : ι) → Fin (d j) → ℂ) |
    monicPoly (c i) az.1 = ∏ j, (Polynomial.X - Polynomial.C (az.2 i j))}
  have hi : ∀ i, HodgeLean.Foundations.Analytic.anf_IsAnalyticNear (S i) (a, z) := by
    intro i
    let φ := fun az : (Fin n → ℂ) × ((j : ι) → Fin (d j) → ℂ) => (az.1, az.2 i)
    have hφ : ∀ az, AnalyticAt ℂ φ az := by
      intro az
      have hp : AnalyticAt ℂ
          (fun az : (Fin n → ℂ) × ((j : ι) → Fin (d j) → ℂ) => az.2 i) az :=
        ((ContinuousLinearMap.proj i : ((j : ι) → Fin (d j) → ℂ) →L[ℂ] (Fin (d i) → ℂ)).analyticAt az.2).comp_of_eq
          analyticAt_snd rfl
      exact analyticAt_fst.prod hp
    exact ((s2e_monic_rootTuple_analytic_cover (c i) a (hc i)).1 (z i)).preimage hφ (y₀ := (a, z))
  have hh := s2e_analyticNear_finite_inter S (a, z) hi
  apply hh.congr
  exact Filter.Eventually.of_forall (fun az => by simp only [Set.mem_iInter, S, Set.mem_ofPred_eq])

/-- Analytic evaluation coordinates can be appended to any locally analytic incidence. -/
theorem s2e_analytic_incidence_evaluation_graph {n b : ℕ} {V : Type}
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    (A : Set ((Fin n → ℂ) × V)) (a : Fin n → ℂ) (z : V)
    (hA : HodgeLean.Foundations.Analytic.anf_IsAnalyticNear A (a, z))
    (F : V → (Fin b → ℂ)) (hF : AnalyticAt ℂ F z) (y : Fin b → ℂ) :
    HodgeLean.Foundations.Analytic.anf_IsAnalyticNear
      {p : ((Fin n → ℂ) × (Fin b → ℂ)) × V | (p.1.1, p.2) ∈ A ∧ F p.2 = p.1.2}
      ((a, y), z) := by
  let φ := fun p : ((Fin n → ℂ) × (Fin b → ℂ)) × V => (p.1.1, p.2)
  have hφ : ∀ p, AnalyticAt ℂ φ p := fun p => (analyticAt_fst.comp analyticAt_fst).prod analyticAt_snd
  have hi := hA.preimage hφ (y₀ := ((a, y), z))
  obtain ⟨U, hVo, hVp, κ, hκ, g, hg, he⟩ := hi
  letI : Finite κ := hκ
  let G := fun j : Fin b => fun p : ((Fin n → ℂ) × (Fin b → ℂ)) × V =>
    F p.2 j - p.1.2 j
  have hG : ∀ j, AnalyticAt ℂ (G j) ((a, y), z) := by
    intro j
    have hl : AnalyticAt ℂ (fun p : ((Fin n → ℂ) × (Fin b → ℂ)) × V =>
        F p.2 j) ((a, y), z) :=
      (analyticAt_pi_iff.mp hF j).comp_of_eq analyticAt_snd rfl
    have hm : AnalyticAt ℂ (fun p : ((Fin n → ℂ) × (Fin b → ℂ)) × V =>
        p.1.2) ((a, y), z) := analyticAt_snd.comp analyticAt_fst
    have hr : AnalyticAt ℂ (fun p : ((Fin n → ℂ) × (Fin b → ℂ)) × V =>
        p.1.2 j) ((a, y), z) :=
      ((ContinuousLinearMap.proj j : (Fin b → ℂ) →L[ℂ] ℂ).analyticAt y).comp_of_eq hm rfl
    exact hl.sub hr
  have hall : ∀ᶠ p in nhds ((a, y), z), ∀ j, AnalyticAt ℂ (G j) p :=
    eventually_all.2 fun j => (hG j).eventually_analyticAt
  obtain ⟨W, hWsub, hWo, hWp⟩ := eventually_nhds_iff.mp hall
  refine ⟨U ∩ W, hVo.inter hWo, ⟨hVp, hWp⟩, κ ⊕ Fin b, inferInstance,
    Sum.elim g G, ?_, ?_⟩
  · intro j p hp
    cases j with
    | inl j => exact hg j p hp.1
    | inr j => exact hWsub p hp.2 j
  · intro p hp
    have hh := he p hp.1
    change ((p.1.1, p.2) ∈ A) ↔ _ at hh
    constructor
    · rintro ⟨hq', hF'⟩ j
      cases j with
      | inl j => exact hh.mp hq' j
      | inr j => exact sub_eq_zero.mpr (congrFun hF' j)
    · intro h
      refine ⟨hh.mpr (fun j => h (Sum.inl j)), ?_⟩
      funext j
      exact sub_eq_zero.mp (h (Sum.inr j))

/-- Finite analytic fibres can be eliminated after a continuous linear choice of coordinates. -/
theorem s2e_analytic_finite_projection_in_coordinates {B V : Type}
    [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup V] [NormedSpace ℂ V] {k : ℕ}
    (e : V ≃L[ℂ] (Fin k → ℂ)) (A : Set (B × V)) (y : B) (z : V)
    (hA : HodgeLean.Foundations.Analytic.anf_IsAnalyticNear A (y, z))
    (hz : (y, z) ∈ A) (hfin : Set.Finite {w : V | (y, w) ∈ A}) :
    ∃ ρ > 0, ∀ ε, 0 < ε → ε ≤ ρ →
      HodgeLean.Foundations.Analytic.anf_IsAnalyticNear
        {y' : B | ∃ w : V, dist (e w) (e z) < ε ∧ (y', w) ∈ A} y := by
  let φ := fun p : B × (Fin k → ℂ) => (p.1, e.symm p.2)
  let A' := φ ⁻¹' A
  have hφ : ∀ p, AnalyticAt ℂ φ p := by
    intro p
    exact analyticAt_fst.prod (e.symm.analyticAt p.2 |>.comp_of_eq analyticAt_snd rfl)
  have ha : HodgeLean.Foundations.Analytic.anf_IsAnalyticNear A (φ (y, e z)) := by
    simpa only [φ, ContinuousLinearEquiv.symm_apply_apply] using hA
  have ha' : HodgeLean.Foundations.Analytic.anf_IsAnalyticNear A' (y, e z) :=
    ha.preimage hφ (y₀ := (y, e z))
  have hf : Set.Finite {u : Fin k → ℂ | (y, u) ∈ A'} := by
    change Set.Finite (e.symm ⁻¹' {w : V | (y, w) ∈ A})
    exact Set.Finite.preimage e.symm.injective.injOn hfin
  have hz' : e z ∈ {u : Fin k → ℂ | (y, u) ∈ A'} := by
    change (y, e.symm (e z)) ∈ A
    simpa only [ContinuousLinearEquiv.symm_apply_apply] using hz
  obtain ⟨r, hr, hiso⟩ := Metric.exists_ball_inter_eq_singleton_of_mem_discrete hf.isDiscrete hz'
  have hi : ∃ r > 0, ∀ u, dist u (e z) < r → (y, u) ∈ A' → u = e z := by
    refine ⟨r, hr, fun u hu hua => ?_⟩
    have hm : u ∈ Metric.ball (e z) r ∩ {u | (y, u) ∈ A'} := ⟨hu, hua⟩
    rw [hiso] at hm
    exact hm
  obtain ⟨ρ, hρ, he⟩ := HodgeLean.Foundations.Analytic.anf_eliminate k ha' hi
  refine ⟨ρ, hρ, fun ε hε hερ => (he ε hε hερ).congr ?_⟩
  apply Filter.Eventually.of_forall
  intro y'
  constructor
  · rintro ⟨u, hu, hua⟩
    exact ⟨e.symm u, by simpa only [ContinuousLinearEquiv.apply_symm_apply] using hu, hua⟩
  · rintro ⟨w, hw, hwa⟩
    refine ⟨e w, hw, ?_⟩
    simpa only [A', φ, Set.mem_preimage, ContinuousLinearEquiv.symm_apply_apply] using hwa

/-- Simultaneous monic clusters have locally analytic evaluation images after fibre elimination. -/
theorem s2e_monic_cluster_evaluation_image_analytic {ι : Type} [Fintype ι] {n b k : ℕ}
    (d : ι → ℕ) (c : (i : ι) → Fin (d i) → (Fin n → ℂ) → ℂ) (a : Fin n → ℂ)
    (hc : ∀ i j, AnalyticAt ℂ (c i j) a)
    (e : ((i : ι) → Fin (d i) → ℂ) ≃L[ℂ] (Fin k → ℂ))
    (F : ((i : ι) → Fin (d i) → ℂ) → (Fin b → ℂ))
    (z : (i : ι) → Fin (d i) → ℂ)
    (hz : ∀ i, monicPoly (c i) a = ∏ j, (Polynomial.X - Polynomial.C (z i j)))
    (hF : AnalyticAt ℂ F z) :
    ∃ ρ > 0, ∀ ε, 0 < ε → ε ≤ ρ →
      HodgeLean.Foundations.Analytic.anf_IsAnalyticNear
        {ay : (Fin n → ℂ) × (Fin b → ℂ) | ∃ w : (i : ι) → Fin (d i) → ℂ,
          dist (e w) (e z) < ε ∧
          (∀ i, monicPoly (c i) ay.1 = ∏ j, (Polynomial.X - Polynomial.C (w i j))) ∧
          F w = ay.2} (a, F z) := by
  have hA := s2e_monic_cluster_incidence_analytic d c a hc z
  have hg := s2e_analytic_incidence_evaluation_graph _ a z hA F hF (F z)
  apply s2e_analytic_finite_projection_in_coordinates e _ (a, F z) z hg ⟨hz, rfl⟩
  exact (s2e_monic_cluster_rootTuples_finite_nonempty d c a).1.subset (fun w hw => hw.1)

/-- All exact tuples of finitely many centred monic clusters are uniformly small nearby. -/
theorem s2e_monic_cluster_rootTuples_eventually_small {ι : Type} [Fintype ι] {n : ℕ}
    (d : ι → ℕ) (c : (i : ι) → Fin (d i) → (Fin n → ℂ) → ℂ)
    (hc : ∀ i j, ContinuousAt (c i j) 0) (hc0 : ∀ i j, c i j 0 = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ a in nhds (0 : Fin n → ℂ), ∀ z : (i : ι) → Fin (d i) → ℂ,
      (∀ i, monicPoly (c i) a = ∏ j, (Polynomial.X - Polynomial.C (z i j))) →
      dist z 0 < ε := by
  have he := eventually_all.mpr (fun i =>
    s2e_monic_rootTuples_eventually_small (c i) (hc i) (hc0 i) hε)
  filter_upwards [he] with a ha z hz
  rw [dist_zero_right, pi_norm_lt_iff hε]
  intro i
  simpa only [dist_zero_right] using ha i (z i) (hz i)

/-- The full evaluation relation of simultaneous centred monic clusters is locally analytic. -/
theorem s2e_monic_cluster_evaluation_relation_analytic {ι : Type} [Fintype ι] {n b : ℕ}
    (d : ι → ℕ) (c : (i : ι) → Fin (d i) → (Fin n → ℂ) → ℂ)
    (hc : ∀ i j, AnalyticAt ℂ (c i j) 0) (hc0 : ∀ i j, c i j 0 = 0)
    (F : ((i : ι) → Fin (d i) → ℂ) → (Fin b → ℂ)) (hF : AnalyticAt ℂ F 0) :
    HodgeLean.Foundations.Analytic.anf_IsAnalyticNear
      {ay : (Fin n → ℂ) × (Fin b → ℂ) | ∃ z : (i : ι) → Fin (d i) → ℂ,
        (∀ i, monicPoly (c i) ay.1 = ∏ j, (Polynomial.X - Polynomial.C (z i j))) ∧
        F z = ay.2} (0, F 0) := by
  let V := (i : ι) → Fin (d i) → ℂ
  let e : V ≃L[ℂ] (Fin (Module.finrank ℂ V) → ℂ) :=
    (Module.finBasis ℂ V).equivFun.toContinuousLinearEquiv
  have hz : ∀ i, monicPoly (c i) 0 =
      ∏ j, (Polynomial.X - Polynomial.C ((0 : V) i j)) := by
    intro i
    simp [monicPoly, hc0, V]
  obtain ⟨ρ, hρ, hproj⟩ := s2e_monic_cluster_evaluation_image_analytic d c 0 hc e F 0 hz hF
  have he : ∀ᶠ z : V in nhds 0, e z ∈ Metric.ball (e 0) ρ :=
    (e.continuous.tendsto 0).eventually (Metric.ball_mem_nhds (e 0) hρ)
  obtain ⟨δ, hδ, hδe⟩ := Metric.eventually_nhds_iff_ball.mp he
  have hs := s2e_monic_cluster_rootTuples_eventually_small d c
    (fun i j => (hc i j).continuousAt) hc0 hδ
  have hall : ∀ᶠ ay : (Fin n → ℂ) × (Fin b → ℂ) in nhds (0, F 0),
      ∀ z : V, (∀ i, monicPoly (c i) ay.1 =
        ∏ j, (Polynomial.X - Polynomial.C (z i j))) → dist z 0 < δ :=
    (continuous_fst.tendsto (0, F 0)).eventually hs
  apply (hproj ρ hρ le_rfl).congr
  filter_upwards [hall] with ay hay
  constructor
  · rintro ⟨z, _, hz, hy⟩
    exact ⟨z, hz, hy⟩
  · rintro ⟨z, hz, hy⟩
    exact ⟨z, hδe z (hay z hz), hz, hy⟩


/-- Independent permutations of clusters preserve evaluation of every exact presentation. -/
theorem s2e_cluster_symmetric_evaluation_eq {ι : Type} (d : ι → ℕ) {T : Type*}
    (F : ((i : ι) → Fin (d i) → ℂ) → T)
    (hF : ∀ z (σ : (i : ι) → Equiv.Perm (Fin (d i))),
      F (fun i j => z i (σ i j)) = F z)
    (z w : (i : ι) → Fin (d i) → ℂ)
    (h : ∀ i, (∏ j, (Polynomial.X - Polynomial.C (z i j))) =
      ∏ j, (Polynomial.X - Polynomial.C (w i j))) : F z = F w := by
  have hp : ∀ i, ∃ σ : Equiv.Perm (Fin (d i)), ∀ j, w i (σ j) = z i j := by
    intro i
    have hr (v : Fin (d i) → ℂ) :
        (∏ j, (Polynomial.X - Polynomial.C (v j))).roots = (List.ofFn v : Multiset ℂ) := by
      simpa only [Multiset.map_coe, Multiset.prod_coe, List.map_ofFn,
        Function.comp_def, List.prod_ofFn] using
        Polynomial.roots_multiset_prod_X_sub_C (List.ofFn v : Multiset ℂ)
    exact s2e_tuple_permutation_of_multiset_eq (z i) (w i)
      ((hr (z i)).symm.trans ((congrArg Polynomial.roots (h i)).trans (hr (w i))))
  choose σ hσ using hp
  have hz : z = fun i j => w i (σ i j) := funext (fun i => funext (fun j => (hσ i j).symm))
  rw [hz]
  exact hF w σ


/-- Evaluation of exact centred cluster presentations gives an analytic graph. -/
theorem s2e_monic_cluster_graph_analytic {ι : Type} [Fintype ι] {n b : ℕ}
    (d : ι → ℕ) (c : (i : ι) → Fin (d i) → (Fin n → ℂ) → ℂ)
    (hc : ∀ i j, AnalyticAt ℂ (c i j) 0) (hc0 : ∀ i j, c i j 0 = 0)
    (F : ((i : ι) → Fin (d i) → ℂ) → (Fin b → ℂ)) (hF : AnalyticAt ℂ F 0)
    (g : (Fin n → ℂ) → (Fin b → ℂ))
    (hg : ∀ᶠ a in nhds (0 : Fin n → ℂ), ∀ z, (∀ i, monicPoly (c i) a =
      ∏ j, (Polynomial.X - Polynomial.C (z i j))) → F z = g a) :
    HodgeLean.Foundations.Analytic.anf_IsAnalyticNear
      {ay : (Fin n → ℂ) × (Fin b → ℂ) | g ay.1 = ay.2} (0, g 0) := by
  have hz : ∀ i, monicPoly (c i) 0 =
      ∏ j, (Polynomial.X - Polynomial.C ((0 : (i : ι) → Fin (d i) → ℂ) i j)) := by
    intro i
    simp [monicPoly, hc0]
  rw [← hg.self_of_nhds 0 hz]
  apply (s2e_monic_cluster_evaluation_relation_analytic d c hc hc0 F hF).congr
  have he := (continuous_fst.tendsto (0, F 0)).eventually hg
  filter_upwards [he] with ay hay
  constructor
  · rintro ⟨z, hz, hy⟩
    exact (hay z hz).symm.trans hy
  · intro hy
    obtain ⟨z, hz⟩ := (s2e_monic_cluster_rootTuples_finite_nonempty d c ay.1).2
    exact ⟨z, hz, (hay z hz).trans hy⟩


/-- Exact centred cluster evaluation is continuous through simultaneous collisions. -/
theorem s2e_monic_cluster_evaluation_continuousAt {ι : Type} [Fintype ι] {n : ℕ}
    {T : Type*} [TopologicalSpace T]
    (d : ι → ℕ) (c : (i : ι) → Fin (d i) → (Fin n → ℂ) → ℂ)
    (hc : ∀ i j, ContinuousAt (c i j) 0) (hc0 : ∀ i j, c i j 0 = 0)
    (F : ((i : ι) → Fin (d i) → ℂ) → T) (hF : ContinuousAt F 0)
    (g : (Fin n → ℂ) → T)
    (hg : ∀ᶠ a in nhds (0 : Fin n → ℂ), ∀ z,
      (∀ i, monicPoly (c i) a = ∏ j, (Polynomial.X - Polynomial.C (z i j))) →
      F z = g a) : ContinuousAt g 0 := by
  let R := fun a : Fin n → ℂ =>
    (s2e_monic_cluster_rootTuples_finite_nonempty d c a).2.choose
  have hR (a : Fin n → ℂ) : ∀ i, monicPoly (c i) a =
      ∏ j, (Polynomial.X - Polynomial.C (R a i j)) :=
    (s2e_monic_cluster_rootTuples_finite_nonempty d c a).2.choose_spec
  have ht : Tendsto R (nhds 0) (nhds 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [s2e_monic_cluster_rootTuples_eventually_small d c hc hc0 hε] with a ha
    exact ha (R a) (hR a)
  have hz : ∀ i, monicPoly (c i) 0 =
      ∏ j, (Polynomial.X - Polynomial.C ((0 : (i : ι) → Fin (d i) → ℂ) i j)) := by
    intro i
    simp [monicPoly, hc0]
  change Tendsto g (nhds 0) (nhds (g 0))
  rw [← hg.self_of_nhds 0 hz]
  apply (hF.tendsto.comp ht).congr'
  filter_upwards [hg] with a ha
  exact ha (R a) (hR a)


/-- Full order at the chart origin forces every lower monic coefficient to vanish. -/
theorem s2e_monic_coefficients_zero_of_full_order {n d : ℕ}
    (c : Fin d → (Fin n → ℂ) → ℂ) (a : Fin n → ℂ)
    (horder : analyticOrderAt (fun w => (monicPoly c a).eval w) 0 = (d : ℕ∞)) :
    ∀ j, c j a = 0 := by
  classical
  obtain ⟨z, hz⟩ := s2e_monic_polynomial_exists_root_tuple (monicPoly c a)
    (spec_monicPoly_aux c a).1 (spec_monicPoly_aux c a).2.1
  have hcard : Fintype.card {j : Fin d // z j = 0} = d := by
    have h := (s2e_rootTuple_analytic_order (monicPoly c a) z hz 0).symm.trans horder
    exact_mod_cast h
  have hu : {j : Fin d | z j = 0} = Set.univ := by
    apply (set_fintype_card_eq_univ_iff _).mp
    change Fintype.card {j : Fin d // z j = 0} = Fintype.card (Fin d)
    simpa only [Fintype.card_fin] using hcard
  have hz0 : z = 0 := by
    funext j
    have hj : j ∈ {j : Fin d | z j = 0} := by rw [hu]; trivial
    exact hj
  have hq : monicPoly c a = Polynomial.X ^ d := by
    simpa [hz0] using hz
  intro j
  have he := congrArg (fun q : Polynomial ℂ => q.coeff (j : ℕ)) hq
  simpa [gaga5b_coeff_monicPoly, ne_of_lt j.isLt, ← Fin.ext_iff] using he


/-- Actual local canonical polynomials are centred at their initial zero. -/
theorem s2e_holomorphicFamily_centred_local_polynomial
    [T2Space C] [CompactSpace C] [ConnectedSpace C]
    (hE : Module.finrank ℂ E = 1) {n : ℕ} (b : Fin n → b3_HolForm E C)
    (a : Fin n → ℂ) (hne : (∑ i, a i • b i : b3_HolForm E C) ≠ 0)
    (p : C) {ε : ℝ} (hε : 0 < ε) :
    ∃ (d : ℕ) (r δ : ℝ) (c : Fin d → (Fin n → ℂ) → ℂ),
      (d : ℤ) = b4c_divForm (hE := hE) (∑ i, a i • b i : b3_HolForm E C) p ∧
      0 < r ∧ r < ε ∧ 0 < δ ∧
      (∀ z ∈ Metric.closedBall (0 : ℂ) r,
        extChartAt 𝓘(ℂ, E) p p + b4cov_lineEquiv hE z ∈
          (extChartAt 𝓘(ℂ, E) p).target) ∧
      (∀ j, AnalyticOnNhd ℂ (c j) (Metric.ball a δ)) ∧
      (∀ j, c j a = 0) ∧
      (∀ᶠ a' in 𝓝 a,
        (∑ i, a' i • b i : b3_HolForm E C) ≠ 0 ∧
        (∀ z, HodgeLean.Foundations.AnalyticDivisorAlgebraic4.monicInLast c (a', z) = 0 →
          z ∈ Metric.ball (0 : ℂ) r) ∧
        ∀ z ∈ Metric.ball (0 : ℂ) r, ∃ e : ℕ,
          analyticOrderAt
            (fun w => HodgeLean.Foundations.AnalyticDivisorAlgebraic4.monicInLast c (a', w)) z = e ∧
          (e : ℤ) = b4c_divForm (hE := hE) (∑ i, a' i • b i : b3_HolForm E C)
            ((extChartAt 𝓘(ℂ, E) p).symm
              (extChartAt 𝓘(ℂ, E) p p + b4cov_lineEquiv hE z))) := by
  obtain ⟨d, r, δ, c, hD, hr, hrε, hδ, ht, hc, hrest⟩ :=
    s2e_holomorphicFamily_local_polynomial hE b a hne p hε
  have hc0 : ∀ j, c j a = 0 := by
    apply s2e_monic_coefficients_zero_of_full_order c a
    obtain ⟨e, he, hdiv⟩ := hrest.self_of_nhds.2.2 0 (Metric.mem_ball_self hr)
    have heD : (e : ℤ) = (d : ℤ) := by
      simpa only [map_zero, add_zero, extChartAt_to_inv] using hdiv.trans
        (by simpa only [map_zero, add_zero, extChartAt_to_inv] using hD.symm)
    have hed : e = d := by exact_mod_cast heD
    have heval : (fun w => (monicPoly c a).eval w) =
        (fun w => HodgeLean.Foundations.AnalyticDivisorAlgebraic4.monicInLast c (a, w)) :=
      funext (spec_monicPoly_aux c a).2.2
    rw [heval, he, hed]
  exact ⟨d, r, δ, c, hD, hr, hrε, hδ, ht, hc, hc0, hrest⟩

/-- Centred local root tuples retain the actual nearby canonical multiplicities. -/
theorem s2e_holomorphicFamily_centred_local_root_multiplicities
    [T2Space C] [CompactSpace C] [ConnectedSpace C]
    (hE : Module.finrank ℂ E = 1) {n : ℕ} (b : Fin n → b3_HolForm E C)
    (a : Fin n → ℂ) (hne : (∑ i, a i • b i : b3_HolForm E C) ≠ 0)
    (p : C) {ε : ℝ} (hε : 0 < ε) :
    ∃ (d : ℕ) (r δ : ℝ) (c : Fin d → (Fin n → ℂ) → ℂ),
      (d : ℤ) = b4c_divForm (hE := hE) (∑ i, a i • b i : b3_HolForm E C) p ∧
      0 < r ∧ r < ε ∧ 0 < δ ∧
      (∀ w ∈ Metric.closedBall (0 : ℂ) r,
        extChartAt 𝓘(ℂ, E) p p + b4cov_lineEquiv hE w ∈
          (extChartAt 𝓘(ℂ, E) p).target) ∧
      (∀ j, AnalyticOnNhd ℂ (c j) (Metric.ball a δ)) ∧
      (∀ j, c j a = 0) ∧
      ∀ᶠ a' in nhds a,
        (∑ i, a' i • b i : b3_HolForm E C) ≠ 0 ∧
        ∀ z : Fin d → ℂ, monicPoly c a' = ∏ i, (Polynomial.X - Polynomial.C (z i)) →
          (∀ i, z i ∈ Metric.ball (0 : ℂ) r) ∧
          ∀ w ∈ Metric.ball (0 : ℂ) r,
            (Fintype.card {i : Fin d // z i = w} : ℤ) =
              b4c_divForm (hE := hE) (∑ i, a' i • b i : b3_HolForm E C)
                ((extChartAt 𝓘(ℂ, E) p).symm
                  (extChartAt 𝓘(ℂ, E) p p + b4cov_lineEquiv hE w)) := by
  obtain ⟨d, r, δ, c, hd, hr, hrε, hδ, ht, hc, hc0, he⟩ :=
    s2e_holomorphicFamily_centred_local_polynomial hE b a hne p hε
  refine ⟨d, r, δ, c, hd, hr, hrε, hδ, ht, hc, hc0, ?_⟩
  filter_upwards [he] with a' ha'
  refine ⟨ha'.1, fun z hz => ⟨?_, ?_⟩⟩
  · intro i
    apply ha'.2.1
    rw [← (spec_monicPoly_aux c a').2.2, hz]
    simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_self (z i))
  · intro w hw
    obtain ⟨m, hm, hdiv⟩ := ha'.2.2 w hw
    have hfun : (fun v => (monicPoly c a').eval v) =
        fun v => HodgeLean.Foundations.AnalyticDivisorAlgebraic4.monicInLast c (a', v) :=
      funext (spec_monicPoly_aux c a').2.2
    have hcount := s2e_rootTuple_analytic_order (monicPoly c a') z hz w
    rw [hfun, hm] at hcount
    have hnat : m = Fintype.card {i : Fin d // z i = w} := by exact_mod_cast hcount
    rw [← hnat]
    exact hdiv

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- Finite canonical clusters have simultaneous centred analytic polynomial presentations. -/
theorem s2e_holomorphicFamily_finite_centred_local_polynomials
    [T2Space C] [CompactSpace C] [ConnectedSpace C] {ι : Type} [Fintype ι]
    (hE : Module.finrank ℂ E = 1) {n : ℕ} (b : Fin n → b3_HolForm E C)
    (a : Fin n → ℂ) (hne : (∑ j, a j • b j : b3_HolForm E C) ≠ 0)
    (p : ι → C) (ε : ι → ℝ) (hε : ∀ i, 0 < ε i) :
    ∃ (d : ι → ℕ) (r δ : ι → ℝ) (c : (i : ι) → Fin (d i) → (Fin n → ℂ) → ℂ),
      (∀ i, (d i : ℤ) = b4c_divForm (hE := hE) (∑ j, a j • b j : b3_HolForm E C) (p i)) ∧
      (∀ i, 0 < r i ∧ r i < ε i ∧ 0 < δ i) ∧
      (∀ i w, w ∈ Metric.closedBall (0 : ℂ) (r i) →
        extChartAt 𝓘(ℂ, E) (p i) (p i) + b4cov_lineEquiv hE w ∈
          (extChartAt 𝓘(ℂ, E) (p i)).target) ∧
      (∀ i j, AnalyticOnNhd ℂ (c i j) (Metric.ball a (δ i))) ∧
      (∀ i j, c i j a = 0) ∧
      ∀ᶠ a' in nhds a,
        (∑ j, a' j • b j : b3_HolForm E C) ≠ 0 ∧
        ∀ i (z : Fin (d i) → ℂ),
          monicPoly (c i) a' = ∏ j, (Polynomial.X - Polynomial.C (z j)) →
          (∀ j, z j ∈ Metric.ball (0 : ℂ) (r i)) ∧
          ∀ w ∈ Metric.ball (0 : ℂ) (r i),
            (Fintype.card {j : Fin (d i) // z j = w} : ℤ) =
              b4c_divForm (hE := hE) (∑ j, a' j • b j : b3_HolForm E C)
                ((extChartAt 𝓘(ℂ, E) (p i)).symm
                  (extChartAt 𝓘(ℂ, E) (p i) (p i) + b4cov_lineEquiv hE w)) := by
  choose d r δ c hd hr hre hδ ht hc hc0 he using fun i =>
    s2e_holomorphicFamily_centred_local_root_multiplicities hE b a hne (p i) (hε i)
  refine ⟨d, r, δ, c, hd, fun i => ⟨hr i, hre i, hδ i⟩, ht, hc, hc0, ?_⟩
  filter_upwards [eventually_all.mpr he, s2e_holomorphicFamily_eventually_ne_zero b a hne]
    with a' ha' hn'
  exact ⟨hn', fun i => (ha' i).2⟩

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- Centred simultaneous polynomial clusters recover every nearby canonical divisor. -/
theorem s2e_holomorphicFamily_centred_cluster_divisor_presentation
    [T2Space C] [CompactSpace C] [ConnectedSpace C] {ι : Type} [Fintype ι]
    (hE : Module.finrank ℂ E = 1) {n : ℕ} (b : Fin n → b3_HolForm E C)
    (a : Fin n → ℂ) (hne : (∑ j, a j • b j : b3_HolForm E C) ≠ 0)
    (p : ι → C) (hp : Function.Injective p)
    (hsum : (∑ i, b4c_divForm (hE := hE) (∑ j, a j • b j : b3_HolForm E C) (p i)) =
      b4c_deg (b4c_divForm (E := E) (C := C) (hE := hE) (∑ j, a j • b j : b3_HolForm E C))) :
    ∃ (d : ι → ℕ) (r δ : ι → ℝ) (c : (i : ι) → Fin (d i) → (Fin n → ℂ) → ℂ),
      (∀ i, (d i : ℤ) = b4c_divForm (hE := hE) (∑ j, a j • b j : b3_HolForm E C) (p i)) ∧
      (∀ i, 0 < r i ∧ 0 < δ i) ∧
      (∀ i w, w ∈ Metric.closedBall (0 : ℂ) (r i) →
        extChartAt 𝓘(ℂ, E) (p i) (p i) + b4cov_lineEquiv hE w ∈
          (extChartAt 𝓘(ℂ, E) (p i)).target) ∧
      (∀ i j, AnalyticOnNhd ℂ (c i j) (Metric.ball a (δ i))) ∧
      (∀ i j, c i j a = 0) ∧
      ∀ᶠ a' in nhds a,
        (∑ j, a' j • b j : b3_HolForm E C) ≠ 0 ∧
        ∀ z : (i : ι) → Fin (d i) → ℂ,
          (∀ i, monicPoly (c i) a' = ∏ j, (Polynomial.X - Polynomial.C (z i j))) →
          (∀ i j, z i j ∈ Metric.ball (0 : ℂ) (r i)) ∧
          b4c_divForm (hE := hE) (∑ j, a' j • b j : b3_HolForm E C) =
            ∑ i, ∑ j, Finsupp.single
              ((extChartAt 𝓘(ℂ, E) (p i)).symm
                (extChartAt 𝓘(ℂ, E) (p i) (p i) + b4cov_lineEquiv hE (z i j))) (1 : ℤ) := by
  obtain ⟨ε, hε, _, hsep⟩ := s2e_curve_chart_discs_disjoint hE p hp
  obtain ⟨d, r, δ, c, hd, hr, ht, hc, hc0, he⟩ :=
    s2e_holomorphicFamily_finite_centred_local_polynomials hE b a hne p ε hε
  refine ⟨d, r, δ, c, hd, fun i => ⟨(hr i).1, (hr i).2.2⟩, ht, hc, hc0, ?_⟩
  filter_upwards [he] with a' ha'
  refine ⟨ha'.1, fun z hz => ?_⟩
  have hzi : ∀ i j, z i j ∈ Metric.ball (0 : ℂ) (r i) :=
    fun i => (ha'.2 i (z i) (hz i)).1
  refine ⟨hzi, ?_⟩
  have hdeg : b4c_deg (b4c_divForm (E := E) (C := C) (hE := hE)
      (∑ j, a' j • b j : b3_HolForm E C)) = ((∑ i, d i : ℕ) : ℤ) := by
    rw [s2e_holomorphic_divisor_degree hE _ ha'.1,
      ← s2e_holomorphic_divisor_degree hE _ hne, ← hsum]
    rw [Nat.cast_sum]
    exact Finset.sum_congr rfl (fun i _ => (hd i).symm)
  apply s2e_holomorphic_divisor_eq_disjoint_local_tuples hE _ ha'.1 p r d z
    (fun i w hw => ht i w (Metric.ball_subset_closedBall hw)) hzi
    (fun i => (ha'.2 i (z i) (hz i)).2) hdeg
  intro i j hij
  exact (hsep hij).mono
    (Set.image_mono (Metric.ball_subset_ball (hr i).2.1.le))
    (Set.image_mono (Metric.ball_subset_ball (hr j).2.1.le))


set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The actual initial canonical support has a centred simultaneous divisor presentation. -/
theorem s2e_holomorphicFamily_centred_support_divisor_presentation
    [T2Space C] [CompactSpace C] [ConnectedSpace C]
    (hE : Module.finrank ℂ E = 1) {n : ℕ} (b : Fin n → b3_HolForm E C)
    (a : Fin n → ℂ) (hne : (∑ j, a j • b j : b3_HolForm E C) ≠ 0) :
    let D := b4c_divForm (E := E) (C := C) (hE := hE) (∑ j, a j • b j : b3_HolForm E C)
    ∃ (d : D.support → ℕ) (r δ : D.support → ℝ) (c : (i : D.support) → Fin (d i) → (Fin n → ℂ) → ℂ),
      (∀ i, (d i : ℤ) = b4c_divForm (hE := hE) (∑ j, a j • b j : b3_HolForm E C) (i : C)) ∧
      (∀ i, 0 < r i ∧ 0 < δ i) ∧
      (∀ i w, w ∈ Metric.closedBall (0 : ℂ) (r i) →
        extChartAt 𝓘(ℂ, E) (i : C) (i : C) + b4cov_lineEquiv hE w ∈
          (extChartAt 𝓘(ℂ, E) (i : C)).target) ∧
      (∀ i j, AnalyticOnNhd ℂ (c i j) (Metric.ball a (δ i))) ∧
      (∀ i j, c i j a = 0) ∧
      ∀ᶠ a' in nhds a,
        (∑ j, a' j • b j : b3_HolForm E C) ≠ 0 ∧
        ∀ z : (i : D.support) → Fin (d i) → ℂ,
          (∀ i, monicPoly (c i) a' = ∏ j, (Polynomial.X - Polynomial.C (z i j))) →
          (∀ i j, z i j ∈ Metric.ball (0 : ℂ) (r i)) ∧
          b4c_divForm (hE := hE) (∑ j, a' j • b j : b3_HolForm E C) =
            ∑ i : D.support, ∑ j : Fin (d i), Finsupp.single
              ((extChartAt 𝓘(ℂ, E) (i : C)).symm
                (extChartAt 𝓘(ℂ, E) (i : C) (i : C) + b4cov_lineEquiv hE (z i j))) (1 : ℤ) := by
  dsimp only
  let D := b4c_divForm (E := E) (C := C) (hE := hE) (∑ j, a j • b j : b3_HolForm E C)
  apply s2e_holomorphicFamily_centred_cluster_divisor_presentation hE b a hne
    (fun i : D.support => (i : C)) Subtype.val_injective
  change (∑ i : D.support, D i) = b4c_deg D
  simp [b4c_deg, Finsupp.sum, Finset.sum_attach]


open CategoryTheory AlgebraicGeometry in
/-- Centred polynomial clusters evaluate to the actual nearby canonical quotient point. -/
theorem s2e_canonicalFamily_centred_cluster_evaluation
    (Z B : Over (Spec ↧ℂ)) [IsIntegral Z.left] [Smooth Z.hom]
    [SmoothOfRelativeDimension 1 Z.hom] [IsProjective Z.hom]
    (N : ℕ) (γ : HodgeLean.Adapters.g3_power Z N ⟶ B)
    (hγ : ∀ σ, s2_permute Z N σ ≫ γ = γ)
    (hg : (N : ℤ) = 2 * (Module.finrank ℂ
      (b3_HolForm (Fin 1 → ℂ) (ComplexPoint Z)) : ℤ) - 2)
    {m : ℕ} (b : Fin m → b3_HolForm (Fin 1 → ℂ) (ComplexPoint Z))
    (a : Fin m → ℂ) (hne : (∑ j, a j • b j : b3_HolForm (Fin 1 → ℂ) (ComplexPoint Z)) ≠ 0) :
    let hE := Module.finrank_fin_fun (n := 1) ℂ
    let D := b4c_divForm (E := Fin 1 → ℂ) (C := ComplexPoint Z) (hE := hE) (∑ j, a j • b j : b3_HolForm (Fin 1 → ℂ) (ComplexPoint Z))
    ∃ (d : D.support → ℕ) (c : (i : D.support) → Fin (d i) → (Fin m → ℂ) → ℂ)
      (e : Fin N ≃ ((i : D.support) × Fin (d i))),
      (∀ i j, AnalyticAt ℂ (c i j) a) ∧ (∀ i j, c i j a = 0) ∧
      ∀ᶠ a' in nhds a, ∃ hn : (∑ j, a' j • b j : b3_HolForm (Fin 1 → ℂ) (ComplexPoint Z)) ≠ 0,
        ∀ z : (i : D.support) → Fin (d i) → ℂ,
          (∀ i, monicPoly (c i) a' = ∏ j, (Polynomial.X - Polynomial.C (z i j))) →
          s2e_canonicalQuotientPoint Z B N γ hg (Projectivization.mk ℂ (∑ j, a' j • b j : b3_HolForm (Fin 1 → ℂ) (ComplexPoint Z)) hn) =
            Point.map γ (s2_lift N (fun k =>
              (extChartAt 𝓘(ℂ, Fin 1 → ℂ) ((e k).1 : ComplexPoint Z)).symm
                (extChartAt 𝓘(ℂ, Fin 1 → ℂ) ((e k).1 : ComplexPoint Z) ((e k).1 : ComplexPoint Z) +
                  b4cov_lineEquiv hE (z (e k).1 (e k).2)))) := by
  letI : QuasiSeparatedSpace Z.left := quasiSeparatedSpace_of_quasiSeparated Z.hom
  letI : ConnectedSpace (ComplexPoint Z) := AlgebraicGeometry.ComplexPoint.connectedSpace Z
  let hE := Module.finrank_fin_fun (n := 1) ℂ
  let D := b4c_divForm (E := Fin 1 → ℂ) (C := ComplexPoint Z) (hE := hE) (∑ j, a j • b j : b3_HolForm (Fin 1 → ℂ) (ComplexPoint Z))
  obtain ⟨d, r, δ, c, hd, hr, ht, hc, hc0, he⟩ :=
    s2e_holomorphicFamily_centred_support_divisor_presentation hE b a hne
  have hsum : (∑ i, d i) = N := by
    have hi : ((∑ i, d i : ℕ) : ℤ) = (N : ℤ) := by
      rw [Nat.cast_sum]
      calc
        (∑ i, (d i : ℤ)) = ∑ i : D.support, D i :=
          Finset.sum_congr rfl (fun i _ => hd i)
        _ = b4c_deg D := by simp [b4c_deg, Finsupp.sum, Finset.sum_attach]
        _ = (N : ℤ) := (s2e_holomorphic_divisor_degree hE _ hne).trans hg.symm
    exact_mod_cast hi
  let e : Fin N ≃ ((i : D.support) × Fin (d i)) :=
    (Fintype.equivFinOfCardEq (show Fintype.card ((i : D.support) × Fin (d i)) = N by
      simpa only [Fintype.card_sigma, Fintype.card_fin] using hsum)).symm
  refine ⟨d, c, e, fun i j => hc i j a (Metric.mem_ball_self (hr i).2), hc0, ?_⟩
  filter_upwards [he] with a' ha'
  refine ⟨ha'.1, fun z hz => ?_⟩
  exact s2e_canonicalQuotientPoint_eq_clusters Z B N γ hγ hg _ ha'.1 d e
    (fun i j => (extChartAt 𝓘(ℂ, Fin 1 → ℂ) (i : ComplexPoint Z)).symm
      (extChartAt 𝓘(ℂ, Fin 1 → ℂ) (i : ComplexPoint Z) (i : ComplexPoint Z) +
        b4cov_lineEquiv hE (z i j))) (ha'.2 z hz).2


set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint HodgeLean.Adapters in
/-- Native quotient evaluation is analytic in centred scalar curve coordinates. -/
theorem s2e_curve_tuple_evaluation_chart_analytic
    (Z B : Over (Spec ↧ℂ)) [IsProjective Z.hom]
    [SmoothOfRelativeDimension 1 Z.hom] (N q : ℕ) [SmoothOfRelativeDimension q B.hom]
    (γ : g3_power Z N ⟶ B) (p : Fin N → ComplexPoint Z)
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (L : V →L[ℂ] (Fin N → ℂ)) :
    AnalyticAt ℂ (fun w : V => localChart B q (Point.map γ (s2_lift N p))
      (Point.map γ (s2_lift N (fun k =>
        (extChartAt 𝓘(ℂ, Fin 1 → ℂ) (p k)).symm
          (extChartAt 𝓘(ℂ, Fin 1 → ℂ) (p k) (p k) +
            b4cov_lineEquiv (Module.finrank_fin_fun (n := 1) ℂ) (L w k)))))) 0 := by
  letI : SmoothOfRelativeDimension (N * 1) (g3_power Z N).hom :=
    spec_g3_smoothOfRelativeDimension_power Z 1 N
  have hp : ∀ i, Point.map (g3_proj Z N i) (s2_lift N p) = p i := by
    intro i
    exact s2_check_lift_proj N p i
  have hn := s2e_projective_tuple_map_chart_analytic Z B N 1 q γ (s2_lift N p)
  simp only [hp] at hn
  let A := fun w : V => fun i : Fin N => localChart Z 1 (p i) (p i) +
    b4cov_lineEquiv (Module.finrank_fin_fun (n := 1) ℂ) (L w i)
  have ha : AnalyticAt ℂ A 0 := by
    apply AnalyticAt.pi
    intro i
    exact analyticAt_const.add
      (((b4cov_lineEquiv (Module.finrank_fin_fun (n := 1) ℂ)).toContinuousLinearMap.analyticAt _).comp
        (((ContinuousLinearMap.proj i : (Fin N → ℂ) →L[ℂ] ℂ).comp L).analyticAt 0))
  have hA0 : A 0 = fun i => localChart Z 1 (p i) (p i) := by
    simp [A]
  have hh := hn.comp_of_eq ha hA0
  have hchart (x : ComplexPoint Z) : chartAt (Fin 1 → ℂ) x = localChart Z 1 x := rfl
  simpa only [hchart, A, extChartAt_coe, extChartAt_coe_symm, modelWithCornersSelf_coe,
    modelWithCornersSelf_coe_symm, Function.comp_def, id_eq, hchart] using hh


set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint in
/-- The actual canonical quotient family has an analytic graph in affine parameter and native target charts. -/
theorem s2e_canonicalFamily_chart_graph_analytic
    (Z B : Over (Spec ↧ℂ)) [IsIntegral Z.left] [Smooth Z.hom]
    [SmoothOfRelativeDimension 1 Z.hom] [IsProjective Z.hom]
    (N q : ℕ) [SmoothOfRelativeDimension q B.hom]
    (γ : HodgeLean.Adapters.g3_power Z N ⟶ B)
    (hγ : ∀ σ, s2_permute Z N σ ≫ γ = γ)
    (hg : (N : ℤ) = 2 * (Module.finrank ℂ
      (b3_HolForm (Fin 1 → ℂ) (ComplexPoint Z)) : ℤ) - 2)
    {m : ℕ} (b : Fin m → b3_HolForm (Fin 1 → ℂ) (ComplexPoint Z))
    (a : Fin m → ℂ) (hne : (∑ j, a j • b j) ≠ 0) :
    let Q := s2e_canonicalQuotientPoint Z B N γ hg (Projectivization.mk ℂ (∑ j, a j • b j) hne)
    HodgeLean.Foundations.Analytic.anf_IsAnalyticNear
      {ty : (Fin m → ℂ) × (Fin q → ℂ) |
        ∃ hn : (∑ j, (a + ty.1) j • b j) ≠ 0,
          localChart B q Q (s2e_canonicalQuotientPoint Z B N γ hg
            (Projectivization.mk ℂ (∑ j, (a + ty.1) j • b j) hn)) = ty.2}
      (0, localChart B q Q Q) := by
  let Q := s2e_canonicalQuotientPoint Z B N γ hg (Projectivization.mk ℂ (∑ j, a j • b j) hne)
  let hE := Module.finrank_fin_fun (n := 1) ℂ
  let D := b4c_divForm (E := Fin 1 → ℂ) (C := ComplexPoint Z) (hE := hE)
    (∑ j, a j • b j : b3_HolForm (Fin 1 → ℂ) (ComplexPoint Z))
  obtain ⟨d, c, e, hc, hc0, he⟩ := s2e_canonicalFamily_centred_cluster_evaluation Z B N γ hγ hg b a hne
  let V := (i : D.support) → Fin (d i) → ℂ
  let p : Fin N → ComplexPoint Z := fun k => (e k).1
  let L : V →L[ℂ] (Fin N → ℂ) := ContinuousLinearMap.pi fun k =>
    (ContinuousLinearMap.proj (e k).2 : (Fin (d (e k).1) → ℂ) →L[ℂ] ℂ).comp
      (ContinuousLinearMap.proj (e k).1)
  let F : V → (Fin q → ℂ) := fun z => localChart B q Q
    (Point.map γ (s2_lift N (fun k =>
      (extChartAt 𝓘(ℂ, Fin 1 → ℂ) (p k)).symm
        (extChartAt 𝓘(ℂ, Fin 1 → ℂ) (p k) (p k) + b4cov_lineEquiv hE (L z k)))))
  have hz0 : ∀ i, monicPoly (c i) a =
      ∏ j, (Polynomial.X - Polynomial.C ((0 : V) i j)) := by
    intro i
    simp [monicPoly, hc0, V]
  have hQ : Q = Point.map γ (s2_lift N p) := by
    obtain ⟨hn, hh⟩ := he.self_of_nhds
    simpa only [Pi.zero_apply, map_zero, add_zero, extChartAt_to_inv] using hh 0 hz0
  have hF : AnalyticAt ℂ F 0 := by
    have hh := s2e_curve_tuple_evaluation_chart_analytic Z B N q γ p L
    rw [← hQ] at hh
    exact hh
  have hF0 : F 0 = localChart B q Q Q := by
    simp only [F, map_zero, Pi.zero_apply, add_zero, extChartAt_to_inv]
    rw [← hQ]
  let c' := fun i j t => c i j (a + t)
  have hc' : ∀ i j, AnalyticAt ℂ (c' i j) 0 := by
    intro i j
    exact (hc i j).comp_of_eq (analyticAt_const.add analyticAt_id) (add_zero a)
  have hc0' : ∀ i j, c' i j 0 = 0 := by
    intro i j
    simpa only [c', add_zero] using hc0 i j
  have hrel := s2e_monic_cluster_evaluation_relation_analytic d c' hc' hc0' F hF
  rw [hF0] at hrel
  apply hrel.congr
  have het : ∀ᶠ t : Fin m → ℂ in nhds 0, ∃ hn : (∑ j, (a + t) j • b j) ≠ 0,
      ∀ z : V, (∀ i, monicPoly (c i) (a + t) =
        ∏ j, (Polynomial.X - Polynomial.C (z i j))) →
      s2e_canonicalQuotientPoint Z B N γ hg (Projectivization.mk ℂ (∑ j, (a + t) j • b j) hn) =
        Point.map γ (s2_lift N (fun k =>
          (extChartAt 𝓘(ℂ, Fin 1 → ℂ) (p k)).symm
            (extChartAt 𝓘(ℂ, Fin 1 → ℂ) (p k) (p k) + b4cov_lineEquiv hE (L z k)))) := by
    have ht : Tendsto (fun t : Fin m → ℂ => a + t) (nhds 0) (nhds a) := by
      simpa only [add_zero] using
        (show Continuous (fun t : Fin m → ℂ => a + t) from continuous_const.add continuous_id).tendsto
          (0 : Fin m → ℂ)
    exact ht.eventually he
  have hey := (continuous_fst.tendsto (0, localChart B q Q Q)).eventually het
  filter_upwards [hey] with ty hty
  obtain ⟨hn, hval⟩ := hty
  constructor
  · rintro ⟨z, hz, hy⟩
    refine ⟨hn, ?_⟩
    rw [hval z hz]
    exact hy
  · rintro ⟨hn', hy⟩
    obtain ⟨z, hz⟩ := (s2e_monic_cluster_rootTuples_finite_nonempty d c' ty.1).2
    refine ⟨z, hz, ?_⟩
    rw [hval z hz] at hy
    exact hy


/-- A continuous local section identifies a finite analytic projection with its full target locus. -/
theorem s2e_analytic_projection_of_local_section {B V : Type}
    [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup V] [NormedSpace ℂ V] {k : ℕ}
    (e : V ≃L[ℂ] (Fin k → ℂ)) (A : Set (B × V)) (G : Set B)
    (y : B) (z : V)
    (hA : HodgeLean.Foundations.Analytic.anf_IsAnalyticNear A (y, z))
    (hz : (y, z) ∈ A) (hfin : Set.Finite {w : V | (y, w) ∈ A})
    (r : B → V) (hr : ContinuousAt r y) (hry : r y = z)
    (himage : ∀ y' w, (y', w) ∈ A → y' ∈ G)
    (hsection : ∀ᶠ y' in nhds y, y' ∈ G → (y', r y') ∈ A) :
    HodgeLean.Foundations.Analytic.anf_IsAnalyticNear G y := by
  obtain ⟨ρ, hρ, he⟩ := s2e_analytic_finite_projection_in_coordinates e A y z hA hz hfin
  have hc : ContinuousAt (fun y' => e (r y')) y := e.continuous.continuousAt.comp hr
  have hb : ∀ᶠ y' in nhds y, dist (e (r y')) (e z) < ρ := by
    have hh := hc.eventually (Metric.ball_mem_nhds (e (r y)) hρ)
    simpa only [hry, Metric.mem_ball] using hh
  apply (he ρ hρ le_rfl).congr
  filter_upwards [hb, hsection] with y' hy' hs
  constructor
  · rintro ⟨w, _, hw⟩
    exact himage y' w hw
  · intro hy
    exact ⟨r y', hy', hs hy⟩


open CategoryTheory AlgebraicGeometry in
/-- Evaluation of centred curve tuples is continuous in the actual quotient topology. -/
theorem s2e_curve_tuple_evaluation_continuousAt
    (Z B : Over (Spec ↧ℂ)) [IsProjective Z.hom]
    [SmoothOfRelativeDimension 1 Z.hom] (N : ℕ)
    (γ : HodgeLean.Adapters.g3_power Z N ⟶ B) (p : Fin N → ComplexPoint Z)
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (L : V →L[ℂ] (Fin N → ℂ)) :
    ContinuousAt (fun w : V => Point.map γ (s2_lift N (fun k =>
      (extChartAt 𝓘(ℂ, Fin 1 → ℂ) (p k)).symm
        (extChartAt 𝓘(ℂ, Fin 1 → ℂ) (p k) (p k) +
          b4cov_lineEquiv (Module.finrank_fin_fun (n := 1) ℂ) (L w k))))) 0 := by
  apply (Point.continuous_map γ).continuousAt.comp
  apply (s2e_projective_tuple_lift_continuous Z N).continuousAt.comp
  apply continuousAt_pi.mpr
  intro k
  have hl : ContinuousAt (fun w : V =>
      extChartAt 𝓘(ℂ, Fin 1 → ℂ) (p k) (p k) +
        b4cov_lineEquiv (Module.finrank_fin_fun (n := 1) ℂ) (L w k)) 0 :=
    continuousAt_const.add
      ((b4cov_lineEquiv (Module.finrank_fin_fun (n := 1) ℂ)).continuousAt.comp
        ((continuous_apply k).comp L.continuous).continuousAt)
  exact (continuousAt_extChartAt_symm (I := 𝓘(ℂ, Fin 1 → ℂ)) (p k)).comp_of_eq hl
    (by simp)


set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
open CategoryTheory AlgebraicGeometry in
/-- Any local evaluation of the actual canonical family is continuous through repeated zeros. -/
theorem s2e_canonicalFamily_evaluation_continuousAt
    (Z B : Over (Spec ↧ℂ)) [IsIntegral Z.left] [Smooth Z.hom]
    [SmoothOfRelativeDimension 1 Z.hom] [IsProjective Z.hom]
    (N : ℕ) (γ : HodgeLean.Adapters.g3_power Z N ⟶ B)
    (hγ : ∀ σ, s2_permute Z N σ ≫ γ = γ)
    (hg : (N : ℤ) = 2 * (Module.finrank ℂ
      (b3_HolForm (Fin 1 → ℂ) (ComplexPoint Z)) : ℤ) - 2)
    {m : ℕ} (b : Fin m → b3_HolForm (Fin 1 → ℂ) (ComplexPoint Z))
    (a : Fin m → ℂ) (hne : (∑ j, a j • b j) ≠ 0)
    (g : (Fin m → ℂ) → ComplexPoint B)
    (hge : ∀ᶠ a' in nhds a, ∃ hn : (∑ j, a' j • b j) ≠ 0,
      g a' = s2e_canonicalQuotientPoint Z B N γ hg
        (Projectivization.mk ℂ (∑ j, a' j • b j) hn)) : ContinuousAt g a := by
  let hE := Module.finrank_fin_fun (n := 1) ℂ
  let D := b4c_divForm (E := Fin 1 → ℂ) (C := ComplexPoint Z) (hE := hE)
    (∑ j, a j • b j : b3_HolForm (Fin 1 → ℂ) (ComplexPoint Z))
  obtain ⟨d, c, e, hc, hc0, he⟩ :=
    s2e_canonicalFamily_centred_cluster_evaluation Z B N γ hγ hg b a hne
  let V := (i : D.support) → Fin (d i) → ℂ
  let p : Fin N → ComplexPoint Z := fun k => (e k).1
  let L : V →L[ℂ] (Fin N → ℂ) := ContinuousLinearMap.pi fun k =>
    (ContinuousLinearMap.proj (e k).2 : (Fin (d (e k).1) → ℂ) →L[ℂ] ℂ).comp
      (ContinuousLinearMap.proj (e k).1)
  let F : V → ComplexPoint B := fun z => Point.map γ (s2_lift N (fun k =>
    (extChartAt 𝓘(ℂ, Fin 1 → ℂ) (p k)).symm
      (extChartAt 𝓘(ℂ, Fin 1 → ℂ) (p k) (p k) + b4cov_lineEquiv hE (L z k))))
  have hF : ContinuousAt F 0 := s2e_curve_tuple_evaluation_continuousAt Z B N γ p L
  let c' := fun i j t => c i j (a + t)
  have hc' : ∀ i j, ContinuousAt (c' i j) 0 := by
    intro i j
    exact (hc i j).continuousAt.comp_of_eq
      (continuousAt_const.add continuousAt_id) (add_zero a)
  have hc0' : ∀ i j, c' i j 0 = 0 := by
    intro i j
    simpa only [c', add_zero] using hc0 i j
  have ht : Tendsto (fun t : Fin m → ℂ => a + t) (nhds 0) (nhds a) := by
    simpa only [add_zero] using
      (show Continuous (fun t : Fin m → ℂ => a + t) from continuous_const.add continuous_id).tendsto
        (0 : Fin m → ℂ)
  have htrans : ContinuousAt (fun t => g (a + t)) 0 := by
    apply s2e_monic_cluster_evaluation_continuousAt d c' hc' hc0' F hF
    filter_upwards [ht.eventually he, ht.eventually hge] with t he' hg'
    obtain ⟨hn, hval⟩ := he'
    obtain ⟨hn', hg'⟩ := hg'
    intro z hz
    exact (hval z hz).symm.trans hg'.symm
  have hh := htrans.comp_of_eq
    (show ContinuousAt (fun x : Fin m → ℂ => x - a) a from
      continuousAt_id.sub continuousAt_const) (sub_self a)
  change ContinuousAt (fun x => g (a + (x - a))) a at hh
  have heq : (fun x => g (a + (x - a))) = g := by
    funext x
    congr 1
    abel
  rwa [heq] at hh

end HodgeLean.Foundations.Program
