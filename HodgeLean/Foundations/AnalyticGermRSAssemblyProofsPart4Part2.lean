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
public import HodgeLean.Foundations.AnalyticGermRSAssemblyProofsPart3
public import HodgeLean.Foundations.AnalyticGermRSAssemblyProofsPart4Part1

@[expose] public section

noncomputable section
open Set Filter Topology Polynomial
open HodgeLean.Foundations.AnalyticDivisorAlgebraic6
open scoped NNReal ENNReal MeasureTheory
namespace HodgeLean.Foundations

/-- Properness and the central fibre bound a homogeneous cone linearly by its projection. -/
private theorem adim9_cone_norm_le_of_proper (n d : ℕ) (C : Set (Fin (n + 1) → ℂ))
    (hscale : ∀ (t : ℂ), t ≠ 0 → ∀ z ∈ C, t • z ∈ C)
    (L : (Fin (n + 1) → ℂ) →L[ℂ] (Fin (d + 1) → ℂ))
    (hproper : IsProperMap
      (fun z : {z : Fin (n + 1) → ℂ // z ∈ insert 0 C} ↦ L z.val))
    (hcentral : (L ⁻¹' {0}) ∩ insert 0 C = {0}) :
    ∃ c : ℝ, 0 < c ∧ ∀ z ∈ insert 0 C, ‖z‖ ≤ c * ‖L z‖ := by
  have hK := hproper.isCompact_preimage
    (isCompact_closedBall (0 : Fin (d + 1) → ℂ) 1)
  obtain ⟨M, hM⟩ := (hK.image continuous_subtype_val).isBounded.subset_closedBall 0
  refine ⟨max M 1, by positivity, ?_⟩
  intro z hz
  by_cases hz0 : z = 0
  · simp [hz0]
  have hzC : z ∈ C := by rcases hz with h | h <;> simp_all
  have hLz : L z ≠ 0 := by
    intro h
    have : z ∈ (L ⁻¹' {0}) ∩ insert 0 C := ⟨h, hz⟩
    rw [hcentral] at this
    exact hz0 this
  have hn : 0 < ‖L z‖ := norm_pos_iff.mpr hLz
  set t : ℂ := ((‖L z‖⁻¹ : ℝ) : ℂ)
  have ht : t ≠ 0 := by simp [t, hn.ne']
  have htz : t • z ∈ insert 0 C := mem_insert_of_mem _ (hscale t ht z hzC)
  have htn : ‖t‖ = ‖L z‖⁻¹ := by
    simp [t, Complex.norm_real]
  have hmem : t • z ∈ Subtype.val '' ((fun z : {z : Fin (n + 1) → ℂ // z ∈ insert 0 C} ↦
      L z.val) ⁻¹' Metric.closedBall 0 1) := by
    refine ⟨⟨t • z, htz⟩, ?_, rfl⟩
    simp only [mem_preimage, Metric.mem_closedBall, dist_zero_right, map_smul, norm_smul, htn]
    rw [inv_mul_cancel₀ hn.ne']
  have h1 := hM hmem
  rw [Metric.mem_closedBall, dist_zero_right, norm_smul, htn] at h1
  have h2 : ‖z‖ ≤ M * ‖L z‖ := by
    rw [inv_mul_le_iff₀ hn] at h1
    linarith
  calc ‖z‖ ≤ M * ‖L z‖ := h2
    _ ≤ max M 1 * ‖L z‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) hn.le

/-- Bounded symmetric sheet coefficients of an observable, continued across the
exceptional hypersurface and the vertex. -/
private theorem adim9_cone_bounded_coefficients (n d k : ℕ) (C : Set (Fin (n + 1) → ℂ))
    (L : (Fin (n + 1) → ℂ) →L[ℂ] (Fin (d + 1) → ℂ))
    (hfib : ∀ w, {z : Fin (n + 1) → ℂ | z ∈ insert 0 C ∧ L z = w}.Finite)
    (c : ℝ) (hc0 : 0 ≤ c) (hc : ∀ z ∈ insert 0 C, ‖z‖ ≤ c * ‖L z‖)
    (ρ : ℝ) (hρ : 0 < ρ) (δ : (Fin (d + 1) → ℂ) → ℂ)
    (hδ : AnalyticOnNhd ℂ δ (Metric.ball 0 ρ \ {0}))
    (hnz : ∀ x ∈ Metric.ball 0 ρ \ {0}, ¬ (δ =ᶠ[𝓝 x] fun _ ↦ 0))
    (hsheets : ∀ x ∈ (Metric.ball 0 ρ \ {0}) \ {x | δ x = 0},
      ∃ (W : Set (Fin (d + 1) → ℂ)) (r : Fin k → (Fin (d + 1) → ℂ) → (Fin (n + 1) → ℂ)),
      IsOpen W ∧ x ∈ W ∧ W ⊆ (Metric.ball 0 ρ \ {0}) \ {x | δ x = 0} ∧
      (∀ j, AnalyticOnNhd ℂ (r j) W) ∧
      ∀ y ∈ W, Function.Injective (fun j ↦ r j y) ∧
        ∀ z, z ∈ (hfib y).toFinset ↔ ∃ j, r j y = z)
    (ℓ : (Fin (n + 1) → ℂ) →L[ℂ] ℂ) :
    ∃ b : Fin k → (Fin (d + 1) → ℂ) → ℂ,
      (∀ i, AnalyticOnNhd ℂ (b i) (Metric.ball 0 ρ)) ∧
      ∀ w ∈ (Metric.ball 0 ρ \ {0}) \ {x | δ x = 0}, ∀ t : ℂ,
        (adim9_fibrePolynomial (n + 1) (hfib w).toFinset ℓ).eval t =
          t ^ k + ∑ i : Fin k, b i w * t ^ (i : ℕ) := by
  set D := (Metric.ball (0 : Fin (d + 1) → ℂ) ρ \ {0}) \ {x | δ x = 0}
  have hR : 0 ≤ ‖ℓ‖ * c * ρ := by positivity
  have hbound : ∀ x ∈ D, ∀ z ∈ (hfib x).toFinset, ‖ℓ z‖ ≤ ‖ℓ‖ * c * ρ := by
    intro x hx z hz
    rw [Finite.mem_toFinset] at hz
    obtain ⟨hzC, hzx⟩ := hz
    have hx' : ‖x‖ < ρ := by simpa using hx.1.1
    calc ‖ℓ z‖ ≤ ‖ℓ‖ * ‖z‖ := ℓ.le_opNorm z
      _ ≤ ‖ℓ‖ * (c * ‖x‖) := by
        gcongr
        simpa [hzx] using hc z hzC
      _ ≤ ‖ℓ‖ * c * ρ := by
        rw [← mul_assoc]
        gcongr
  obtain ⟨hcoef, hmon⟩ := adim9_sheet_coefficients_aux (n + 1) (d + 1) k D
    (fun w ↦ (hfib w).toFinset) hsheets ℓ (‖ℓ‖ * c * ρ) hR hbound
  obtain ⟨b, hb, hbeq, -⟩ := adim8_coefficient_extension_aux d k (Metric.ball 0 ρ)
    Metric.isOpen_ball (Metric.mem_ball_self hρ) δ hδ hnz
    (fun i w ↦ (adim9_fibrePolynomial (n + 1) (hfib w).toFinset ℓ).coeff i)
    (fun i ↦ hcoef i) (fun _ ↦ (1 + ‖ℓ‖ * c * ρ) ^ k)
    (fun i x hx ↦ ((hmon x hx).2.2.1 i))
  refine ⟨b, hb, ?_⟩
  intro w hw t
  obtain ⟨hm, hdeg, -, -⟩ := hmon w hw
  conv_lhs => rw [hm.as_sum, hdeg]
  simp only [eval_add, eval_pow, eval_X, eval_finsetSum, eval_mul, eval_C]
  rw [Finset.sum_range (fun i ↦ (adim9_fibrePolynomial (n + 1) (hfib w).toFinset ℓ).coeff i *
    t ^ i)]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hbeq i hw]

/-- Finitely many moment observables separate a point from a fibre of at most k points. -/
theorem adim9_moment_observables_separate (n k : ℕ) (z : Fin (n + 1) → ℂ)
    (y : Fin k → Fin (n + 1) → ℂ)
    (h : ∀ t : Fin (n * k + 1), ∃ j, ∑ i : Fin (n + 1), ((t : ℕ) : ℂ) ^ (i : ℕ) * z i =
      ∑ i : Fin (n + 1), ((t : ℕ) : ℂ) ^ (i : ℕ) * y j i) :
    ∃ j, z = y j := by
  classical
  choose g hg using h
  have hk : Fintype.card (Fin k) * n < Fintype.card (Fin (n * k + 1)) := by
    simp [Nat.mul_comm]
  obtain ⟨j, hj⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card (f := g) hk
  refine ⟨j, ?_⟩
  set q : ℂ[X] := ∑ i : Fin (n + 1), C (z i - y j i) * X ^ (i : ℕ)
  have hqdeg : q.natDegree ≤ n := by
    refine natDegree_sum_le_of_forall_le _ _ fun i _ ↦ ?_
    exact (natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.mp i.isLt)
  set S : Finset ℂ := (Finset.univ.filter (fun t ↦ g t = j)).image
    (fun t : Fin (n * k + 1) ↦ ((t : ℕ) : ℂ))
  have hinj : Function.Injective (fun t : Fin (n * k + 1) ↦ ((t : ℕ) : ℂ)) := by
    intro a b hab
    simp only [Nat.cast_inj] at hab
    exact Fin.ext hab
  have hS : S.card = (Finset.univ.filter (fun t ↦ g t = j)).card :=
    Finset.card_image_of_injective _ hinj
  have hq : q = 0 := by
    refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero' q S ?_ (by omega)
    intro x hx
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx
    have htj : g t = j := (Finset.mem_filter.mp ht).2
    have := hg t
    rw [htj] at this
    simp only [q, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
    simp_rw [sub_mul, Finset.sum_sub_distrib, mul_comm (z _), mul_comm (y j _)]
    rw [this, sub_self]
  funext i
  have hc := congrArg (fun p : ℂ[X] ↦ p.coeff i) hq
  simp only [q, finsetSum_coeff, coeff_C_mul, coeff_X_pow, coeff_zero] at hc
  rw [Finset.sum_eq_single i (fun b _ hb ↦ by
    simp [show (i : ℕ) ≠ b from fun h ↦ hb (Fin.ext h).symm]) (by simp)] at hc
  simpa [sub_eq_zero] using hc

/-- Over a good base (bounded sheets off a nowhere locally zero hypersurface, whose
preimage is dense in the cone), finitely many monic observable equations cut out the cone
near the vertex. -/
private theorem adim9_vertex_equations_of_good_base (n d k : ℕ) (C : Set (Fin (n + 1) → ℂ))
    (hne : C.Nonempty)
    (hclosed : IsClosed {z : {z : Fin (n + 1) → ℂ // z ≠ 0} | z.val ∈ C})
    (hscale : ∀ (t : ℂ), t ≠ 0 → ∀ z ∈ C, t • z ∈ C)
    (L : (Fin (n + 1) → ℂ) →L[ℂ] (Fin (d + 1) → ℂ))
    (hproper : IsProperMap
      (fun z : {z : Fin (n + 1) → ℂ // z ∈ insert 0 C} ↦ L z.val))
    (hfib : ∀ w, {z : Fin (n + 1) → ℂ | z ∈ insert 0 C ∧ L z = w}.Finite)
    (hcentral : (L ⁻¹' {0}) ∩ insert 0 C = {0})
    (ρ : ℝ) (hρ : 0 < ρ) (δ : (Fin (d + 1) → ℂ) → ℂ)
    (hδ : AnalyticOnNhd ℂ δ (Metric.ball 0 ρ \ {0}))
    (hnz : ∀ x ∈ Metric.ball 0 ρ \ {0}, ¬ (δ =ᶠ[𝓝 x] fun _ ↦ 0))
    (hsheets : ∀ x ∈ (Metric.ball 0 ρ \ {0}) \ {x | δ x = 0},
      ∃ (W : Set (Fin (d + 1) → ℂ)) (r : Fin k → (Fin (d + 1) → ℂ) → (Fin (n + 1) → ℂ)),
      IsOpen W ∧ x ∈ W ∧ W ⊆ (Metric.ball 0 ρ \ {0}) \ {x | δ x = 0} ∧
      (∀ j, AnalyticOnNhd ℂ (r j) W) ∧
      ∀ y ∈ W, Function.Injective (fun j ↦ r j y) ∧
        ∀ z, z ∈ (hfib y).toFinset ↔ ∃ j, r j y = z)
    (hdense : ∀ z ∈ C, L z ∈ Metric.ball 0 ρ →
      z ∈ closure (C ∩ L ⁻¹' ((Metric.ball 0 ρ \ {0}) \ {x | δ x = 0}))) :
    ∃ U : Set (Fin (n + 1) → ℂ), IsOpen U ∧ (0 : Fin (n + 1) → ℂ) ∈ U ∧
      ∃ (m : ℕ) (f : Fin m → (Fin (n + 1) → ℂ) → ℂ),
        (∀ j, AnalyticOnNhd ℂ (f j) U) ∧
        ∀ z ∈ U, (z ∈ insert 0 C ↔ ∀ j, f j z = 0) := by
  classical
  set B := Metric.ball (0 : Fin (d + 1) → ℂ) ρ
  set D := (B \ {0}) \ {x | δ x = 0}
  set G := C ∩ L ⁻¹' D
  obtain ⟨c, hc0, hc⟩ := adim9_cone_norm_le_of_proper n d C hscale L hproper hcentral
  have hins : IsClosed (insert 0 C) := adim9_closed_insert_zero_of_closed_punctured C hclosed
  let ℓ : Fin (n * k + 1) → (Fin (n + 1) → ℂ) →L[ℂ] ℂ := fun t ↦
    ∑ i : Fin (n + 1), (((t : ℕ) : ℂ) ^ (i : ℕ)) •
      ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (n + 1) ↦ ℂ) i
  have hℓ : ∀ t z, ℓ t z = ∑ i : Fin (n + 1), ((t : ℕ) : ℂ) ^ (i : ℕ) * z i := by
    intro t z
    simp [ℓ, sum_apply]
  choose b hb heq using fun t ↦ adim9_cone_bounded_coefficients n d k C L hfib c hc0.le hc ρ hρ
    δ hδ hnz hsheets (ℓ t)
  let f : Fin (n * k + 1) → (Fin (n + 1) → ℂ) → ℂ := fun t z ↦
    ℓ t z ^ k + ∑ i : Fin k, b t i (L z) * ℓ t z ^ (i : ℕ)
  set U := L ⁻¹' B
  have hUo : IsOpen U := Metric.isOpen_ball.preimage L.continuous
  have hfa : ∀ t, AnalyticOnNhd ℂ (f t) U := by
    intro t z hz
    have hℓa : AnalyticAt ℂ (ℓ t) z := (ℓ t).analyticAt z
    refine (hℓa.pow k).add (Finset.analyticAt_fun_sum _ fun i _ ↦ ?_)
    exact ((hb t i (L z) hz).comp (L.analyticAt z)).mul (hℓa.pow _)
  have hfG : ∀ t, ∀ y ∈ G, f t y = 0 := by
    intro t y hy
    have h := heq t (L y) hy.2 (ℓ t y)
    simp only [f, ← h, adim9_fibrePolynomial, eval_prod, eval_sub, eval_X, eval_C]
    refine Finset.prod_eq_zero (i := y) ?_ (sub_self _)
    rw [Finite.mem_toFinset]
    exact ⟨mem_insert_of_mem _ hy.1, rfl⟩
  have h0G : (0 : Fin (n + 1) → ℂ) ∈ closure G := by
    obtain ⟨x, hx⟩ := hne
    have htend : Tendsto (fun s : ℂ ↦ s • x) (𝓝[≠] 0) (𝓝 0) := by
      have : Tendsto (fun s : ℂ ↦ s • x) (𝓝 0) (𝓝 0) := by
        simpa using (tendsto_id (x := 𝓝 (0 : ℂ))).smul_const x
      exact this.mono_left nhdsWithin_le_nhds
    have hLt : Tendsto (fun s : ℂ ↦ L (s • x)) (𝓝[≠] 0) (𝓝 0) := by
      have := (L.continuous.tendsto 0).comp htend
      rw [map_zero] at this
      exact this
    have hev : ∀ᶠ s in 𝓝[≠] (0 : ℂ), s • x ∈ closure G := by
      filter_upwards [hLt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hρ)),
        self_mem_nhdsWithin] with s hs hs0
      exact hdense _ (hscale s hs0 x hx) hs
    simpa [closure_closure] using mem_closure_of_tendsto htend hev
  have hfwd : ∀ t, ∀ z ∈ U, z ∈ closure G → f t z = 0 := by
    intro t z hz hzG
    exact ((hfa t z hz).continuousAt.continuousWithinAt).eq_const_of_mem_closure hzG (hfG t)
  have hDdense : ∀ w ∈ B, w ∈ closure D := by
    have hpunct : ∀ w ∈ B \ {0}, w ∈ closure D := by
      intro w hw
      rw [mem_closure_iff_frequently]
      have hfr := Filter.not_eventually.mp (hnz w hw)
      have hBo : IsOpen (B \ {0}) := Metric.isOpen_ball.sdiff isClosed_singleton
      exact (hfr.and_eventually (hBo.mem_nhds hw)).mono fun v hv ↦ ⟨hv.2, hv.1⟩
    intro w hw
    by_cases hw0 : w = 0
    · subst hw0
      have := Module.punctured_nhds_neBot ℂ (Fin (d + 1) → ℂ) (0 : Fin (d + 1) → ℂ)
      have hev : ∀ᶠ v in 𝓝[≠] (0 : Fin (d + 1) → ℂ), v ∈ closure D := by
        filter_upwards [nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds hw),
          self_mem_nhdsWithin] with v hv hv0
        exact hpunct v ⟨hv, hv0⟩
      have hfr : ∃ᶠ v in 𝓝 (0 : Fin (d + 1) → ℂ), v ∈ closure D :=
        hev.frequently.filter_mono nhdsWithin_le_nhds
      simpa [closure_closure] using mem_closure_iff_frequently.mpr hfr
    · exact hpunct w ⟨hw, hw0⟩
  have hbwd : ∀ z ∈ U, (∀ t, f t z = 0) → z ∈ insert 0 C := by
    intro z hz hf0
    obtain ⟨ws, hwsD, hws⟩ := mem_closure_iff_seq_limit.mp (hDdense (L z) hz)
    choose W r hWo hxW hWD hra hr using fun m ↦ hsheets (ws m) (hwsD m)
    let E : ℕ → Fin k → Fin (n + 1) → ℂ := fun m j ↦ r m j (ws m)
    have hEmem : ∀ m j, E m j ∈ insert 0 C ∧ L (E m j) = ws m := by
      intro m j
      have := ((hr m (ws m) (hxW m)).2 (E m j)).mpr ⟨j, rfl⟩
      rwa [Finite.mem_toFinset] at this
    have hEimg : ∀ m, (hfib (ws m)).toFinset = Finset.univ.image (E m) := by
      intro m
      ext y
      rw [(hr m (ws m) (hxW m)).2 y]
      simp [E]
    have hEinj : ∀ m, Function.Injective (E m) := fun m ↦ (hr m (ws m) (hxW m)).1
    have hEb : ∀ m, E m ∈ Metric.closedBall (0 : Fin k → Fin (n + 1) → ℂ) (c * ρ) := by
      intro m
      rw [mem_closedBall_zero_iff]
      refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j ↦ ?_
      obtain ⟨hm, hL⟩ := hEmem m j
      have hwm : ‖ws m‖ < ρ := by simpa [B] using (hwsD m).1.1
      calc ‖E m j‖ ≤ c * ‖L (E m j)‖ := hc _ hm
        _ ≤ c * ρ := by rw [hL]; gcongr
    obtain ⟨Y, -, φ, hφ, hY⟩ := tendsto_subseq_of_bounded Metric.isBounded_closedBall hEb
    have hYj : ∀ j, Tendsto (fun m ↦ E (φ m) j) atTop (𝓝 (Y j)) :=
      fun j ↦ ((continuous_apply j).tendsto Y).comp hY
    have hYmem : ∀ j, Y j ∈ insert 0 C := fun j ↦
      hins.mem_of_tendsto (hYj j) (Eventually.of_forall fun m ↦ (hEmem (φ m) j).1)
    have hwφ : Tendsto (fun m ↦ ws (φ m)) atTop (𝓝 (L z)) := hws.comp hφ.tendsto_atTop
    have hroot : ∀ t, ∃ j, ℓ t z = ℓ t (Y j) := by
      intro t
      set x := ℓ t z
      have hlhs : Tendsto (fun m ↦ x ^ k + ∑ i : Fin k, b t i (ws (φ m)) * x ^ (i : ℕ))
          atTop (𝓝 (f t z)) := by
        refine tendsto_const_nhds.add (tendsto_finsetSum _ fun i _ ↦ ?_)
        exact (((hb t i (L z) hz).continuousAt.tendsto).comp hwφ).mul tendsto_const_nhds
      have hrhs : Tendsto (fun m ↦ ∏ j, (x - ℓ t (E (φ m) j))) atTop
          (𝓝 (∏ j, (x - ℓ t (Y j)))) :=
        tendsto_finsetProd _ fun j _ ↦
          tendsto_const_nhds.sub (((ℓ t).continuous.tendsto _).comp (hYj j))
      have hEq : ∀ m, x ^ k + ∑ i : Fin k, b t i (ws (φ m)) * x ^ (i : ℕ) =
          ∏ j, (x - ℓ t (E (φ m) j)) := by
        intro m
        rw [← heq t (ws (φ m)) (hwsD (φ m)) x, hEimg, adim9_fibrePolynomial,
          Finset.prod_image fun a _ b _ h ↦ hEinj (φ m) h]
        simp [eval_prod]
      have hlim := tendsto_nhds_unique (hlhs.congr hEq) hrhs
      rw [hf0 t] at hlim
      obtain ⟨j, -, hj⟩ := Finset.prod_eq_zero_iff.mp hlim.symm
      exact ⟨j, sub_eq_zero.mp hj⟩
    obtain ⟨j, hj⟩ := adim9_moment_observables_separate n k z Y fun t ↦ by
      obtain ⟨j, hj⟩ := hroot t
      exact ⟨j, by rw [← hℓ, ← hℓ, hj]⟩
    exact hj ▸ hYmem j
  refine ⟨U, hUo, by simp [U, B, hρ], n * k + 1, f, hfa, fun z hz ↦ ⟨fun h t ↦ ?_, hbwd z hz⟩⟩
  rcases h with h | h
  · exact hfwd t z hz (h ▸ h0G)
  · exact hfwd t z hz (hdense z h hz)

/-- Closed analyticity of the cone with its vertex from a good base for the projection. -/
private theorem adim9_cone_closed_analytic_of_good_base (n d k : ℕ) (C : Set (Fin (n + 1) → ℂ))
    (hne : C.Nonempty)
    (hclosed : IsClosed {z : {z : Fin (n + 1) → ℂ // z ≠ 0} | z.val ∈ C})
    (hscale : ∀ (t : ℂ), t ≠ 0 → ∀ z ∈ C, t • z ∈ C)
    (hloc : ∀ x ∈ C, ∃ U : Set (Fin (n + 1) → ℂ), IsOpen U ∧ x ∈ U ∧
      U ⊆ {z | z ≠ 0} ∧ ∃ (m : ℕ) (f : Fin m → (Fin (n + 1) → ℂ) → ℂ),
        (∀ j, AnalyticOnNhd ℂ (f j) U) ∧
        ∀ z ∈ U, (z ∈ C ↔ ∀ j, f j z = 0))
    (L : (Fin (n + 1) → ℂ) →L[ℂ] (Fin (d + 1) → ℂ))
    (hproper : IsProperMap
      (fun z : {z : Fin (n + 1) → ℂ // z ∈ insert 0 C} ↦ L z.val))
    (hfib : ∀ w, {z : Fin (n + 1) → ℂ | z ∈ insert 0 C ∧ L z = w}.Finite)
    (hcentral : (L ⁻¹' {0}) ∩ insert 0 C = {0})
    (ρ : ℝ) (hρ : 0 < ρ) (δ : (Fin (d + 1) → ℂ) → ℂ)
    (hδ : AnalyticOnNhd ℂ δ (Metric.ball 0 ρ \ {0}))
    (hnz : ∀ x ∈ Metric.ball 0 ρ \ {0}, ¬ (δ =ᶠ[𝓝 x] fun _ ↦ 0))
    (hsheets : ∀ x ∈ (Metric.ball 0 ρ \ {0}) \ {x | δ x = 0},
      ∃ (W : Set (Fin (d + 1) → ℂ)) (r : Fin k → (Fin (d + 1) → ℂ) → (Fin (n + 1) → ℂ)),
      IsOpen W ∧ x ∈ W ∧ W ⊆ (Metric.ball 0 ρ \ {0}) \ {x | δ x = 0} ∧
      (∀ j, AnalyticOnNhd ℂ (r j) W) ∧
      ∀ y ∈ W, Function.Injective (fun j ↦ r j y) ∧
        ∀ z, z ∈ (hfib y).toFinset ↔ ∃ j, r j y = z)
    (hdense : ∀ z ∈ C, L z ∈ Metric.ball 0 ρ →
      z ∈ closure (C ∩ L ⁻¹' ((Metric.ball 0 ρ \ {0}) \ {x | δ x = 0}))) :
    IsClosedAnalytic (Fin (n + 1) → ℂ) (insert 0 C) := by
  obtain ⟨U, hUo, hU0, m, f, hf, hUf⟩ := adim9_vertex_equations_of_good_base n d k C hne hclosed
    hscale L hproper hfib hcentral ρ hρ δ hδ hnz hsheets hdense
  refine adim9_closed_analytic_of_vertex_equations (n + 1) C hclosed hloc
    ⟨U, hUo, ?_, ?_, m, f, hf, ?_⟩
  · simpa only [chartAt_self_eq, OpenPartialHomeomorph.refl_apply, id_eq] using hU0
  · simp only [chartAt_self_eq, OpenPartialHomeomorph.refl_target, subset_univ]
  · intro z hz
    simpa only [chartAt_self_eq, OpenPartialHomeomorph.refl_symm,
      OpenPartialHomeomorph.refl_apply, id_eq] using hUf z hz

/-- Points off two nowhere locally zero functions accumulate at every common point. -/
private theorem adim9_frequently_ne_zero_two {N : Type*} [NormedAddCommGroup N] [NormedSpace ℂ N]
    (W₁ W₂ : Set N) (hW₁ : IsOpen W₁) (hW₂ : IsOpen W₂) (δ₁ δ₂ : N → ℂ)
    (hδ₁ : ContinuousOn δ₁ W₁)
    (hnz₁ : ∀ y ∈ W₁, ¬ (δ₁ =ᶠ[𝓝 y] fun _ ↦ 0))
    (hnz₂ : ∀ y ∈ W₂, ¬ (δ₂ =ᶠ[𝓝 y] fun _ ↦ 0))
    (x : N) (hx₁ : x ∈ W₁) (hx₂ : x ∈ W₂) :
    ∃ᶠ y in 𝓝 x, y ∈ W₁ ∧ y ∈ W₂ ∧ δ₁ y ≠ 0 ∧ δ₂ y ≠ 0 := by
  rw [Filter.frequently_iff]
  intro o ho
  obtain ⟨o', ho'o, ho', hxo'⟩ := mem_nhds_iff.mp ho
  have hO : IsOpen (o' ∩ W₁ ∩ W₂) := (ho'.inter hW₁).inter hW₂
  obtain ⟨y, hδy, hy⟩ := ((Filter.not_eventually.mp (hnz₁ x hx₁)).and_eventually
    (hO.mem_nhds ⟨⟨hxo', hx₁⟩, hx₂⟩)).exists
  have hO' : o' ∩ W₁ ∩ W₂ ∩ {z | δ₁ z ≠ 0} ∈ 𝓝 y :=
    inter_mem (hO.mem_nhds hy)
      ((hδ₁.continuousAt (hW₁.mem_nhds hy.1.2)).preimage_mem_nhds
        (isOpen_compl_singleton.mem_nhds hδy))
  obtain ⟨z, hδz, hz⟩ := ((Filter.not_eventually.mp (hnz₂ y hy.2)).and_eventually
    hO').exists
  exact ⟨z, ho'o hz.1.1.1, hz.1.1.2, hz.1.2, hz.2, hδz⟩

/-- A bounded function, analytic off a set that lies locally in nowhere locally zero
hypersurfaces, continues analytically with the same bound. -/
theorem adim9_local_hypersurface_extension (d : ℕ) (V E : Set (Fin (d + 1) → ℂ))
    (hE : ∀ x ∈ V, ∃ W : Set (Fin (d + 1) → ℂ), IsOpen W ∧ x ∈ W ∧ W ⊆ V ∧
      ∃ δ : (Fin (d + 1) → ℂ) → ℂ, AnalyticOnNhd ℂ δ W ∧
        (∀ y ∈ W, ¬ (δ =ᶠ[𝓝 y] fun _ ↦ 0)) ∧ E ∩ W ⊆ {y | δ y = 0})
    (f : (Fin (d + 1) → ℂ) → ℂ) (hf : AnalyticOnNhd ℂ f (V \ E))
    (M : ℝ) (hb : ∀ x ∈ V \ E, ‖f x‖ ≤ M) :
    ∃ F : (Fin (d + 1) → ℂ) → ℂ,
      AnalyticOnNhd ℂ F V ∧ EqOn F f (V \ E) ∧ ∀ x ∈ V, ‖F x‖ ≤ M := by
  classical
  choose W hWo hxW hWV δ hδ hnz hEW using hE
  have hext : ∀ x (hx : x ∈ V), ∃ F : (Fin (d + 1) → ℂ) → ℂ,
      AnalyticOnNhd ℂ F (W x hx) ∧
      EqOn F f (W x hx \ {y | δ x hx y = 0}) ∧ ∀ y ∈ W x hx, ‖F y‖ ≤ M := by
    intro x hx
    have hsub : W x hx \ {y | δ x hx y = 0} ⊆ V \ E := fun y hy ↦
      ⟨hWV x hx hy.1, fun hyE ↦ hy.2 (hEW x hx ⟨hyE, hy.1⟩)⟩
    obtain ⟨F, hF, hFf, hFb, -⟩ := adim8_hypersurface_extension d (W x hx) (hWo x hx)
      (δ x hx) f (hδ x hx) (hnz x hx) (fun y hy ↦ hf y (hsub hy)) M
      (fun y hy ↦ hb y (hsub hy))
    exact ⟨F, hF, hFf, hFb⟩
  choose F hF hFf hFb using hext
  have hagree : ∀ x (hx : x ∈ V) y (hy : y ∈ V), ∀ z ∈ W x hx ∩ W y hy,
      F x hx z = F y hy z := by
    intro x hx y hy z hz
    refine tendsto_nhds_unique_of_frequently_eq
      (hF x hx z hz.1).continuousAt.tendsto (hF y hy z hz.2).continuousAt.tendsto ?_
    refine (adim9_frequently_ne_zero_two (W x hx) (W y hy) (hWo x hx) (hWo y hy)
      (δ x hx) (δ y hy) (hδ x hx).continuousOn (hnz x hx) (hnz y hy) z hz.1 hz.2).mono ?_
    rintro v ⟨hv₁, hv₂, hδ₁, hδ₂⟩
    rw [hFf x hx ⟨hv₁, hδ₁⟩, hFf y hy ⟨hv₂, hδ₂⟩]
  let G : (Fin (d + 1) → ℂ) → ℂ := fun z ↦ if h : z ∈ V then F z h z else 0
  have hGloc : ∀ x (hx : x ∈ V), ∀ z ∈ W x hx, G z = F x hx z := by
    intro x hx z hz
    have hzV := hWV x hx hz
    simp only [G, hzV, ↓reduceDIte]
    exact hagree z hzV x hx z ⟨hxW z hzV, hz⟩
  have hGa : AnalyticOnNhd ℂ G V := by
    intro x hx
    refine (hF x hx x (hxW x hx)).congr ?_
    filter_upwards [(hWo x hx).mem_nhds (hxW x hx)] with z hz
    exact (hGloc x hx z hz).symm
  refine ⟨G, hGa, ?_, fun x hx ↦ by rw [hGloc x hx x (hxW x hx)]; exact hFb x hx x (hxW x hx)⟩
  intro x hx
  refine tendsto_nhds_unique_of_frequently_eq (hGa x hx.1).continuousAt.tendsto
    (hf x hx).continuousAt.tendsto ?_
  refine (adim9_frequently_ne_zero_two (W x hx.1) (W x hx.1) (hWo x hx.1) (hWo x hx.1)
    (δ x hx.1) (δ x hx.1) (hδ x hx.1).continuousOn (hnz x hx.1) (hnz x hx.1) x
    (hxW x hx.1) (hxW x hx.1)).mono ?_
  rintro v ⟨hv, -, hδv, -⟩
  rw [hGloc x hx.1 v hv, hFf x hx.1 ⟨hv, hδv⟩]

/-- The fibre of a local enumeration by k injective sheets has k points. -/
theorem adim9_fibre_card_of_sheets {n d k : ℕ} (s : (Fin d → ℂ) → Finset (Fin n → ℂ))
    (r : Fin k → (Fin d → ℂ) → (Fin n → ℂ)) (y : Fin d → ℂ)
    (hr : Function.Injective (fun j ↦ r j y) ∧ ∀ z, z ∈ s y ↔ ∃ j, r j y = z) :
    (s y).card = k := by
  classical
  have : s y = Finset.univ.image (fun j ↦ r j y) := by
    ext z
    rw [hr.2 z]
    simp
  rw [this, Finset.card_image_of_injective _ hr.1, Finset.card_univ, Fintype.card_fin]

/-- Padded symmetric sheet coefficients of an observable: over a base whose bad set lies
locally in nowhere locally zero hypersurfaces, with at most N local sheets, the fibre
polynomial padded by a power of X to degree N has coefficients continuing analytically
across the bad set and the vertex. -/
private theorem adim9_cone_padded_coefficients (n d N : ℕ) (C : Set (Fin (n + 1) → ℂ))
    (L : (Fin (n + 1) → ℂ) →L[ℂ] (Fin (d + 1) → ℂ))
    (hfib : ∀ w, {z : Fin (n + 1) → ℂ | z ∈ insert 0 C ∧ L z = w}.Finite)
    (c : ℝ) (hc0 : 0 ≤ c) (hc : ∀ z ∈ insert 0 C, ‖z‖ ≤ c * ‖L z‖)
    (ρ : ℝ) (hρ : 0 < ρ) (E : Set (Fin (d + 1) → ℂ))
    (hE : ∀ x ∈ Metric.ball 0 ρ \ {0}, ∃ W : Set (Fin (d + 1) → ℂ), IsOpen W ∧ x ∈ W ∧
      W ⊆ Metric.ball 0 ρ \ {0} ∧ ∃ δ : (Fin (d + 1) → ℂ) → ℂ, AnalyticOnNhd ℂ δ W ∧
        (∀ y ∈ W, ¬ (δ =ᶠ[𝓝 y] fun _ ↦ 0)) ∧ E ∩ W ⊆ {y | δ y = 0})
    (hsheets : ∀ x ∈ (Metric.ball 0 ρ \ {0}) \ E, ∃ k, k ≤ N ∧
      ∃ (W : Set (Fin (d + 1) → ℂ)) (r : Fin k → (Fin (d + 1) → ℂ) → (Fin (n + 1) → ℂ)),
      IsOpen W ∧ x ∈ W ∧ W ⊆ (Metric.ball 0 ρ \ {0}) \ E ∧
      (∀ j, AnalyticOnNhd ℂ (r j) W) ∧
      ∀ y ∈ W, Function.Injective (fun j ↦ r j y) ∧
        ∀ z, z ∈ (hfib y).toFinset ↔ ∃ j, r j y = z)
    (ℓ : (Fin (n + 1) → ℂ) →L[ℂ] ℂ) :
    ∃ b : Fin N → (Fin (d + 1) → ℂ) → ℂ,
      (∀ i, AnalyticOnNhd ℂ (b i) (Metric.ball 0 ρ)) ∧
      ∀ w ∈ (Metric.ball 0 ρ \ {0}) \ E, ∀ t : ℂ,
        t ^ (N - (hfib w).toFinset.card) *
            (adim9_fibrePolynomial (n + 1) (hfib w).toFinset ℓ).eval t =
          t ^ N + ∑ i : Fin N, b i w * t ^ (i : ℕ) := by
  classical
  set V := Metric.ball (0 : Fin (d + 1) → ℂ) ρ \ {0}
  set D := V \ E
  obtain ⟨R, hRdef⟩ : ∃ R, R = ‖ℓ‖ * c * ρ := ⟨_, rfl⟩
  have hR : 0 ≤ R := by rw [hRdef]; positivity
  let P : (Fin (d + 1) → ℂ) → ℂ[X] := fun w ↦
    X ^ (N - (hfib w).toFinset.card) * adim9_fibrePolynomial (n + 1) (hfib w).toFinset ℓ
  have hbound : ∀ x ∈ D, ∀ z ∈ (hfib x).toFinset, ‖ℓ z‖ ≤ R := by
    intro x hx z hz
    rw [Finite.mem_toFinset] at hz
    obtain ⟨hzC, hzx⟩ := hz
    have hx' : ‖x‖ < ρ := by simpa using hx.1.1
    calc ‖ℓ z‖ ≤ ‖ℓ‖ * ‖z‖ := ℓ.le_opNorm z
      _ ≤ ‖ℓ‖ * (c * ‖x‖) := by
        gcongr
        simpa [hzx] using hc z hzC
      _ ≤ R := by
        rw [hRdef, ← mul_assoc]
        gcongr
  -- local data at a good point: analytic coefficients, monic of degree N, bounded
  have hlocal : ∀ x ∈ D, (∀ i : ℕ, AnalyticAt ℂ (fun w ↦ (P w).coeff i) x) ∧
      (P x).Monic ∧ (P x).natDegree = N ∧ ∀ i : ℕ, ‖(P x).coeff i‖ ≤ (1 + R) ^ N := by
    intro x hx
    obtain ⟨k, hkN, W, r, hWo, hxW, hWD, hra, hr⟩ := hsheets x hx
    obtain ⟨hcoef, hmon⟩ := adim9_sheet_coefficients_aux (n + 1) (d + 1) k W
      (fun w ↦ (hfib w).toFinset) (fun y hy ↦ ⟨W, r, hWo, hy, subset_rfl, hra, hr⟩) ℓ R hR
      (fun y hy ↦ hbound y (hWD hy))
    have hcard : ∀ y ∈ W, (hfib y).toFinset.card = k := fun y hy ↦
      adim9_fibre_card_of_sheets (fun w ↦ (hfib w).toFinset) r y (hr y hy)
    have hPW : ∀ y ∈ W, ∀ i : ℕ, (P y).coeff i = if N - k ≤ i then
        (adim9_fibrePolynomial (n + 1) (hfib y).toFinset ℓ).coeff (i - (N - k)) else 0 := by
      intro y hy i
      simp only [P, hcard y hy, coeff_X_pow_mul']
    obtain ⟨hm, hdeg, hcb, -⟩ := hmon x hxW
    refine ⟨fun i ↦ ?_, ?_, ?_, fun i ↦ ?_⟩
    · have hev : (fun w ↦ (P w).coeff i) =ᶠ[𝓝 x] fun w ↦ if N - k ≤ i then
          (adim9_fibrePolynomial (n + 1) (hfib w).toFinset ℓ).coeff (i - (N - k)) else 0 := by
        filter_upwards [hWo.mem_nhds hxW] with y hy
        exact hPW y hy i
      refine AnalyticAt.congr ?_ hev.symm
      split_ifs
      · exact hcoef _ x hxW
      · exact analyticAt_const
    · exact (monic_X_pow _).mul hm
    · simp only [P, hcard x hxW]
      rw [(monic_X_pow _).natDegree_mul hm, natDegree_X_pow, hdeg]
      omega
    · rw [hPW x hxW i]
      split_ifs
      · exact (hcb _).trans (pow_le_pow_right₀ (by linarith) hkN)
      · simp only [norm_zero]
        positivity
  -- continuation across the bad set, then across the vertex
  have hext : ∀ i : Fin N, ∃ b : (Fin (d + 1) → ℂ) → ℂ,
      AnalyticOnNhd ℂ b (Metric.ball 0 ρ) ∧ EqOn b (fun w ↦ (P w).coeff i) D := by
    intro i
    obtain ⟨F, hF, hFf, hFb⟩ := adim9_local_hypersurface_extension d V E hE
      (fun w ↦ (P w).coeff i) (fun x hx ↦ (hlocal x hx).1 i) ((1 + R) ^ N)
      (fun x hx ↦ (hlocal x hx).2.2.2 i)
    refine ⟨Function.update F 0 (limUnder (𝓝[≠] 0) F),
      adim6_bounded_point_extension d (Metric.ball 0 ρ) Metric.isOpen_ball
        (Metric.mem_ball_self hρ) F hF ⟨_, hFb⟩, ?_⟩
    intro w hw
    have hw0 : w ≠ 0 := hw.1.2
    rw [Function.update_of_ne hw0]
    exact hFf hw
  choose b hb hbeq using hext
  refine ⟨b, hb, ?_⟩
  intro w hw t
  obtain ⟨-, hm, hdeg, -⟩ := hlocal w hw
  have hP : (P w).eval t = t ^ (N - (hfib w).toFinset.card) *
      (adim9_fibrePolynomial (n + 1) (hfib w).toFinset ℓ).eval t := by
    simp [P, eval_mul, eval_pow, eval_X]
  rw [← hP]
  conv_lhs => rw [hm.as_sum, hdeg]
  simp only [eval_add, eval_pow, eval_X, eval_finsetSum, eval_mul, eval_C]
  rw [Finset.sum_range (fun i ↦ (P w).coeff i * t ^ i)]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hbeq i hw]

/-- Padding an enumeration of a finite fibre by the vertex to length N multiplies the
fibre polynomial by a power of X. -/
private theorem adim9_padded_prod (n N : ℕ) (s : Finset (Fin (n + 1) → ℂ)) (hN : s.card ≤ N)
    (ℓ : (Fin (n + 1) → ℂ) →L[ℂ] ℂ) (x : ℂ) :
    ∏ j : Fin N, (x - ℓ (if h : (j : ℕ) < s.card then (s.equivFin.symm ⟨j, h⟩ : _) else 0)) =
      x ^ (N - s.card) * (adim9_fibrePolynomial (n + 1) s ℓ).eval x := by
  classical
  set F : ℕ → ℂ := fun i ↦
    x - ℓ (if h : i < s.card then (s.equivFin.symm ⟨i, h⟩ : _) else 0)
  rw [Fin.prod_univ_eq_prod_range F, ← Nat.add_sub_cancel' hN, Finset.prod_range_add,
    Nat.add_sub_cancel_left, mul_comm]
  congr 1
  · rw [Finset.prod_congr rfl (g := fun _ ↦ x) fun i _ ↦ by simp [F],
      Finset.prod_const, Finset.card_range]
  · rw [← Fin.prod_univ_eq_prod_range F]
    simp only [F, Fin.is_lt, ↓reduceDIte, Fin.eta, adim9_fibrePolynomial, eval_prod, eval_sub,
      eval_X, eval_C]
    rw [← Finset.prod_coe_sort s]
    exact Equiv.prod_comp s.equivFin.symm (fun z : s ↦ x - ℓ z)

/-- Over a padded good base (at most N local sheets off a set lying locally in nowhere
locally zero hypersurfaces, whose preimage is dense in the cone), finitely many monic
observable equations cut out the cone near the vertex. -/
private theorem adim9_vertex_equations_of_padded_base (n d N : ℕ)
    (C : Set (Fin (n + 1) → ℂ)) (hne : C.Nonempty)
    (hclosed : IsClosed {z : {z : Fin (n + 1) → ℂ // z ≠ 0} | z.val ∈ C})
    (hscale : ∀ (t : ℂ), t ≠ 0 → ∀ z ∈ C, t • z ∈ C)
    (L : (Fin (n + 1) → ℂ) →L[ℂ] (Fin (d + 1) → ℂ))
    (hproper : IsProperMap
      (fun z : {z : Fin (n + 1) → ℂ // z ∈ insert 0 C} ↦ L z.val))
    (hfib : ∀ w, {z : Fin (n + 1) → ℂ | z ∈ insert 0 C ∧ L z = w}.Finite)
    (hcentral : (L ⁻¹' {0}) ∩ insert 0 C = {0})
    (ρ : ℝ) (hρ : 0 < ρ) (E : Set (Fin (d + 1) → ℂ))
    (hE : ∀ x ∈ Metric.ball 0 ρ \ {0}, ∃ W : Set (Fin (d + 1) → ℂ), IsOpen W ∧ x ∈ W ∧
      W ⊆ Metric.ball 0 ρ \ {0} ∧ ∃ δ : (Fin (d + 1) → ℂ) → ℂ, AnalyticOnNhd ℂ δ W ∧
        (∀ y ∈ W, ¬ (δ =ᶠ[𝓝 y] fun _ ↦ 0)) ∧ E ∩ W ⊆ {y | δ y = 0})
    (hsheets : ∀ x ∈ (Metric.ball 0 ρ \ {0}) \ E, ∃ k, k ≤ N ∧
      ∃ (W : Set (Fin (d + 1) → ℂ)) (r : Fin k → (Fin (d + 1) → ℂ) → (Fin (n + 1) → ℂ)),
      IsOpen W ∧ x ∈ W ∧ W ⊆ (Metric.ball 0 ρ \ {0}) \ E ∧
      (∀ j, AnalyticOnNhd ℂ (r j) W) ∧
      ∀ y ∈ W, Function.Injective (fun j ↦ r j y) ∧
        ∀ z, z ∈ (hfib y).toFinset ↔ ∃ j, r j y = z)
    (hdense : ∀ z ∈ C, L z ∈ Metric.ball 0 ρ →
      z ∈ closure (C ∩ L ⁻¹' ((Metric.ball 0 ρ \ {0}) \ E))) :
    ∃ U : Set (Fin (n + 1) → ℂ), IsOpen U ∧ (0 : Fin (n + 1) → ℂ) ∈ U ∧
      ∃ (m : ℕ) (f : Fin m → (Fin (n + 1) → ℂ) → ℂ),
        (∀ j, AnalyticOnNhd ℂ (f j) U) ∧
        ∀ z ∈ U, (z ∈ insert 0 C ↔ ∀ j, f j z = 0) := by
  classical
  set B := Metric.ball (0 : Fin (d + 1) → ℂ) ρ
  set D := (B \ {0}) \ E
  set G := C ∩ L ⁻¹' D
  obtain ⟨c, hc0, hc⟩ := adim9_cone_norm_le_of_proper n d C hscale L hproper hcentral
  have hins : IsClosed (insert 0 C) := adim9_closed_insert_zero_of_closed_punctured C hclosed
  have hcard : ∀ w ∈ D, (hfib w).toFinset.card ≤ N := by
    intro w hw
    obtain ⟨k, hkN, W, r, -, hwW, -, -, hr⟩ := hsheets w hw
    rw [adim9_fibre_card_of_sheets (fun w ↦ (hfib w).toFinset) r w (hr w hwW)]
    exact hkN
  let ℓ : Fin (n * N + 1) → (Fin (n + 1) → ℂ) →L[ℂ] ℂ := fun t ↦
    ∑ i : Fin (n + 1), (((t : ℕ) : ℂ) ^ (i : ℕ)) •
      ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (n + 1) ↦ ℂ) i
  have hℓ : ∀ t z, ℓ t z = ∑ i : Fin (n + 1), ((t : ℕ) : ℂ) ^ (i : ℕ) * z i := by
    intro t z
    simp [ℓ, sum_apply]
  choose b hb heq using fun t ↦ adim9_cone_padded_coefficients n d N C L hfib c hc0.le hc ρ hρ
    E hE hsheets (ℓ t)
  let f : Fin (n * N + 1) → (Fin (n + 1) → ℂ) → ℂ := fun t z ↦
    ℓ t z ^ N + ∑ i : Fin N, b t i (L z) * ℓ t z ^ (i : ℕ)
  set U := L ⁻¹' B
  have hUo : IsOpen U := Metric.isOpen_ball.preimage L.continuous
  have hfa : ∀ t, AnalyticOnNhd ℂ (f t) U := by
    intro t z hz
    have hℓa : AnalyticAt ℂ (ℓ t) z := (ℓ t).analyticAt z
    refine (hℓa.pow N).add (Finset.analyticAt_fun_sum _ fun i _ ↦ ?_)
    exact ((hb t i (L z) hz).comp (L.analyticAt z)).mul (hℓa.pow _)
  have hfG : ∀ t, ∀ y ∈ G, f t y = 0 := by
    intro t y hy
    have h := heq t (L y) hy.2 (ℓ t y)
    simp only [f, ← h, adim9_fibrePolynomial, eval_prod, eval_sub, eval_X, eval_C]
    refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (i := y) ?_ (sub_self _))
    rw [Finite.mem_toFinset]
    exact ⟨mem_insert_of_mem _ hy.1, rfl⟩
  have h0G : (0 : Fin (n + 1) → ℂ) ∈ closure G := by
    obtain ⟨x, hx⟩ := hne
    have htend : Tendsto (fun s : ℂ ↦ s • x) (𝓝[≠] 0) (𝓝 0) := by
      have : Tendsto (fun s : ℂ ↦ s • x) (𝓝 0) (𝓝 0) := by
        simpa using (tendsto_id (x := 𝓝 (0 : ℂ))).smul_const x
      exact this.mono_left nhdsWithin_le_nhds
    have hLt : Tendsto (fun s : ℂ ↦ L (s • x)) (𝓝[≠] 0) (𝓝 0) := by
      have := (L.continuous.tendsto 0).comp htend
      rw [map_zero] at this
      exact this
    have hev : ∀ᶠ s in 𝓝[≠] (0 : ℂ), s • x ∈ closure G := by
      filter_upwards [hLt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hρ)),
        self_mem_nhdsWithin] with s hs hs0
      exact hdense _ (hscale s hs0 x hx) hs
    simpa [closure_closure] using mem_closure_of_tendsto htend hev
  have hfwd : ∀ t, ∀ z ∈ U, z ∈ closure G → f t z = 0 := by
    intro t z hz hzG
    exact ((hfa t z hz).continuousAt.continuousWithinAt).eq_const_of_mem_closure hzG (hfG t)
  have hDdense : ∀ w ∈ B, w ∈ closure D := by
    have hpunct : ∀ w ∈ B \ {0}, w ∈ closure D := by
      intro w hw
      rw [mem_closure_iff_frequently]
      obtain ⟨W, hWo, hwW, hWB, δ, -, hnz, hEW⟩ := hE w hw
      exact ((Filter.not_eventually.mp (hnz w hwW)).and_eventually (hWo.mem_nhds hwW)).mono
        fun v hv ↦ ⟨hWB hv.2, fun hvE ↦ hv.1 (hEW ⟨hvE, hv.2⟩)⟩
    intro w hw
    by_cases hw0 : w = 0
    · subst hw0
      have := Module.punctured_nhds_neBot ℂ (Fin (d + 1) → ℂ) (0 : Fin (d + 1) → ℂ)
      have hev : ∀ᶠ v in 𝓝[≠] (0 : Fin (d + 1) → ℂ), v ∈ closure D := by
        filter_upwards [nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds hw),
          self_mem_nhdsWithin] with v hv hv0
        exact hpunct v ⟨hv, hv0⟩
      have hfr : ∃ᶠ v in 𝓝 (0 : Fin (d + 1) → ℂ), v ∈ closure D :=
        hev.frequently.filter_mono nhdsWithin_le_nhds
      simpa [closure_closure] using mem_closure_iff_frequently.mpr hfr
    · exact hpunct w ⟨hw, hw0⟩
  have hbwd : ∀ z ∈ U, (∀ t, f t z = 0) → z ∈ insert 0 C := by
    intro z hz hf0
    obtain ⟨ws, hwsD, hws⟩ := mem_closure_iff_seq_limit.mp (hDdense (L z) hz)
    let s : ℕ → Finset (Fin (n + 1) → ℂ) := fun m ↦ (hfib (ws m)).toFinset
    let Ep : ℕ → Fin N → Fin (n + 1) → ℂ := fun m j ↦
      if h : (j : ℕ) < (s m).card then ((s m).equivFin.symm ⟨j, h⟩ : _) else 0
    have hEmem : ∀ m j, Ep m j ∈ insert 0 C ∧ ‖Ep m j‖ ≤ c * ρ := by
      intro m j
      by_cases h : (j : ℕ) < (s m).card
      · have hmem := ((s m).equivFin.symm ⟨j, h⟩).2
        simp only [s, Finite.mem_toFinset] at hmem
        simp only [Ep, h, ↓reduceDIte]
        refine ⟨hmem.1, ?_⟩
        have hwm : ‖ws m‖ < ρ := by simpa [B] using (hwsD m).1.1
        calc _ ≤ c * ‖L _‖ := hc _ hmem.1
          _ ≤ c * ρ := by rw [hmem.2]; gcongr
      · simp only [Ep, h, ↓reduceDIte, norm_zero]
        exact ⟨mem_insert _ _, by positivity⟩
    have hEb : ∀ m, Ep m ∈ Metric.closedBall (0 : Fin N → Fin (n + 1) → ℂ) (c * ρ) := by
      intro m
      rw [mem_closedBall_zero_iff]
      exact (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j ↦ (hEmem m j).2
    obtain ⟨Y, -, φ, hφ, hY⟩ := tendsto_subseq_of_bounded Metric.isBounded_closedBall hEb
    have hYj : ∀ j, Tendsto (fun m ↦ Ep (φ m) j) atTop (𝓝 (Y j)) :=
      fun j ↦ ((continuous_apply j).tendsto Y).comp hY
    have hYmem : ∀ j, Y j ∈ insert 0 C := fun j ↦
      hins.mem_of_tendsto (hYj j) (Eventually.of_forall fun m ↦ (hEmem (φ m) j).1)
    have hwφ : Tendsto (fun m ↦ ws (φ m)) atTop (𝓝 (L z)) := hws.comp hφ.tendsto_atTop
    have hroot : ∀ t, ∃ j, ℓ t z = ℓ t (Y j) := by
      intro t
      set x := ℓ t z
      have hlhs : Tendsto (fun m ↦ x ^ N + ∑ i : Fin N, b t i (ws (φ m)) * x ^ (i : ℕ))
          atTop (𝓝 (f t z)) := by
        refine tendsto_const_nhds.add (tendsto_finsetSum _ fun i _ ↦ ?_)
        exact (((hb t i (L z) hz).continuousAt.tendsto).comp hwφ).mul tendsto_const_nhds
      have hrhs : Tendsto (fun m ↦ ∏ j, (x - ℓ t (Ep (φ m) j))) atTop
          (𝓝 (∏ j, (x - ℓ t (Y j)))) :=
        tendsto_finsetProd _ fun j _ ↦
          tendsto_const_nhds.sub (((ℓ t).continuous.tendsto _).comp (hYj j))
      have hEq : ∀ m, x ^ N + ∑ i : Fin N, b t i (ws (φ m)) * x ^ (i : ℕ) =
          ∏ j, (x - ℓ t (Ep (φ m) j)) := by
        intro m
        rw [← heq t (ws (φ m)) (hwsD (φ m)) x]
        exact (adim9_padded_prod n N (s (φ m)) (hcard _ (hwsD (φ m))) (ℓ t) x).symm
      have hlim := tendsto_nhds_unique (hlhs.congr hEq) hrhs
      rw [hf0 t] at hlim
      obtain ⟨j, -, hj⟩ := Finset.prod_eq_zero_iff.mp hlim.symm
      exact ⟨j, sub_eq_zero.mp hj⟩
    obtain ⟨j, hj⟩ := adim9_moment_observables_separate n N z Y fun t ↦ by
      obtain ⟨j, hj⟩ := hroot t
      exact ⟨j, by rw [← hℓ, ← hℓ, hj]⟩
    exact hj ▸ hYmem j
  refine ⟨U, hUo, by simp [U, B, hρ], n * N + 1, f, hfa, fun z hz ↦ ⟨fun h t ↦ ?_, hbwd z hz⟩⟩
  rcases h with h | h
  · exact hfwd t z hz (h ▸ h0G)
  · exact hfwd t z hz (hdense z h hz)

/-- Closed analyticity of the cone with its vertex from a padded good base. -/
private theorem adim9_cone_closed_analytic_of_padded_base (n d N : ℕ)
    (C : Set (Fin (n + 1) → ℂ)) (hne : C.Nonempty)
    (hclosed : IsClosed {z : {z : Fin (n + 1) → ℂ // z ≠ 0} | z.val ∈ C})
    (hscale : ∀ (t : ℂ), t ≠ 0 → ∀ z ∈ C, t • z ∈ C)
    (hloc : ∀ x ∈ C, ∃ U : Set (Fin (n + 1) → ℂ), IsOpen U ∧ x ∈ U ∧
      U ⊆ {z | z ≠ 0} ∧ ∃ (m : ℕ) (f : Fin m → (Fin (n + 1) → ℂ) → ℂ),
        (∀ j, AnalyticOnNhd ℂ (f j) U) ∧
        ∀ z ∈ U, (z ∈ C ↔ ∀ j, f j z = 0))
    (L : (Fin (n + 1) → ℂ) →L[ℂ] (Fin (d + 1) → ℂ))
    (hproper : IsProperMap
      (fun z : {z : Fin (n + 1) → ℂ // z ∈ insert 0 C} ↦ L z.val))
    (hfib : ∀ w, {z : Fin (n + 1) → ℂ | z ∈ insert 0 C ∧ L z = w}.Finite)
    (hcentral : (L ⁻¹' {0}) ∩ insert 0 C = {0})
    (ρ : ℝ) (hρ : 0 < ρ) (E : Set (Fin (d + 1) → ℂ))
    (hE : ∀ x ∈ Metric.ball 0 ρ \ {0}, ∃ W : Set (Fin (d + 1) → ℂ), IsOpen W ∧ x ∈ W ∧
      W ⊆ Metric.ball 0 ρ \ {0} ∧ ∃ δ : (Fin (d + 1) → ℂ) → ℂ, AnalyticOnNhd ℂ δ W ∧
        (∀ y ∈ W, ¬ (δ =ᶠ[𝓝 y] fun _ ↦ 0)) ∧ E ∩ W ⊆ {y | δ y = 0})
    (hsheets : ∀ x ∈ (Metric.ball 0 ρ \ {0}) \ E, ∃ k, k ≤ N ∧
      ∃ (W : Set (Fin (d + 1) → ℂ)) (r : Fin k → (Fin (d + 1) → ℂ) → (Fin (n + 1) → ℂ)),
      IsOpen W ∧ x ∈ W ∧ W ⊆ (Metric.ball 0 ρ \ {0}) \ E ∧
      (∀ j, AnalyticOnNhd ℂ (r j) W) ∧
      ∀ y ∈ W, Function.Injective (fun j ↦ r j y) ∧
        ∀ z, z ∈ (hfib y).toFinset ↔ ∃ j, r j y = z)
    (hdense : ∀ z ∈ C, L z ∈ Metric.ball 0 ρ →
      z ∈ closure (C ∩ L ⁻¹' ((Metric.ball 0 ρ \ {0}) \ E))) :
    IsClosedAnalytic (Fin (n + 1) → ℂ) (insert 0 C) := by
  obtain ⟨U, hUo, hU0, m, f, hf, hUf⟩ := adim9_vertex_equations_of_padded_base n d N C hne
    hclosed hscale L hproper hfib hcentral ρ hρ E hE hsheets hdense
  refine adim9_closed_analytic_of_vertex_equations (n + 1) C hclosed hloc
    ⟨U, hUo, ?_, ?_, m, f, hf, ?_⟩
  · simpa only [chartAt_self_eq, OpenPartialHomeomorph.refl_apply, id_eq] using hU0
  · simp only [chartAt_self_eq, OpenPartialHomeomorph.refl_target, subset_univ]
  · intro z hz
    simpa only [chartAt_self_eq, OpenPartialHomeomorph.refl_symm,
      OpenPartialHomeomorph.refl_apply, id_eq] using hUf z hz

/-- A finite injective ring map preserves Krull dimension. -/
theorem adim9_ringKrullDim_eq_of_finite_injective {R S : Type*}
    [CommRing R] [CommRing S] (f : R →+* S) (hf : f.Finite)
    (hinj : Function.Injective f) : ringKrullDim R = ringKrullDim S := by
  let : Algebra R S := f.toAlgebra
  have hint : Algebra.IsIntegral R S := ⟨hf.to_isIntegral⟩
  apply le_antisymm
  · rw [ringKrullDim, Order.krullDim]
    apply iSup_le
    intro l
    obtain ⟨Q, -, hQ, hQo⟩ := Ideal.exists_ideal_over_prime_of_isIntegral l.head.asIdeal
      (⊥ : Ideal S) (by
        change RingHom.ker f ≤ l.head.asIdeal
        rw [(RingHom.injective_iff_ker_eq_bot _).mp hinj]
        exact bot_le)
    have : Q.LiesOver l.head.asIdeal := ⟨hQo.symm⟩
    obtain ⟨L, hL, -, -⟩ := Ideal.exists_ltSeries_of_hasGoingUp l Q
    rw [← hL]
    exact Order.LTSeries.length_le_krullDim L
  · exact Order.krullDim_le_of_strictMono (PrimeSpectrum.comap (algebraMap R S)) fun I J hIJ ↦ by
      change Ideal.under R I.asIdeal < Ideal.under R J.asIdeal
      exact Ideal.IsIntegral.under_lt_under hIJ

/-- Finite parameters into a domain of the parameter dimension are injective: a nonzero
kernel would cut the dimension of the parameter germ ring. -/
theorem adim9_injective_of_finite_of_dim (d : ℕ) {B : Type*} [CommRing B] [IsDomain B]
    (θ : AnalyticGerm (d + 1) →+* B) (hθ : θ.Finite)
    (hdim : ringKrullDim B = ((d + 1 : ℕ) : WithBot ℕ∞)) : Function.Injective θ := by
  let : NoZeroDivisors (AnalyticGerm (d + 1)) := analyticGerm_noZeroDivisors_succ
  rw [injective_iff_map_eq_zero]
  intro a ha
  by_contra ha0
  have hfin : (RingHom.kerLift θ).Finite :=
    RingHom.Finite.of_comp_finite (f := Ideal.Quotient.mk (RingHom.ker θ)) hθ
  have heq := adim9_ringKrullDim_eq_of_finite_injective _ hfin (RingHom.kerLift_injective θ)
  have hle := ringKrullDim_succ_le_of_surjective (Ideal.Quotient.mk (RingHom.ker θ))
    Ideal.Quotient.mk_surjective (mem_nonZeroDivisors_of_ne_zero ha0)
    (Ideal.Quotient.eq_zero_iff_mem.mpr ha)
  rw [heq, hdim, adim6_parameter_dimension] at hle
  have : (((d + 1 : ℕ) : ℕ∞) + 1 : WithBot ℕ∞) ≤ ((d + 1 : ℕ) : ℕ∞) := hle
  norm_cast at this
  simp at this

/-- Along injective parameters into a domain of dimension d + 1, a nonzero parameter
function cuts out a germ of dimension at most d. -/
private theorem adim9_dim_drop_of_injective (d : ℕ) {B : Type*} [CommRing B] [IsDomain B]
    (θ : AnalyticGerm (d + 1) →+* B) (hinj : Function.Injective θ)
    (hdim : ringKrullDim B = ((d + 1 : ℕ) : WithBot ℕ∞))
    (δ : AnalyticGerm (d + 1)) (hδ : δ ≠ 0) :
    ringKrullDim (B ⧸ Ideal.span {θ δ}) ≤ ((d : ℕ) : WithBot ℕ∞) := by
  have hle := ringKrullDim_quotient_succ_le_of_nonZeroDivisor
    (mem_nonZeroDivisors_of_ne_zero ((map_ne_zero_iff θ hinj).mpr hδ))
  rw [hdim, ← WithBot.coe_natCast, ← WithBot.coe_one] at hle
  generalize ringKrullDim (B ⧸ Ideal.span {θ δ}) = x at hle ⊢
  induction x using WithBot.recBotCoe with
  | bot => exact bot_le
  | coe e =>
    rw [← WithBot.coe_add, WithBot.coe_le_coe] at hle
    induction e using ENat.recTopCoe with
    | top => simp at hle
    | coe e =>
      have h : e + 1 ≤ d + 1 := by exact_mod_cast hle
      exact_mod_cast (show e ≤ d by omega)

/-- Finitely many nowhere locally zero functions are simultaneously nonzero at points
accumulating at every common point of their domains. -/
theorem adim9_frequently_ne_zero_finset {N ι : Type*} [TopologicalSpace N]
    (s : Finset ι) (W : ι → Set N) (hW : ∀ i ∈ s, IsOpen (W i)) (δ : ι → N → ℂ)
    (hδ : ∀ i ∈ s, ContinuousOn (δ i) (W i))
    (hnz : ∀ i ∈ s, ∀ y ∈ W i, ¬ (δ i =ᶠ[𝓝 y] fun _ ↦ 0))
    (x : N) (hx : ∀ i ∈ s, x ∈ W i) :
    ∃ᶠ v in 𝓝 x, ∀ i ∈ s, v ∈ W i ∧ δ i v ≠ 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hT : IsOpen {v | ∀ i ∈ s, v ∈ W i ∧ δ i v ≠ 0} := by
      have : {v | ∀ i ∈ s, v ∈ W i ∧ δ i v ≠ 0} = ⋂ i ∈ s, (W i ∩ δ i ⁻¹' {0}ᶜ) := by
        ext v
        simp
      rw [this]
      exact isOpen_biInter_finset fun i hi ↦
        (hδ i (Finset.mem_insert_of_mem hi)).isOpen_inter_preimage
          (hW i (Finset.mem_insert_of_mem hi)) isOpen_compl_singleton
    have ha' := Finset.mem_insert_self a s
    have hfr := (ih (fun i hi ↦ hW i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hδ i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hnz i (Finset.mem_insert_of_mem hi))
      fun i hi ↦ hx i (Finset.mem_insert_of_mem hi)).and_eventually
      ((hW a ha').mem_nhds (hx a ha'))
    rw [Filter.frequently_iff]
    intro o ho
    obtain ⟨o', ho'o, ho', hxo'⟩ := mem_nhds_iff.mp ho
    obtain ⟨y, ⟨hys, hya⟩, hyo⟩ := (hfr.and_eventually (ho'.mem_nhds hxo')).exists
    have hO : {v | ∀ i ∈ s, v ∈ W i ∧ δ i v ≠ 0} ∩ W a ∩ o' ∈ 𝓝 y :=
      ((hT.inter (hW a ha')).inter ho').mem_nhds ⟨⟨hys, hya⟩, hyo⟩
    obtain ⟨z, hδz, hz⟩ := ((Filter.not_eventually.mp (hnz a ha' y hya)).and_eventually hO).exists
    refine ⟨z, ho'o hz.2, fun i hi ↦ ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact ⟨hz.1.2, hδz⟩
    · exact hz.1.1 i hi

/-- Local sheets of the cone over L near each point of a fibre glue, by properness, to a
neighbourhood of the fibre's parameter with one nowhere locally zero function off which
the whole fibre is given by boundedly many injective analytic sheets. -/
private theorem adim9_local_good_base (n d : ℕ) (C : Set (Fin (n + 1) → ℂ))
    (L : (Fin (n + 1) → ℂ) →L[ℂ] (Fin (d + 1) → ℂ))
    (hproper : IsProperMap
      (fun z : {z : Fin (n + 1) → ℂ // z ∈ insert 0 C} ↦ L z.val))
    (hfib : ∀ w, {z : Fin (n + 1) → ℂ | z ∈ insert 0 C ∧ L z = w}.Finite)
    (hlocal : ∀ y ∈ C, ∀ O' ∈ 𝓝 y, ∃ (O : Set (Fin (n + 1) → ℂ)) (V : Set (Fin (d + 1) → ℂ))
      (δ : (Fin (d + 1) → ℂ) → ℂ) (K : ℕ), IsOpen O ∧ y ∈ O ∧ O ⊆ O' ∧ IsOpen V ∧
      L y ∈ V ∧ AnalyticOnNhd ℂ δ V ∧ (∀ w ∈ V, ¬ (δ =ᶠ[𝓝 w] fun _ ↦ 0)) ∧
      ∀ w ∈ V, δ w ≠ 0 → ∃ k, k ≤ K ∧ ∃ (W : Set (Fin (d + 1) → ℂ))
        (r : Fin k → (Fin (d + 1) → ℂ) → (Fin (n + 1) → ℂ)),
        IsOpen W ∧ w ∈ W ∧ (∀ j, AnalyticOnNhd ℂ (r j) W) ∧
        ∀ v ∈ W, Function.Injective (fun j ↦ r j v) ∧
          ∀ z, (z ∈ C ∧ z ∈ O ∧ L z = v) ↔ ∃ j, r j v = z)
    (w₀ : Fin (d + 1) → ℂ) (hw₀ : w₀ ≠ 0) :
    ∃ (U : Set (Fin (d + 1) → ℂ)) (δ : (Fin (d + 1) → ℂ) → ℂ) (M : ℕ),
      IsOpen U ∧ w₀ ∈ U ∧ (0 : Fin (d + 1) → ℂ) ∉ U ∧ AnalyticOnNhd ℂ δ U ∧
      (∀ w ∈ U, ¬ (δ =ᶠ[𝓝 w] fun _ ↦ 0)) ∧
      ∀ v ∈ U, δ v ≠ 0 → ∃ k, k ≤ M ∧ ∃ (W : Set (Fin (d + 1) → ℂ))
        (r : Fin k → (Fin (d + 1) → ℂ) → (Fin (n + 1) → ℂ)),
        IsOpen W ∧ v ∈ W ∧ W ⊆ U ∧ (∀ j, AnalyticOnNhd ℂ (r j) W) ∧
        ∀ v' ∈ W, Function.Injective (fun j ↦ r j v') ∧
          ∀ z, z ∈ (hfib v').toFinset ↔ ∃ j, r j v' = z := by
  classical
  set F := (hfib w₀).toFinset
  have hFC : ∀ y ∈ F, y ∈ C := by
    intro y hy
    rw [Finite.mem_toFinset] at hy
    rcases hy with ⟨rfl | hyC, hLy⟩
    · exact absurd (by simpa using hLy.symm) hw₀
    · exact hyC
  obtain ⟨Us, hUs, hdisj⟩ := (hfib w₀).t2_separation
  choose! O V δ K hOo hyO hOU hVo hyV hδ hnz hsh using fun y (hy : y ∈ F) ↦
    hlocal y (hFC y hy) (Us y) ((hUs y).2.mem_nhds (hUs y).1)
  -- parameters near w₀ have their whole fibre inside the union of the O y
  set p := fun z : {z : Fin (n + 1) → ℂ // z ∈ insert 0 C} ↦ L z.val
  set S := {z : {z : Fin (n + 1) → ℂ // z ∈ insert 0 C} | z.val ∉ ⋃ y ∈ F, O y}
  have hS : IsClosed S :=
    (isOpen_biUnion fun y hy ↦ hOo y hy).isClosed_compl.preimage continuous_subtype_val
  set U := (p '' S)ᶜ ∩ {0}ᶜ ∩ ⋂ y ∈ F, V y
  have hUo : IsOpen U :=
    ((hproper.isClosedMap S hS).isOpen_compl.inter isOpen_compl_singleton).inter
      (isOpen_biInter_finset fun y hy ↦ hVo y hy)
  have hcover : ∀ v ∈ U, ∀ z, z ∈ insert 0 C → L z = v → ∃ y ∈ F, z ∈ O y := by
    intro v hv z hz hzv
    by_contra h
    push Not at h
    exact hv.1.1 ⟨⟨z, hz⟩, by simpa [S] using h, hzv⟩
  have hw₀U : w₀ ∈ U := by
    refine ⟨⟨?_, hw₀⟩, mem_iInter₂.mpr fun y hy ↦ ?_⟩
    · rintro ⟨z, hzS, hzw⟩
      have hzF : z.val ∈ F := by
        rw [Finite.mem_toFinset]
        exact ⟨z.2, hzw⟩
      exact hzS (mem_biUnion hzF (hyO _ hzF))
    · have := hyV y hy
      rw [show L y = w₀ from ((Finite.mem_toFinset _).mp hy).2] at this
      exact this
  have hUV : ∀ v ∈ U, ∀ y ∈ F, v ∈ V y := fun v hv y hy ↦ mem_iInter₂.mp hv.2 y hy
  refine ⟨U, fun w ↦ ∏ y ∈ F, δ y w, ∑ y ∈ F, K y, hUo, hw₀U, fun h ↦ h.1.2 rfl,
    fun w hw ↦ Finset.analyticAt_fun_prod _ fun y hy ↦ hδ y hy w (hUV w hw y hy), ?_, ?_⟩
  · intro w hw hev
    have hfr := adim9_frequently_ne_zero_finset F V hVo δ
      (fun y hy ↦ (hδ y hy).continuousOn) hnz w fun y hy ↦ hUV w hw y hy
    obtain ⟨v, hv, hv0⟩ := (hfr.and_eventually hev).exists
    exact (Finset.prod_ne_zero_iff.mpr fun y hy ↦ (hv y hy).2) hv0
  · intro v hv hδv
    have hδy : ∀ y ∈ F, δ y v ≠ 0 := fun y hy ↦ Finset.prod_ne_zero_iff.mp hδv y hy
    choose! k hkK W r hWo hvW hra hr using fun y (hy : y ∈ F) ↦
      hsh y hy v (hUV v hv y hy) (hδy y hy)
    let σ := Σ y : F, Fin (k y)
    let e := Fintype.equivFin σ
    let R : Fin (Fintype.card σ) → (Fin (d + 1) → ℂ) → (Fin (n + 1) → ℂ) := fun j ↦
      r (e.symm j).1 (e.symm j).2
    set W' := U ∩ ⋂ y ∈ F, W y
    have hW'o : IsOpen W' := hUo.inter (isOpen_biInter_finset fun y hy ↦ hWo y hy)
    have hW'W : ∀ v' ∈ W', ∀ y ∈ F, v' ∈ W y := fun v' hv' y hy ↦ mem_iInter₂.mp hv'.2 y hy
    refine ⟨Fintype.card σ, ?_, W', R, hW'o, ⟨hv, mem_iInter₂.mpr fun y hy ↦ hvW y hy⟩,
      inter_subset_left, fun j ↦ ?_, fun v' hv' ↦ ⟨?_, fun z ↦ ?_⟩⟩
    · rw [Fintype.card_sigma, ← Finset.sum_coe_sort F K]
      exact Finset.sum_le_sum fun y _ ↦ by simpa using hkK y y.2
    · exact (hra _ (e.symm j).1.2 _).mono fun v' hv' ↦ hW'W v' hv' _ (e.symm j).1.2
    · have key : ∀ a b : σ, r a.1 a.2 v' = r b.1 b.2 v' → a = b := by
        rintro ⟨y₁, j₁⟩ ⟨y₂, j₂⟩ h
        have hz₁ := ((hr y₁ y₁.2 v' (hW'W v' hv' _ y₁.2)).2 _).mpr ⟨j₁, rfl⟩
        have hz₂ := ((hr y₂ y₂.2 v' (hW'W v' hv' _ y₂.2)).2 _).mpr ⟨j₂, h.symm⟩
        have hy : y₁ = y₂ := by
          by_contra hne
          have hne' : y₁.val ≠ y₂.val := fun h ↦ hne (Subtype.ext h)
          have hd := hdisj ((Finite.mem_toFinset _).mp y₁.2) ((Finite.mem_toFinset _).mp y₂.2)
            hne'
          exact Set.disjoint_left.mp hd (hOU _ y₁.2 hz₁.2.1) (hOU _ y₂.2 hz₂.2.1)
        subst hy
        have := (hr y₁ y₁.2 v' (hW'W v' hv' _ y₁.2)).1 h
        simp only at this
        subst this
        rfl
      intro i j hij
      exact e.symm.injective (key _ _ hij)
    · rw [Finite.mem_toFinset]
      constructor
      · rintro ⟨hz, hzv⟩
        have hv'0 : v' ≠ 0 := fun h ↦ hv'.1.1.2 h
        have hzC : z ∈ C := by
          rcases hz with rfl | hzC
          · exact absurd (by simpa using hzv.symm) hv'0
          · exact hzC
        obtain ⟨y, hy, hzy⟩ := hcover v' hv'.1 z hz hzv
        obtain ⟨j, hj⟩ := ((hr y hy v' (hW'W v' hv' y hy)).2 z).mp ⟨hzC, hzy, hzv⟩
        refine ⟨e ⟨⟨y, hy⟩, j⟩, ?_⟩
        change (fun x : σ ↦ r x.1 x.2 v') (e.symm (e _)) = z
        rw [e.symm_apply_apply]
        exact hj
      · rintro ⟨j, rfl⟩
        obtain ⟨hzC, -, hzv⟩ := ((hr _ (e.symm j).1.2 v'
          (hW'W v' hv' _ (e.symm j).1.2)).2 _).mpr ⟨(e.symm j).2, rfl⟩
        exact ⟨mem_insert_of_mem _ hzC, hzv⟩

/-- Scaling by a nonzero constant preserves the number of points in a punctured fibre of
a homogeneous cone. -/
private theorem adim9_fibre_card_smul (n d : ℕ) (C : Set (Fin (n + 1) → ℂ))
    (hscale : ∀ (t : ℂ), t ≠ 0 → ∀ z ∈ C, t • z ∈ C)
    (L : (Fin (n + 1) → ℂ) →L[ℂ] (Fin (d + 1) → ℂ))
    (hfib : ∀ w, {z : Fin (n + 1) → ℂ | z ∈ insert 0 C ∧ L z = w}.Finite)
    (w : Fin (d + 1) → ℂ) (hw : w ≠ 0) (t : ℂ) (ht : t ≠ 0) :
    (hfib (t • w)).toFinset.card = (hfib w).toFinset.card := by
  classical
  have hC : ∀ z v, v ≠ 0 → z ∈ insert 0 C → L z = v → z ∈ C := by
    rintro z v hv (rfl | hz) hzv
    · exact absurd (by simpa using hzv.symm) hv
    · exact hz
  have htw : t • w ≠ 0 := smul_ne_zero ht hw
  have : (hfib (t • w)).toFinset = (hfib w).toFinset.image (fun z ↦ t • z) := by
    ext z
    simp only [Finite.mem_toFinset, Finset.mem_image, mem_ofPred_eq]
    constructor
    · rintro ⟨hz, hzw⟩
      refine ⟨t⁻¹ • z, ⟨mem_insert_of_mem _ (hscale _ (inv_ne_zero ht) z
        (hC z _ htw hz hzw)), ?_⟩, smul_inv_smul₀ ht z⟩
      rw [map_smul, hzw, inv_smul_smul₀ ht]
    · rintro ⟨y, ⟨hy, hyw⟩, rfl⟩
      exact ⟨mem_insert_of_mem _ (hscale t ht y (hC y w hw hy hyw)), by rw [map_smul, hyw]⟩
  rw [this, Finset.card_image_of_injective _ (smul_right_injective _ ht)]

open scoped Pointwise in
/-- From local sheets of the cone over L at its points, a padded good base on every
punctured ball: a uniform bound on the local sheet count (by homogeneity and compactness
of the unit sphere), the bad set locally inside nowhere locally zero hypersurfaces, and
local good bases around every nonzero parameter. -/
private theorem adim9_padded_base_of_local_sheets (n d : ℕ) (C : Set (Fin (n + 1) → ℂ))
    (hscale : ∀ (t : ℂ), t ≠ 0 → ∀ z ∈ C, t • z ∈ C)
    (L : (Fin (n + 1) → ℂ) →L[ℂ] (Fin (d + 1) → ℂ))
    (hproper : IsProperMap
      (fun z : {z : Fin (n + 1) → ℂ // z ∈ insert 0 C} ↦ L z.val))
    (hfib : ∀ w, {z : Fin (n + 1) → ℂ | z ∈ insert 0 C ∧ L z = w}.Finite)
    (hlocal : ∀ y ∈ C, ∀ O' ∈ 𝓝 y, ∃ (O : Set (Fin (n + 1) → ℂ)) (V : Set (Fin (d + 1) → ℂ))
      (δ : (Fin (d + 1) → ℂ) → ℂ) (K : ℕ), IsOpen O ∧ y ∈ O ∧ O ⊆ O' ∧ IsOpen V ∧
      L y ∈ V ∧ AnalyticOnNhd ℂ δ V ∧ (∀ w ∈ V, ¬ (δ =ᶠ[𝓝 w] fun _ ↦ 0)) ∧
      ∀ w ∈ V, δ w ≠ 0 → ∃ k, k ≤ K ∧ ∃ (W : Set (Fin (d + 1) → ℂ))
        (r : Fin k → (Fin (d + 1) → ℂ) → (Fin (n + 1) → ℂ)),
        IsOpen W ∧ w ∈ W ∧ (∀ j, AnalyticOnNhd ℂ (r j) W) ∧
        ∀ v ∈ W, Function.Injective (fun j ↦ r j v) ∧
          ∀ z, (z ∈ C ∧ z ∈ O ∧ L z = v) ↔ ∃ j, r j v = z)
    (ρ : ℝ) :
    ∃ (N : ℕ) (E : Set (Fin (d + 1) → ℂ)),
      (∀ x ∈ Metric.ball 0 ρ \ {0}, ∃ W : Set (Fin (d + 1) → ℂ), IsOpen W ∧ x ∈ W ∧
        W ⊆ Metric.ball 0 ρ \ {0} ∧ ∃ δ : (Fin (d + 1) → ℂ) → ℂ, AnalyticOnNhd ℂ δ W ∧
          (∀ y ∈ W, ¬ (δ =ᶠ[𝓝 y] fun _ ↦ 0)) ∧ E ∩ W ⊆ {y | δ y = 0}) ∧
      (∀ x ∈ (Metric.ball 0 ρ \ {0}) \ E, ∃ k, k ≤ N ∧
        ∃ (W : Set (Fin (d + 1) → ℂ)) (r : Fin k → (Fin (d + 1) → ℂ) → (Fin (n + 1) → ℂ)),
        IsOpen W ∧ x ∈ W ∧ W ⊆ (Metric.ball 0 ρ \ {0}) \ E ∧
        (∀ j, AnalyticOnNhd ℂ (r j) W) ∧
        ∀ y ∈ W, Function.Injective (fun j ↦ r j y) ∧
          ∀ z, z ∈ (hfib y).toFinset ↔ ∃ j, r j y = z) ∧
      ∀ w₀ : Fin (d + 1) → ℂ, w₀ ≠ 0 → ∃ (U : Set (Fin (d + 1) → ℂ))
        (δ : (Fin (d + 1) → ℂ) → ℂ), IsOpen U ∧ w₀ ∈ U ∧ (0 : Fin (d + 1) → ℂ) ∉ U ∧
        AnalyticOnNhd ℂ δ U ∧ (∀ w ∈ U, ¬ (δ =ᶠ[𝓝 w] fun _ ↦ 0)) ∧
        ∀ v ∈ U, δ v ≠ 0 → v ∉ E := by
  classical
  let Good : (Fin (d + 1) → ℂ) → Prop := fun v ↦ ∃ (k : ℕ) (W : Set (Fin (d + 1) → ℂ))
    (r : Fin k → (Fin (d + 1) → ℂ) → (Fin (n + 1) → ℂ)),
    IsOpen W ∧ v ∈ W ∧ (∀ j, AnalyticOnNhd ℂ (r j) W) ∧
    ∀ y ∈ W, Function.Injective (fun j ↦ r j y) ∧
      ∀ z, z ∈ (hfib y).toFinset ↔ ∃ j, r j y = z
  have hA := adim9_local_good_base n d C L hproper hfib hlocal
  have hgoodA : ∀ w₀ : Fin (d + 1) → ℂ, w₀ ≠ 0 → ∃ (U : Set (Fin (d + 1) → ℂ))
      (δ : (Fin (d + 1) → ℂ) → ℂ) (M : ℕ), IsOpen U ∧ w₀ ∈ U ∧
      (0 : Fin (d + 1) → ℂ) ∉ U ∧ AnalyticOnNhd ℂ δ U ∧
      (∀ w ∈ U, ¬ (δ =ᶠ[𝓝 w] fun _ ↦ 0)) ∧
      ∀ v ∈ U, δ v ≠ 0 → Good v ∧ (hfib v).toFinset.card ≤ M := by
    intro w₀ hw₀
    obtain ⟨U, δ, M, hUo, hw₀U, h0U, hδ, hnz, hsh⟩ := hA w₀ hw₀
    refine ⟨U, δ, M, hUo, hw₀U, h0U, hδ, hnz, fun v hv hδv ↦ ?_⟩
    obtain ⟨k, hkM, W, r, hWo, hvW, -, hra, hr⟩ := hsh v hv hδv
    refine ⟨⟨k, W, r, hWo, hvW, hra, hr⟩, ?_⟩
    rw [adim9_fibre_card_of_sheets (fun w ↦ (hfib w).toFinset) r v (hr v hvW)]
    exact hkM
  -- a uniform bound on the sheet count over good parameters
  choose! U δ M hUo hw₀U h0U hδ hnz hUgood using hgoodA
  have hsphere : Metric.sphere (0 : Fin (d + 1) → ℂ) 1 ⊆ ⋃ w ∈ Metric.sphere 0 1, U w :=
    fun w hw ↦ mem_biUnion hw (hw₀U w (ne_zero_of_mem_unit_sphere ⟨w, hw⟩))
  obtain ⟨T, hTS, hTfin, hTcov⟩ :=
    (isCompact_sphere (0 : Fin (d + 1) → ℂ) 1).elim_finite_subcover_image
    (fun w hw ↦ hUo w (ne_zero_of_mem_unit_sphere ⟨w, hw⟩)) hsphere
  set N := ∑ w ∈ hTfin.toFinset, M w
  have hbound : ∀ v, v ≠ 0 → ∀ (k : ℕ) (W : Set (Fin (d + 1) → ℂ))
      (r : Fin k → (Fin (d + 1) → ℂ) → (Fin (n + 1) → ℂ)), IsOpen W → v ∈ W →
      (∀ y ∈ W, Function.Injective (fun j ↦ r j y) ∧
        ∀ z, z ∈ (hfib y).toFinset ↔ ∃ j, r j y = z) → k ≤ N := by
    intro v hv k W r hWo hvW hr
    have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv
    set t : ℂ := ((‖v‖⁻¹ : ℝ) : ℂ)
    have ht : t ≠ 0 := by simp [t, hnv.ne']
    have htv : t • v ∈ Metric.sphere (0 : Fin (d + 1) → ℂ) 1 := by
      simp [t, norm_smul, Complex.norm_real, hnv.ne']
    obtain ⟨w, hwT, htvw⟩ := mem_iUnion₂.mp (hTcov htv)
    have hwS := hTS hwT
    have hw0 : w ≠ 0 := ne_zero_of_mem_unit_sphere ⟨w, hwS⟩
    have hO : t • W ∩ U w ∈ 𝓝 (t • v) :=
      ((hWo.smul₀ ht).inter (hUo w hw0)).mem_nhds ⟨smul_mem_smul_set hvW, htvw⟩
    obtain ⟨u, hδu, ⟨v', hv'W, rfl⟩, huU⟩ :=
      ((Filter.not_eventually.mp (hnz w hw0 _ htvw)).and_eventually hO).exists
    have hv'0 : v' ≠ 0 := by
      rintro rfl
      exact h0U w hw0 (by simpa using huU)
    have hcard := (hUgood w hw0 _ huU hδu).2
    rw [adim9_fibre_card_smul n d C hscale L hfib v' hv'0 t ht,
      adim9_fibre_card_of_sheets (fun w ↦ (hfib w).toFinset) r v' (hr v' hv'W)] at hcard
    refine hcard.trans ?_
    exact Finset.single_le_sum (f := M) (fun _ _ ↦ Nat.zero_le _)
      ((Finite.mem_toFinset hTfin).mpr hwT)
  refine ⟨N, {v | ¬ Good v}, ?_, ?_, fun w₀ hw₀ ↦ ⟨U w₀, δ w₀, hUo w₀ hw₀, hw₀U w₀ hw₀,
    h0U w₀ hw₀, hδ w₀ hw₀, hnz w₀ hw₀, fun v hv hδv hvE ↦ hvE (hUgood w₀ hw₀ v hv hδv).1⟩⟩
  · intro x hx
    have hBo : IsOpen (Metric.ball (0 : Fin (d + 1) → ℂ) ρ \ {0}) :=
      Metric.isOpen_ball.sdiff isClosed_singleton
    refine ⟨U x ∩ (Metric.ball 0 ρ \ {0}), (hUo x hx.2).inter hBo, ⟨hw₀U x hx.2, hx⟩,
      inter_subset_right, δ x, (hδ x hx.2).mono inter_subset_left,
      fun y hy ↦ hnz x hx.2 y hy.1, ?_⟩
    rintro v ⟨hvE, hvU, -⟩
    by_contra hδv
    exact hvE (hUgood x hx.2 v hvU hδv).1
  · rintro x ⟨hxB, hxG⟩
    simp only [mem_ofPred_eq, not_not] at hxG
    obtain ⟨k, W, r, hWo, hxW, hra, hr⟩ := hxG
    have hBo : IsOpen (Metric.ball (0 : Fin (d + 1) → ℂ) ρ \ {0}) :=
      Metric.isOpen_ball.sdiff isClosed_singleton
    refine ⟨k, hbound x hxB.2 k W r hWo hxW hr, W ∩ (Metric.ball 0 ρ \ {0}), r,
      hWo.inter hBo, ⟨hxW, hxB⟩, fun v hv ↦ ⟨hv.2, ?_⟩,
      fun j ↦ (hra j).mono inter_subset_left, fun y hy ↦ hr y hy.1⟩
    simp only [mem_ofPred_eq, not_not]
    exact ⟨k, W ∩ (Metric.ball 0 ρ \ {0}), r, hWo.inter hBo, hv,
      fun j ↦ (hra j).mono inter_subset_left, fun y hy ↦ hr y hy.1⟩

/-- Closed analyticity of the cone with its vertex from local sheets over L at its points
and thinness of the preimages of hypersurfaces (no piece of the cone lies over a nowhere
locally zero analytic hypersurface). -/
private theorem adim9_cone_closed_analytic_of_local_sheets (n d : ℕ)
    (C : Set (Fin (n + 1) → ℂ)) (hzero : (0 : Fin (n + 1) → ℂ) ∉ C) (hne : C.Nonempty)
    (hclosed : IsClosed {z : {z : Fin (n + 1) → ℂ // z ≠ 0} | z.val ∈ C})
    (hscale : ∀ (t : ℂ), t ≠ 0 → ∀ z ∈ C, t • z ∈ C)
    (hloc : ∀ x ∈ C, ∃ U : Set (Fin (n + 1) → ℂ), IsOpen U ∧ x ∈ U ∧
      U ⊆ {z | z ≠ 0} ∧ ∃ (m : ℕ) (f : Fin m → (Fin (n + 1) → ℂ) → ℂ),
        (∀ j, AnalyticOnNhd ℂ (f j) U) ∧
        ∀ z ∈ U, (z ∈ C ↔ ∀ j, f j z = 0))
    (L : (Fin (n + 1) → ℂ) →L[ℂ] (Fin (d + 1) → ℂ))
    (hproper : IsProperMap
      (fun z : {z : Fin (n + 1) → ℂ // z ∈ insert 0 C} ↦ L z.val))
    (hfib : ∀ w, {z : Fin (n + 1) → ℂ | z ∈ insert 0 C ∧ L z = w}.Finite)
    (hcentral : (L ⁻¹' {0}) ∩ insert 0 C = {0})
    (hlocal : ∀ y ∈ C, ∀ O' ∈ 𝓝 y, ∃ (O : Set (Fin (n + 1) → ℂ)) (V : Set (Fin (d + 1) → ℂ))
      (δ : (Fin (d + 1) → ℂ) → ℂ) (K : ℕ), IsOpen O ∧ y ∈ O ∧ O ⊆ O' ∧ IsOpen V ∧
      L y ∈ V ∧ AnalyticOnNhd ℂ δ V ∧ (∀ w ∈ V, ¬ (δ =ᶠ[𝓝 w] fun _ ↦ 0)) ∧
      ∀ w ∈ V, δ w ≠ 0 → ∃ k, k ≤ K ∧ ∃ (W : Set (Fin (d + 1) → ℂ))
        (r : Fin k → (Fin (d + 1) → ℂ) → (Fin (n + 1) → ℂ)),
        IsOpen W ∧ w ∈ W ∧ (∀ j, AnalyticOnNhd ℂ (r j) W) ∧
        ∀ v ∈ W, Function.Injective (fun j ↦ r j v) ∧
          ∀ z, (z ∈ C ∧ z ∈ O ∧ L z = v) ↔ ∃ j, r j v = z)
    (hthin : ∀ y ∈ C, ∀ V : Set (Fin (d + 1) → ℂ), IsOpen V → L y ∈ V →
      ∀ h : (Fin (d + 1) → ℂ) → ℂ, AnalyticOnNhd ℂ h V →
        (∀ w ∈ V, ¬ (h =ᶠ[𝓝 w] fun _ ↦ 0)) →
        y ∈ closure (C ∩ L ⁻¹' {w | w ∈ V ∧ h w ≠ 0})) :
    IsClosedAnalytic (Fin (n + 1) → ℂ) (insert 0 C) := by
  obtain ⟨N, E, hE, hsheets, hgood⟩ :=
    adim9_padded_base_of_local_sheets n d C hscale L hproper hfib hlocal 1
  refine adim9_cone_closed_analytic_of_padded_base n d N C hne hclosed hscale hloc L hproper
    hfib hcentral 1 one_pos E hE hsheets fun z hz hzB ↦ ?_
  have hLz : L z ≠ 0 := by
    intro h
    have : z ∈ (L ⁻¹' {0}) ∩ insert 0 C := ⟨h, mem_insert_of_mem _ hz⟩
    rw [hcentral, mem_singleton_iff] at this
    exact hzero (this ▸ hz)
  obtain ⟨U, δ, hUo, hzU, h0U, hδ, hnz, hUE⟩ := hgood (L z) hLz
  refine closure_mono ?_ (hthin z hz (U ∩ Metric.ball 0 1) (hUo.inter Metric.isOpen_ball)
    ⟨hzU, hzB⟩ δ (hδ.mono inter_subset_left) fun w hw ↦ hnz w hw.1)
  rintro y ⟨hyC, hyV, hδy⟩
  refine ⟨hyC, ⟨hyV.2, fun h ↦ h0U ?_⟩, hUE _ hyV.1 hδy⟩
  rw [← mem_singleton_iff.mp h]
  exact hyV.1

/-- No neighbourhood of a point of C lies over a hypersurface that is not locally zero at
its parameter, once L gives injective parameters on one component of the germ of C there. -/
theorem adim9_thin_of_injective_parameters (n d : ℕ) (C : Set (Fin (n + 1) → ℂ))
    (L : (Fin (n + 1) → ℂ) →L[ℂ] (Fin (d + 1) → ℂ)) (y : Fin (n + 1) → ℂ)
    (Q : Ideal (AnalyticGerm (n + 1)))
    (hQ : Q ∈ (adim2_ideal (n + 1) (adim2_germ (n + 1) C y)).minimalPrimes)
    (θ : AnalyticGerm (d + 1) →+* (AnalyticGerm (n + 1) ⧸ Q)) (hinj : Function.Injective θ)
    (hcomp : ∀ (a : AnalyticGerm (d + 1)) (h : (Fin (d + 1) → ℂ) → ℂ),
      AnalyticAt ℂ h 0 → Germ.ofFun h = a.val → ∀ b : AnalyticGerm (n + 1),
      Germ.ofFun (fun z ↦ h (L z)) = b.val → θ a = Ideal.Quotient.mk Q b)
    (V : Set (Fin (d + 1) → ℂ)) (hV : IsOpen V) (hyV : L y ∈ V)
    (h : (Fin (d + 1) → ℂ) → ℂ) (hh : AnalyticAt ℂ h (L y))
    (hnz : ¬ (h =ᶠ[𝓝 (L y)] fun _ ↦ 0)) :
    y ∈ closure (C ∩ L ⁻¹' {w | w ∈ V ∧ h w ≠ 0}) := by
  by_contra hy
  rw [mem_closure_iff_frequently, Filter.not_frequently] at hy
  have hev : ∀ᶠ z in 𝓝 y, z ∈ C → h (L z) = 0 := by
    filter_upwards [hy, L.continuous.continuousAt.preimage_mem_nhds (hV.mem_nhds hyV)]
      with z hz hzV hzC
    by_contra hne
    exact hz ⟨hzC, hzV, hne⟩
  have htr : Tendsto (fun z : Fin (n + 1) → ℂ ↦ y + z) (𝓝 0) (𝓝 y) := by
    simpa using ((continuous_const_add y).tendsto (0 : Fin (n + 1) → ℂ))
  have hev0 : ∀ᶠ z in 𝓝 (0 : Fin (n + 1) → ℂ), y + z ∈ C → h (L y + L z) = 0 := by
    simpa [map_add] using htr.eventually hev
  set h' : (Fin (d + 1) → ℂ) → ℂ := fun w ↦ h (L y + w)
  have ha' : AnalyticAt ℂ h' 0 :=
    hh.comp_of_eq (analyticAt_const.add analyticAt_id) (by simp)
  have hg : AnalyticAt ℂ (fun z ↦ h' (L z)) 0 :=
    ha'.comp_of_eq (L.analyticAt 0) (by simp)
  let a : AnalyticGerm (d + 1) := ⟨Germ.ofFun h', h', ha', rfl⟩
  let b : AnalyticGerm (n + 1) := ⟨Germ.ofFun (fun z ↦ h' (L z)), _, hg, rfl⟩
  have hθ := hcomp a h' ha' rfl b rfl
  have hb : b ∈ Q := by
    refine hQ.1.2 ?_
    change Germ.ofFun (fun z ↦ y + z ∈ C) ≤ (Germ.ofFun (fun z ↦ h' (L z))).map (· = 0)
    rw [Germ.map_coe, Germ.coe_le]
    filter_upwards [hev0] with z hz hzC
    exact hz hzC
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr hb, ← map_zero θ] at hθ
  have ha0 := congrArg Subtype.val (hinj hθ)
  have he : h' =ᶠ[𝓝 0] fun _ ↦ 0 := Germ.coe_eq.mp ha0
  apply hnz
  have htr' : Tendsto (fun v : Fin (d + 1) → ℂ ↦ v - L y) (𝓝 (L y)) (𝓝 0) := by
    simpa using ((continuous_sub_right (L y)).tendsto (L y))
  filter_upwards [htr'.eventually he] with v hv
  simpa [h'] using hv

/-- Thinness of preimages of hypersurfaces at every point of a pure cone, from finite
parameters along L on one component of the germ at each point. -/
private theorem adim9_thin_of_finite_parameters (n d : ℕ) (C : Set (Fin (n + 1) → ℂ))
    (L : (Fin (n + 1) → ℂ) →L[ℂ] (Fin (d + 1) → ℂ))
    (hpure : ∀ x ∈ C,
      ∀ P ∈ (adim2_ideal (n + 1) (adim2_germ (n + 1) C x)).minimalPrimes,
        ringKrullDim (AnalyticGerm (n + 1) ⧸ P) = ((d + 1 : ℕ) : WithBot ℕ∞))
    (hfinpar : ∀ y ∈ C, ∃ Q ∈ (adim2_ideal (n + 1) (adim2_germ (n + 1) C y)).minimalPrimes,
      ∃ θ : AnalyticGerm (d + 1) →+* (AnalyticGerm (n + 1) ⧸ Q), θ.Finite ∧
      ∀ (a : AnalyticGerm (d + 1)) (h : (Fin (d + 1) → ℂ) → ℂ),
        AnalyticAt ℂ h 0 → Germ.ofFun h = a.val → ∀ b : AnalyticGerm (n + 1),
        Germ.ofFun (fun z ↦ h (L (y + z) - L y)) = b.val → θ a = Ideal.Quotient.mk Q b) :
    ∀ y ∈ C, ∀ V : Set (Fin (d + 1) → ℂ), IsOpen V → L y ∈ V →
      ∀ h : (Fin (d + 1) → ℂ) → ℂ, AnalyticOnNhd ℂ h V →
        (∀ w ∈ V, ¬ (h =ᶠ[𝓝 w] fun _ ↦ 0)) →
        y ∈ closure (C ∩ L ⁻¹' {w | w ∈ V ∧ h w ≠ 0}) := by
  intro y hy V hV hyV h hh hnz
  obtain ⟨Q, hQ, θ, hθ, hcomp⟩ := hfinpar y hy
  have : Q.IsPrime := hQ.1.1
  have hinj := adim9_injective_of_finite_of_dim d θ hθ (hpure y hy Q hQ)
  refine adim9_thin_of_injective_parameters n d C L y Q hQ θ hinj (fun a h' ha' hra b hb ↦
    hcomp a h' ha' hra b ?_) V hV hyV h (hh (L y) hyV) (hnz (L y) hyV)
  simpa [map_add] using hb

/-- Finite parameters along L on one component of the germ at every point of the cone,
from local equations and finite fibres of L. -/
theorem adim9_hfinpar_of_premises (n : ℕ) (C : Set (Fin (n + 1) → ℂ))
    (hloc : ∀ x ∈ C, ∃ U : Set (Fin (n + 1) → ℂ), IsOpen U ∧ x ∈ U ∧
      U ⊆ {z | z ≠ 0} ∧ ∃ (m : ℕ) (f : Fin m → (Fin (n + 1) → ℂ) → ℂ),
        (∀ j, AnalyticOnNhd ℂ (f j) U) ∧
        ∀ z ∈ U, (z ∈ C ↔ ∀ j, f j z = 0))
    (d : ℕ) (L : (Fin (n + 1) → ℂ) →L[ℂ] (Fin (d + 1) → ℂ))
    (hfib : ∀ w, {z : Fin (n + 1) → ℂ | z ∈ insert 0 C ∧ L z = w}.Finite) :
    ∀ y ∈ C, ∃ Q ∈ (adim2_ideal (n + 1) (adim2_germ (n + 1) C y)).minimalPrimes,
      ∃ θ : AnalyticGerm (d + 1) →+* (AnalyticGerm (n + 1) ⧸ Q), θ.Finite ∧
      ∀ (a : AnalyticGerm (d + 1)) (h : (Fin (d + 1) → ℂ) → ℂ),
        AnalyticAt ℂ h 0 → Germ.ofFun h = a.val → ∀ b : AnalyticGerm (n + 1),
        Germ.ofFun (fun z ↦ h (L (y + z) - L y)) = b.val → θ a = Ideal.Quotient.mk Q b := by
  intro y hyC
  have hiso : ∀ᶠ y' in 𝓝 y, y' ∈ C → L y' = L y → y' = y := by
    have hcl : IsClosed ({z : Fin (n + 1) → ℂ | z ∈ insert 0 C ∧ L z = L y} \ {y}) :=
      ((hfib (L y)).sdiff).isClosed
    filter_upwards [hcl.isOpen_compl.mem_nhds (fun h ↦ h.2 rfl)] with y' hy' hy'C hy'L
    by_contra hne
    exact hy' ⟨⟨mem_insert_of_mem 0 hy'C, hy'L⟩, hne⟩
  obtain ⟨U, hU, hyU, -, m, f, hf, hUC⟩ := hloc y hyC
  obtain ⟨Q, hQ, hfin⟩ := AnalyticGermRSAssemblyProofsPart4Part1.adim9_local_finite n d C y hyC U hU hyU m f hf hUC L hiso
  refine ⟨Q, hQ, _, hfin, fun a h _ ha b hb ↦ ?_⟩
  have hb' : Germ.ofFun (fun z ↦ h (L z)) = b.val := by simpa [map_add] using hb
  change Ideal.Quotient.mk Q (adim9_pb L a) = Ideal.Quotient.mk Q b
  rw [show adim9_pb L a = b from Subtype.ext ((adim9_pb_rep L a h ha).symm.trans hb')]

/-- Finite parameters along L on every component of the germ at every point of the cone,
from local equations and finite fibres of L. -/
theorem adim9_hfinpar_all_of_premises (n : ℕ) (C : Set (Fin (n + 1) → ℂ))
    (hloc : ∀ x ∈ C, ∃ U : Set (Fin (n + 1) → ℂ), IsOpen U ∧ x ∈ U ∧
      U ⊆ {z | z ≠ 0} ∧ ∃ (m : ℕ) (f : Fin m → (Fin (n + 1) → ℂ) → ℂ),
        (∀ j, AnalyticOnNhd ℂ (f j) U) ∧
        ∀ z ∈ U, (z ∈ C ↔ ∀ j, f j z = 0))
    (d : ℕ) (L : (Fin (n + 1) → ℂ) →L[ℂ] (Fin (d + 1) → ℂ))
    (hfib : ∀ w, {z : Fin (n + 1) → ℂ | z ∈ insert 0 C ∧ L z = w}.Finite) :
    ∀ y ∈ C, ∀ Q ∈ (adim2_ideal (n + 1) (adim2_germ (n + 1) C y)).minimalPrimes,
      ∃ θ : AnalyticGerm (d + 1) →+* (AnalyticGerm (n + 1) ⧸ Q), θ.Finite ∧
      ∀ (a : AnalyticGerm (d + 1)) (h : (Fin (d + 1) → ℂ) → ℂ),
        AnalyticAt ℂ h 0 → Germ.ofFun h = a.val → ∀ b : AnalyticGerm (n + 1),
        Germ.ofFun (fun z ↦ h (L (y + z) - L y)) = b.val → θ a = Ideal.Quotient.mk Q b := by
  intro y hyC Q hQ
  have hiso : ∀ᶠ y' in 𝓝 y, y' ∈ C → L y' = L y → y' = y := by
    have hcl : IsClosed ({z : Fin (n + 1) → ℂ | z ∈ insert 0 C ∧ L z = L y} \ {y}) :=
      ((hfib (L y)).sdiff).isClosed
    filter_upwards [hcl.isOpen_compl.mem_nhds (fun h ↦ h.2 rfl)] with y' hy' hy'C hy'L
    by_contra hne
    exact hy' ⟨⟨mem_insert_of_mem 0 hy'C, hy'L⟩, hne⟩
  obtain ⟨U, hU, hyU, -, m, f, hf, hUC⟩ := hloc y hyC
  have hfin := adim9_local_finite_all n d C y hyC U hU hyU m f hf hUC L hiso Q hQ
  refine ⟨_, hfin, fun a h _ ha b hb ↦ ?_⟩
  have hb' : Germ.ofFun (fun z ↦ h (L z)) = b.val := by simpa [map_add] using hb
  change Ideal.Quotient.mk Q (adim9_pb L a) = Ideal.Quotient.mk Q b
  rw [show adim9_pb L a = b from Subtype.ext ((adim9_pb_rep L a h ha).symm.trans hb')]

/-- The amended vertex extension from two pointwise inputs at the points of the pure cone:
local sheets over L off a local discriminant, and finite parameters along L on one
component of the germ. -/
theorem adim9_cone_vertex_extension_of_local_data (n : ℕ)
    (C : Set (Fin (n + 1) → ℂ))
    (hzero : (0 : Fin (n + 1) → ℂ) ∉ C) (hne : C.Nonempty)
    (hclosed : IsClosed {z : {z : Fin (n + 1) → ℂ // z ≠ 0} | z.val ∈ C})
    (hscale : ∀ (t : ℂ), t ≠ 0 → ∀ z ∈ C, t • z ∈ C)
    (hloc : ∀ x ∈ C, ∃ U : Set (Fin (n + 1) → ℂ), IsOpen U ∧ x ∈ U ∧
      U ⊆ {z | z ≠ 0} ∧ ∃ (m : ℕ) (f : Fin m → (Fin (n + 1) → ℂ) → ℂ),
        (∀ j, AnalyticOnNhd ℂ (f j) U) ∧
        ∀ z ∈ U, (z ∈ C ↔ ∀ j, f j z = 0))
    (d : ℕ) (L : (Fin (n + 1) → ℂ) →L[ℂ] (Fin (d + 1) → ℂ))
    (hpure : ∀ x ∈ C,
      ∀ P ∈ (adim2_ideal (n + 1) (adim2_germ (n + 1) C x)).minimalPrimes,
        ringKrullDim (AnalyticGerm (n + 1) ⧸ P) = ((d + 1 : ℕ) : WithBot ℕ∞))
    (hproper : IsProperMap
      (fun z : {z : Fin (n + 1) → ℂ // z ∈ insert 0 C} ↦ L z.val))
    (hfib : ∀ w, {z : Fin (n + 1) → ℂ | z ∈ insert 0 C ∧ L z = w}.Finite)
    (hcentral : (L ⁻¹' {0}) ∩ insert 0 C = {0})
    (hlocal : ∀ y ∈ C, ∀ O' ∈ 𝓝 y, ∃ (O : Set (Fin (n + 1) → ℂ)) (V : Set (Fin (d + 1) → ℂ))
      (δ : (Fin (d + 1) → ℂ) → ℂ) (K : ℕ), IsOpen O ∧ y ∈ O ∧ O ⊆ O' ∧ IsOpen V ∧
      L y ∈ V ∧ AnalyticOnNhd ℂ δ V ∧ (∀ w ∈ V, ¬ (δ =ᶠ[𝓝 w] fun _ ↦ 0)) ∧
      ∀ w ∈ V, δ w ≠ 0 → ∃ k, k ≤ K ∧ ∃ (W : Set (Fin (d + 1) → ℂ))
        (r : Fin k → (Fin (d + 1) → ℂ) → (Fin (n + 1) → ℂ)),
        IsOpen W ∧ w ∈ W ∧ (∀ j, AnalyticOnNhd ℂ (r j) W) ∧
        ∀ v ∈ W, Function.Injective (fun j ↦ r j v) ∧
          ∀ z, (z ∈ C ∧ z ∈ O ∧ L z = v) ↔ ∃ j, r j v = z)
    (hfinpar : ∀ y ∈ C, ∃ Q ∈ (adim2_ideal (n + 1) (adim2_germ (n + 1) C y)).minimalPrimes,
      ∃ θ : AnalyticGerm (d + 1) →+* (AnalyticGerm (n + 1) ⧸ Q), θ.Finite ∧
      ∀ (a : AnalyticGerm (d + 1)) (h : (Fin (d + 1) → ℂ) → ℂ),
        AnalyticAt ℂ h 0 → Germ.ofFun h = a.val → ∀ b : AnalyticGerm (n + 1),
        Germ.ofFun (fun z ↦ h (L (y + z) - L y)) = b.val → θ a = Ideal.Quotient.mk Q b) :
    IsClosedAnalytic (Fin (n + 1) → ℂ) (insert 0 C) :=
  adim9_cone_closed_analytic_of_local_sheets n d C hzero hne hclosed hscale hloc L hproper
    hfib hcentral hlocal (adim9_thin_of_finite_parameters n d C L hpure hfinpar)

end HodgeLean.Foundations
end
