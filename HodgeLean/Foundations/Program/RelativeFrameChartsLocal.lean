module
-- shake: keep-all

public import HodgeLean.Foundations.Program.RelativeFrameOperatorDefs

@[expose] public section

/-! # Relative frames: fibre-local lemmas with no product total
The lemmas of `RelativeFrameChartsLemmas` that concern one plumbed fibre only (chain rule for chart
differentials on a Riemann surface, holomorphy of chart transitions, the nonvanishing differential
of a chart, the derivative of the root map on the annulus, piece independence of the outer
coefficient, the outer coefficient of a kernel element), the sector form `rf5_sectorForm` of
`RelativeFrameChartsDefs` and the agreement `rf5_glue_eq_sector_aux` of `RelativeFrameChartsProofs`,
moved here unchanged so that the general relative-frame layer
(`HolomorphicRelativeFramesKernelProofs`) can use them: the closure of this file has no `Papers`
module. Names and statements are unchanged; the three source files import this one.
-/

noncomputable section
open Set Manifold Filter Topology
open scoped ContDiff BoundedContinuousFunction
namespace HodgeLean.Foundations.Program

/-- Chain rule for a function `g = G ∘ f` near `y`, with `f` a complex function on a Riemann
surface and `G` holomorphic at `f y`. -/
theorem rf5_mfderiv_comp_apply {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]
    {f g : X → ℂ} {G : ℂ → ℂ} {y : X} (hf : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) f y)
    (hG : DifferentiableAt ℂ G (f y)) (hg : g =ᶠ[𝓝 y] G ∘ f) (v : TangentSpace 𝓘(ℂ, ℂ) y) :
    (show ℂ from mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) g y v) =
      deriv G (f y) * (show ℂ from mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) f y v) := by
  have h : HasMFDerivAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) g y ((fderiv ℂ G (f y)).comp (mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) f y)) :=
    (hG.hasFDerivAt.hasMFDerivAt.comp y hf.hasMFDerivAt).congr_of_eventuallyEq hg
  rw [h.mfderiv]
  change fderiv ℂ G (f y) (mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) f y v) = _
  set w : ℂ := mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) f y v
  rw [show w = w • (1 : ℂ) by simp, ContinuousLinearMap.map_smul, fderiv_apply_one_eq_deriv, smul_eq_mul,
    mul_comm]
  simp

/-- A chart transition between two members of the maximal atlas is analytic. -/
theorem rf5_transition_analyticAt {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ, ℂ) ω X] {f g : OpenPartialHomeomorph X ℂ}
    (hf : f ∈ IsManifold.maximalAtlas 𝓘(ℂ, ℂ) ω X) (hg : g ∈ IsManifold.maximalAtlas 𝓘(ℂ, ℂ) ω X)
    {z : ℂ} (hz : z ∈ f.target) (hz' : f.symm z ∈ g.source) : AnalyticAt ℂ (g ∘ f.symm) z := by
  have h := (contMDiffAt_of_mem_maximalAtlas hg hz').comp z
    (contMDiffAt_symm_of_mem_maximalAtlas hf hz)
  exact (contMDiffAt_iff_contDiffAt.mp h).analyticAt

/-- A member of the maximal atlas is differentiable on its source. -/
theorem rf5_mdifferentiableAt_chart {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ, ℂ) ω X] {f : OpenPartialHomeomorph X ℂ}
    (hf : f ∈ IsManifold.maximalAtlas 𝓘(ℂ, ℂ) ω X) {y : X} (hy : y ∈ f.source) :
    MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) f y :=
  (contMDiffAt_of_mem_maximalAtlas hf hy).mdifferentiableAt (by simp)

/-- The differential of a member of the maximal atlas does not vanish. -/
theorem rf5_mfderiv_atlas_ne_zero {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ, ℂ) ω X] {e : OpenPartialHomeomorph X ℂ}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, ℂ) ω X) {y : X} (hy : y ∈ e.source) :
    (show ℂ from mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) e y (1 : ℂ)) ≠ 0 := by
  have h := isInvertible_mfderiv_extend (I := 𝓘(ℂ, ℂ))
    (IsManifold.maximalAtlas_subset_of_le (by norm_num) he) hy
  have hext : ((e.extend 𝓘(ℂ, ℂ) : X → ℂ)) = e := by
    funext z; simp
  rw [hext] at h
  intro h0
  obtain ⟨L, hL⟩ := h
  have h1 : L (1 : ℂ) = 0 := by
    rw [← ContinuousLinearEquiv.coe_coe, hL]; exact h0
  exact one_ne_zero (α := ℂ) (L.injective (h1.trans (map_zero L).symm))

/-- On the annulus, `Φ_ε(u)ⁿ = uⁿ − ε`. -/
theorem rf5_rootMap_pow {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : 0 < r) {ε u : ℂ}
    (hu : u ∈ b63r_annulus n r) : rf4_rootMap n ε u ^ n = u ^ n - ε := by
  have hu0 := rf4_closedAnnulus_ne_zero hn hr (rf4_annulus_subset_closed n r hu)
  rw [rf4_rootMap, mul_pow, Complex.cpow_nat_inv_pow _ (by omega), zpow_neg, zpow_natCast]
  field_simp

/-- The derivative of the root map on the annulus: `Φ_ε' = (1 − εu⁻ⁿ)^{1/n − 1}`. -/
theorem rf5_rootMap_hasDerivAt {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : 0 < r) {ε : ℂ}
    (hε : ‖ε‖ < r) {u : ℂ} (hu : u ∈ b63r_annulus n r) :
    HasDerivAt (rf4_rootMap n ε) ((1 - ε * u ^ (-(n : ℤ))) ^ ((n : ℂ)⁻¹ - 1)) u := by
  have hc := rf4_annulus_subset_closed n r hu
  have hu0 := rf4_closedAnnulus_ne_zero hn hr hc
  have hslit := rf4_slit hn hr hε hc
  have hB0 : 1 - ε * u ^ (-(n : ℤ)) ≠ 0 := Complex.slitPlane_ne_zero hslit
  have hB := ((hasDerivAt_zpow (-(n : ℤ)) u (Or.inl hu0)).const_mul ε).const_sub 1
  have h : HasDerivAt (rf4_rootMap n ε) _ u :=
    (hasDerivAt_id u).mul (hB.cpow_const (c := (n : ℂ)⁻¹) hslit)
  convert h using 1
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  set B := 1 - ε * u ^ (-(n : ℤ)) with hBdef
  have hsplit : B ^ ((n : ℂ)⁻¹) = B ^ ((n : ℂ)⁻¹ - 1) * B := by
    conv_lhs => rw [show (n : ℂ)⁻¹ = ((n : ℂ)⁻¹ - 1) + 1 by ring]
    rw [Complex.cpow_add _ _ hB0, Complex.cpow_one]
  rw [hsplit, zpow_sub_one₀ hu0]
  simp only [id, hBdef]
  push_cast
  field_simp
  ring

/-- The differential pullback along the root map: `Φ_εʲ Φ_ε' = uʲ (1 − εu⁻ⁿ)^{s_j}`. -/
theorem rf5_rootMap_pow_mul_deriv {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : 0 < r) {ε : ℂ}
    (hε : ‖ε‖ < r) {u : ℂ} (hu : u ∈ b63r_annulus n r) (j : Fin n) :
    rf4_rootMap n ε u ^ (j : ℕ) * deriv (rf4_rootMap n ε) u = rf4_multiplierFun n ε j u := by
  have hc := rf4_annulus_subset_closed n r hu
  have hB0 : 1 - ε * u ^ (-(n : ℤ)) ≠ 0 := Complex.slitPlane_ne_zero (rf4_slit hn hr hε hc)
  rw [(rf5_rootMap_hasDerivAt hn hr hε hu).deriv, rf4_rootMap, rf4_multiplierFun, mul_pow,
    ← Complex.cpow_nat_mul, mul_assoc, ← Complex.cpow_add _ _ hB0, rf4_sectorExp]
  congr 2
  ring

/-- On the outer region, the glued coefficient does not depend on the piece: the compatibility of
`rf2_bddForm` and the chain rule for the transition. -/
theorem rf5_outer_compat {C : Type} [TopologicalSpace C] [ChartedSpace ℂ C]
    [IsManifold 𝓘(ℂ, ℂ) ω C] {O : Set C} {D : rf4_OuterData C O} {ε : Fin D.m → ℂ}
    {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ, ℂ) ω X]
    (S : rf4_Plumbing D ε X) (α : rf2_bddForm D.P) (y : X) (i j : Fin D.P.n)
    (hi : S.h.symm y ∈ (D.P.chart i).source) (hi' : D.P.chart i (S.h.symm y) ∈ D.P.piece i)
    (hj : S.h.symm y ∈ (D.P.chart j).source) (hj' : D.P.chart j (S.h.symm y) ∈ D.P.piece j)
    (v : TangentSpace 𝓘(ℂ, ℂ) y) :
    rf4_extendBdd (α.val i) (D.P.chart i (S.h.symm y)) * (show ℂ from
        mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (fun p : X ↦ D.P.chart i (S.h.symm p)) y v) =
      rf4_extendBdd (α.val j) (D.P.chart j (S.h.symm y)) * (show ℂ from
        mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (fun p : X ↦ D.P.chart j (S.h.symm p)) y v) := by
  have hcomp := α.property i j ⟨_, hi'⟩ ⟨_, hj'⟩ (by
    simp only [(D.P.chart i).left_inv hi, (D.P.chart j).left_inv hj])
  have hfi : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (fun p : X ↦ D.P.chart i (S.h.symm p)) y :=
    rf5_mdifferentiableAt_chart (S.stationary i) (by simpa using hi)
  have hG : DifferentiableAt ℂ (D.P.chart j ∘ (D.P.chart i).symm) (D.P.chart i (S.h.symm y)) :=
    (rf5_transition_analyticAt (D.P.analytic i) (D.P.analytic j) ((D.P.chart i).map_source hi)
      (by rw [(D.P.chart i).left_inv hi]; exact hj)).differentiableAt
  have hev : (fun p : X ↦ D.P.chart j (S.h.symm p)) =ᶠ[𝓝 y]
      (D.P.chart j ∘ (D.P.chart i).symm) ∘ (fun p : X ↦ D.P.chart i (S.h.symm p)) := by
    filter_upwards [S.h.symm.continuous.continuousAt.preimage_mem_nhds
      ((D.P.chart i).open_source.mem_nhds hi)] with q hq
    simp [(D.P.chart i).left_inv hq]
  rw [rf5_mfderiv_comp_apply hfi hG hev v]
  simp only [rf4_extendBdd, hi', hj', ↓reduceDIte]
  rw [hcomp]
  exact mul_assoc _ _ _


/-- A kernel element of `δ_ε` has outer coefficient `S(ε) g` on each annulus. -/
theorem rf5_kernel_coeff {C : Type} [TopologicalSpace C] [ChartedSpace ℂ C]
    [IsManifold 𝓘(ℂ, ℂ) ω C] {O : Set C} {D : rf4_OuterData C O} {ε : Fin D.m → ℂ}
    (k : rf4_Src D) (hk : k ∈ (rf4_delta D ε).ker) (x : Fin D.m) (hε : ‖ε x‖ < D.r) {u : ℂ}
    (hu : u ∈ b63r_annulus (D.deg x) D.r) :
    rf4_extendBdd (k.1.val (D.ann x)) u = D.deg x * ∑ j : Fin (D.deg x),
      rf4_multiplierFun (D.deg x) (ε x) j u * rf4_extendBdd (k.2 x j) (D.c x + u ^ D.deg x) := by
  have h0 := congrArg (fun φ : rf4_Tgt D ↦
    ((φ x : b63r_bddHol (b63r_annulus (D.deg x) D.r)) : b63r_annulus (D.deg x) D.r →ᵇ ℂ) ⟨u, hu⟩)
    (LinearMap.mem_ker.mp hk)
  have hs := rf4_sectorOp_apply (D.deg x) (D.hdeg x) D.r D.hr (D.c x) (ε x) hε (k.2 x) ⟨u, hu⟩
  have hpu : u ∈ D.P.piece (D.ann x) := by rw [D.hann x]; exact hu
  simp only [rf4_delta] at h0
  rw [← hs, ← sub_eq_zero]
  rw [show rf4_extendBdd (k.1.val (D.ann x)) u = ((k.1.val (D.ann x) : b63r_bddHol _) :
    D.P.piece (D.ann x) →ᵇ ℂ) ⟨u, hpu⟩ by simp [rf4_extendBdd, hpu]]
  exact h0

/-- The sector form `n Σ_{j<n} wʲ g_j(c + ε + wⁿ) dw` of source data `k` on the inner piece of
disc `x`, in the disc coordinate `w = w_x` of the fibre, as a function on the tangent bundle. It is
the inner branch of `rf4_glue`, extended by the same formula over the whole chart domain.
Source: Forster, *Lectures on Riemann Surfaces*, §9. -/
def rf5_sectorForm {C : Type} [TopologicalSpace C] [ChartedSpace ℂ C] [IsManifold 𝓘(ℂ, ℂ) ω C]
    {O : Set C} {D : rf4_OuterData C O} {ε : Fin D.m → ℂ}
    {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ, ℂ) ω X]
    (S : rf4_Plumbing D ε X) (k : rf4_Src D) (x : Fin D.m) : TangentBundle 𝓘(ℂ, ℂ) X → ℂ :=
  fun q ↦ rf4_sectorCoeff (D.deg x) (fun j ↦ rf4_extendBdd (k.2 x j)) (D.c x + ε x) (S.w x q.1) *
    (show ℂ from mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (S.w x) q.1 q.2)

example {C : Type} [TopologicalSpace C] [ChartedSpace ℂ C] [IsManifold 𝓘(ℂ, ℂ) ω C]
    {O : Set C} {D : rf4_OuterData C O} {ε : Fin D.m → ℂ}
    {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ, ℂ) ω X]
    (S : rf4_Plumbing D ε X) (x : Fin D.m) : rf5_sectorForm S 0 x = 0 := by
  funext q
  simp only [rf5_sectorForm, Prod.snd_zero, Pi.zero_apply]
  exact mul_eq_zero_of_left (by simp [rf4_sectorCoeff, rf4_extendBdd]) _

theorem rf5_glue_eq_sector_aux {C : Type} [TopologicalSpace C] [ChartedSpace ℂ C]
    [IsManifold 𝓘(ℂ, ℂ) ω C] {O : Set C} {D : rf4_OuterData C O} {ε : Fin D.m → ℂ}
    {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ, ℂ) ω X]
    (S : rf4_Plumbing D ε X) (k : rf4_Src D) (hk : k ∈ (rf4_delta D ε).ker) (x : Fin D.m)
    (y : X) (hy : y ∈ (S.w x).source) (hyD : S.w x y ∈ rf4_innerDisc (D.deg x) D.r (ε x))
    (v : TangentSpace 𝓘(ℂ, ℂ) y) :
    rf4_glue S k ⟨y, v⟩ = rf5_sectorForm S k x ⟨y, v⟩ := by
  classical
  have hyw : y ∈ (S.w x).symm '' rf4_innerDisc (D.deg x) D.r (ε x) :=
    ⟨S.w x y, hyD, (S.w x).left_inv hy⟩
  by_cases hO : ∃ i, S.h.symm y ∈ (D.P.chart i).source ∧
      D.P.chart i (S.h.symm y) ∈ D.P.piece i
  · have hyO : y ∈ S.h '' O := by
      obtain ⟨i, hi, hi'⟩ := hO
      refine ⟨S.h.symm y, ?_, S.h.apply_symm_apply y⟩
      exact (Set.ext_iff.mp D.P.covers _).mpr
        (mem_iUnion.mpr ⟨i, _, hi', (D.P.chart i).left_inv hi⟩)
    have hyA : y ∈ S.h '' ((D.P.chart (D.ann x)).symm '' b63r_annulus (D.deg x) D.r) := by
      rw [← S.overlap x]; exact ⟨hyO, hyw⟩
    obtain ⟨_, ⟨u, hu, rfl⟩, hyu⟩ := hyA
    have hut : u ∈ (D.P.chart (D.ann x)).target :=
      D.P.contained (D.ann x) (subset_closure (by rw [D.hann x]; exact hu))
    have hp : S.h.symm y = (D.P.chart (D.ann x)).symm u := by
      rw [← hyu, S.h.symm_apply_apply]
    have hpa : S.h.symm y ∈ (D.P.chart (D.ann x)).source := hp ▸ (D.P.chart (D.ann x)).map_target hut
    have hpa' : D.P.chart (D.ann x) (S.h.symm y) = u := by rw [hp, (D.P.chart (D.ann x)).right_inv hut]
    have hpp : D.P.chart (D.ann x) (S.h.symm y) ∈ D.P.piece (D.ann x) := by
      rw [hpa', D.hann x]; exact hu
    have hε := S.small x
    simp only [rf4_glue, hO, ↓reduceDIte]
    rw [rf5_outer_compat S k.1 y _ (D.ann x) (Classical.choose_spec hO).1
      (Classical.choose_spec hO).2 hpa hpp v, hpa', rf5_kernel_coeff k hk x hε hu]
    -- the sector side
    have hwy : S.w x y = rf4_rootMap (D.deg x) (ε x) u := by
      rw [← hyu]; exact (S.glue x u hu).2
    have hfa : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ)
        (fun p : X ↦ D.P.chart (D.ann x) (S.h.symm p)) y :=
      rf5_mdifferentiableAt_chart (S.stationary (D.ann x)) (by simpa using hpa)
    have hder := rf5_rootMap_hasDerivAt (D.hdeg x) D.hr hε hu
    have hev : (S.w x : X → ℂ) =ᶠ[𝓝 y]
        rf4_rootMap (D.deg x) (ε x) ∘ (fun p : X ↦ D.P.chart (D.ann x) (S.h.symm p)) := by
      have hN : IsOpen ((D.P.chart (D.ann x)).source ∩
          D.P.chart (D.ann x) ⁻¹' b63r_annulus (D.deg x) D.r) :=
        (D.P.chart (D.ann x)).isOpen_inter_preimage (rf4_annulus_isOpen _ _)
      filter_upwards [S.h.symm.continuous.continuousAt.preimage_mem_nhds
        (hN.mem_nhds ⟨hpa, by rw [Set.mem_preimage, hpa']; exact hu⟩)] with q hq
      have h1 := (S.glue x _ hq.2).2
      rw [(D.P.chart (D.ann x)).left_inv hq.1, S.h.apply_symm_apply] at h1
      exact h1
    rw [rf5_sectorForm]
    change _ = rf4_sectorCoeff (D.deg x) (fun j ↦ rf4_extendBdd (k.2 x j)) (D.c x + ε x)
      (S.w x y) * (show ℂ from mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (S.w x : X → ℂ) y v)
    rw [rf5_mfderiv_comp_apply hfa (by rw [hpa']; exact hder.differentiableAt) hev v, hpa', hwy,
      rf4_sectorCoeff, rf5_rootMap_pow (D.hdeg x) D.hr hu, Finset.mul_sum, Finset.mul_sum,
      Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← rf5_rootMap_pow_mul_deriv (D.hdeg x) D.hr hε hu j]
    have : D.c x + ε x + (u ^ D.deg x - ε x) = D.c x + u ^ D.deg x := by ring
    rw [this]
    ring
  · have hD : ∃ x', y ∈ (S.w x').source ∧ S.w x' y ∈ rf4_innerDisc (D.deg x') D.r (ε x') :=
      ⟨x, hy, hyD⟩
    have hx : Classical.choose hD = x := by
      by_contra hne
      have hs := Classical.choose_spec hD
      exact (S.disjoint hne).ne_of_mem ⟨_, hs.2, (S.w _).left_inv hs.1⟩ hyw rfl
    simp only [rf4_glue, hO, hD, ↓reduceDIte]
    have key : ∀ x', x' = x →
        rf4_sectorCoeff (D.deg x') (fun j ↦ rf4_extendBdd (k.2 x' j)) (D.c x' + ε x')
          (S.w x' y) * (show ℂ from mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (S.w x') y v) =
        rf5_sectorForm S k x ⟨y, v⟩ := by
      rintro _ rfl; rfl
    exact key _ hx

end HodgeLean.Foundations.Program
