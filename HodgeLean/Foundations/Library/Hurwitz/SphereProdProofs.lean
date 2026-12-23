module
-- shake: keep-all

public import HodgeLean.Foundations.Library.Hurwitz.SphereProdDefs

import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.SpecialFunctions.Complex.Log

public section

noncomputable section

open Filter Set Topology
open HodgeLean.Foundations.Program HodgeLean.Foundations.Program.G34Native
open HodgeLean.Foundations.Program.BranchedFamilyCharts

namespace HodgeLean.Foundations.Library.Hurwitz.SphereProdProofs

/-- A punctured open disc in `ℂ` is connected: it is the image of a half-plane under `exp`. -/
theorem isConnected_ball_diff_zero {ε : ℝ} (hε : 0 < ε) :
    IsConnected (Metric.ball (0 : ℂ) ε \ {0}) := by
  have himage : Complex.exp '' {z : ℂ | z.re < Real.log ε} = Metric.ball (0 : ℂ) ε \ {0} := by
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      refine ⟨?_, Complex.exp_ne_zero z⟩
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_exp]
      have hz' : z.re < Real.log ε := hz
      calc Real.exp z.re < Real.exp (Real.log ε) := Real.exp_lt_exp.mpr hz'
        _ = ε := Real.exp_log hε
    · rintro ⟨hw, hw0⟩
      have hw0' : w ≠ 0 := hw0
      refine ⟨Complex.log w, ?_, Complex.exp_log hw0'⟩
      have hlt : ‖w‖ < ε := by rwa [Metric.mem_ball, dist_zero_right] at hw
      change (Complex.log w).re < Real.log ε
      rw [Complex.log_re]
      exact Real.log_lt_log (norm_pos_iff.mpr hw0') hlt
  rw [← himage]
  refine IsConnected.image ?_ _ Complex.continuous_exp.continuousOn
  refine (convex_halfSpace_re_lt (Real.log ε)).isConnected ⟨((Real.log ε - 1 : ℝ) : ℂ), ?_⟩
  change (((Real.log ε - 1 : ℝ) : ℂ)).re < Real.log ε
  rw [Complex.ofReal_re]
  linarith

/-- Inside a moving power chart, the points off the moving branch value are those with nonzero
fibre coordinate. -/
theorem sphere_ne_branch_iff_of_movingPowerChart {E B X : Type} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [TopologicalSpace X] {β : B → E} {π : X → B} {σ : X → OnePoint ℂ}
    {a : E → ℂ} {n : ℕ} (hn : 0 < n) {φ : OpenPartialHomeomorph X (E × ℂ)}
    (hφ : IsMovingPowerChart β π σ a n φ) {x : X} (hx : x ∈ φ.source) :
    σ x ≠ ((a (β (π x)) : ℂ) : OnePoint ℂ) ↔ (φ x).2 ≠ 0 := by
  rw [hφ.2 x hx, Ne, Ne, OnePoint.coe_eq_coe, add_eq_left, pow_eq_zero_iff hn.ne']

/-- The chart-level form: a point over the branch value has arbitrarily small open
neighbourhoods whose part off the branch value is connected (a ball times a punctured disc). -/
theorem exists_open_punctured_connected_of_movingPowerChart {E B X : Type}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace X] {β : B → E} {π : X → B}
    {σ : X → OnePoint ℂ} {a : E → ℂ} {n : ℕ} (hn : 0 < n) {φ : OpenPartialHomeomorph X (E × ℂ)}
    (hφ : IsMovingPowerChart β π σ a n φ) {y : X} (hy : y ∈ φ.source)
    (hya : σ y = ((a (β (π y)) : ℂ) : OnePoint ℂ)) {U : Set X} (hU : U ∈ 𝓝 y) :
    ∃ W ⊆ U, IsOpen W ∧ y ∈ W ∧
      IsConnected (W ∩ {x | σ x ≠ ((a (β (π x)) : ℂ) : OnePoint ℂ)}) := by
  have hy0 : (φ y).2 = 0 := by
    by_contra h
    exact (sphere_ne_branch_iff_of_movingPowerChart hn hφ hy).mpr h hya
  have hN : φ.target ∩ φ.symm ⁻¹' U ∈ 𝓝 (φ y) := by
    have htgt : φ y ∈ φ.target := φ.map_source hy
    refine inter_mem (φ.open_target.mem_nhds htgt) ?_
    have hU' : U ∈ 𝓝 (φ.symm (φ y)) := by rwa [φ.left_inv hy]
    exact (φ.continuousAt_symm htgt).preimage_mem_nhds hU'
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hN
  have hVeq : Metric.ball (φ y) ε = Metric.ball (φ y).1 ε ×ˢ Metric.ball (0 : ℂ) ε := by
    rw [_root_.ball_prod_same, ← hy0]
  have hSV : Metric.ball (φ y).1 ε ×ˢ (Metric.ball (0 : ℂ) ε \ {0}) ⊆ Metric.ball (φ y) ε := by
    rintro z ⟨hz1, hz2, _⟩
    rw [hVeq]
    exact ⟨hz1, hz2⟩
  refine ⟨φ.source ∩ φ ⁻¹' Metric.ball (φ y) ε, ?_,
    φ.isOpen_inter_preimage Metric.isOpen_ball, ⟨hy, Metric.mem_ball_self hε⟩, ?_⟩
  · rintro x ⟨hx, hxV⟩
    have := (hball hxV).2
    rwa [mem_preimage, φ.left_inv hx] at this
  · have heq : (φ.source ∩ φ ⁻¹' Metric.ball (φ y) ε) ∩
        {x | σ x ≠ ((a (β (π x)) : ℂ) : OnePoint ℂ)} =
        φ.symm '' (Metric.ball (φ y).1 ε ×ˢ (Metric.ball (0 : ℂ) ε \ {0})) := by
      ext x
      constructor
      · rintro ⟨⟨hx, hxV⟩, hxP⟩
        have hxV' : φ x ∈ Metric.ball (φ y).1 ε ×ˢ Metric.ball (0 : ℂ) ε := by
          rw [← hVeq]
          exact hxV
        exact ⟨φ x, ⟨hxV'.1, hxV'.2, (sphere_ne_branch_iff_of_movingPowerChart hn hφ hx).mp hxP⟩,
          φ.left_inv hx⟩
      · rintro ⟨z, hzS, rfl⟩
        have hzt : z ∈ φ.target := (hball (hSV hzS)).1
        have hsrc : φ.symm z ∈ φ.source := φ.map_target hzt
        refine ⟨⟨hsrc, ?_⟩, ?_⟩
        · change φ (φ.symm z) ∈ Metric.ball (φ y) ε
          rw [φ.right_inv hzt]
          exact hSV hzS
        · change σ (φ.symm z) ≠ _
          rw [sphere_ne_branch_iff_of_movingPowerChart hn hφ hsrc, φ.right_inv hzt]
          exact hzS.2.2
    rw [heq]
    refine IsConnected.image ?_ _ (φ.continuousOn_symm.mono fun z hz ↦ (hball (hSV hz)).1)
    exact ((convex_ball (φ y).1 ε).isConnected (Metric.nonempty_ball.mpr hε)).prod
      (isConnected_ball_diff_zero hε)

end HodgeLean.Foundations.Library.Hurwitz.SphereProdProofs

namespace HodgeLean.Foundations.Library.Hurwitz

theorem TopologicalCoverFamily.sphereProd_isProperMap_aux {B G : Type} [TopologicalSpace B]
    [Group G] {r : ℕ} {cover : B → GaloisCurveCover G r} (T : TopologicalCoverFamily cover) :
    IsProperMap T.sphereProd := by
  rw [isProperMap_iff_ultrafilter]
  refine ⟨T.continuous_projection.prodMk T.continuous_sphere, ?_⟩
  intro F q hq
  have hfst : Tendsto T.projection (F : Filter T.Total) (𝓝 q.1) :=
    (continuous_fst.tendsto q).comp hq
  have hsnd : Tendsto T.sphere (F : Filter T.Total) (𝓝 q.2) :=
    (continuous_snd.tendsto q).comp hq
  obtain ⟨x, hx, hFx⟩ := (isProperMap_iff_ultrafilter.mp T.proper).2 hfst
  have hσ : Tendsto T.sphere (F : Filter T.Total) (𝓝 (T.sphere x)) :=
    (T.continuous_sphere.tendsto x).comp hFx
  refine ⟨x, ?_, hFx⟩
  exact Prod.ext hx (tendsto_nhds_unique hσ hsnd)

theorem TopologicalCoverFamily.sphereProd_finite_fibres_aux {B G : Type} [TopologicalSpace B]
    [Group G] [Finite G] {r : ℕ} {cover : B → GaloisCurveCover G r}
    (T : TopologicalCoverFamily cover) (q : B × OnePoint ℂ) :
    (T.sphereProd ⁻¹' {q}).Finite := by
  rcases (T.sphereProd ⁻¹' {q}).eq_empty_or_nonempty with h | ⟨x₀, hx₀⟩
  · rw [h]
    exact Set.finite_empty
  · have hx₀' : T.sphereProd x₀ = q := hx₀
    have hx₀b : T.projection x₀ = q.1 := congrArg Prod.fst hx₀'
    have hx₀s : T.sphere x₀ = q.2 := congrArg Prod.snd hx₀'
    have hmap : ∀ y (hy : T.projection y = q.1),
        (cover q.1).map ((T.fibre q.1).symm ⟨y, hy⟩) = T.sphere y := by
      intro y hy
      rw [← T.sphere_fibre, Homeomorph.apply_symm_apply]
    refine (Set.finite_range fun g : G ↦
      (T.fibre q.1 (g • (T.fibre q.1).symm ⟨x₀, hx₀b⟩)).val).subset ?_
    intro x hx
    have hx' : T.sphereProd x = q := hx
    have hxb : T.projection x = q.1 := congrArg Prod.fst hx'
    have hxs : T.sphere x = q.2 := congrArg Prod.snd hx'
    obtain ⟨g, hg⟩ := (cover q.1).galois.2 ((T.fibre q.1).symm ⟨x₀, hx₀b⟩)
      ((T.fibre q.1).symm ⟨x, hxb⟩) (by
        rw [hmap x₀ hx₀b, hmap x hxb]
        exact hx₀s.trans hxs.symm)
    refine ⟨g, ?_⟩
    change (T.fibre q.1 (g • (T.fibre q.1).symm ⟨x₀, hx₀b⟩)).val = x
    rw [hg, Homeomorph.apply_symm_apply]

theorem TopologicalCoverFamily.sphereProd_punctured_nhds_connected_aux {B G : Type}
    [TopologicalSpace B] [Group G] {r : ℕ} {cover : B → GaloisCurveCover G r}
    (T : TopologicalCoverFamily cover) {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] {ι : X → T.Total} (hι : Topology.IsOpenEmbedding ι) {β : B → E}
    {a : E → ℂ} {n : ℕ} (hn : 0 < n) {φ : OpenPartialHomeomorph X (E × ℂ)}
    (hφ : IsMovingPowerChart β (T.projection ∘ ι) (T.sphere ∘ ι) a n φ) {y : X}
    (hy : y ∈ φ.source)
    (hya : T.sphere (ι y) = ((a (β (T.projection (ι y))) : ℂ) : OnePoint ℂ))
    {U : Set T.Total} (hU : U ∈ 𝓝 (ι y)) :
    ∃ W ⊆ U, IsOpen W ∧ ι y ∈ W ∧
      IsConnected (W ∩ T.sphereProd ⁻¹' {q | q.2 ≠ ((a (β q.1) : ℂ) : OnePoint ℂ)}) := by
  obtain ⟨W, hWU, hWo, hyW, hWc⟩ :=
    SphereProdProofs.exists_open_punctured_connected_of_movingPowerChart hn hφ hy hya
      (hι.continuous.continuousAt.preimage_mem_nhds hU)
  refine ⟨ι '' W, ?_, hι.isOpenMap W hWo, mem_image_of_mem ι hyW, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact hWU hx
  · have heq : ι '' W ∩ T.sphereProd ⁻¹' {q | q.2 ≠ ((a (β q.1) : ℂ) : OnePoint ℂ)} =
        ι '' (W ∩ {x | (T.sphere ∘ ι) x ≠
          ((a (β ((T.projection ∘ ι) x)) : ℂ) : OnePoint ℂ)}) := by
      rw [← image_inter_preimage]
      rfl
    rw [heq]
    exact hWc.image ι hι.continuous.continuousOn

theorem TopologicalCoverFamily.locallyConnectedSpace_total_aux {B G : Type} [TopologicalSpace B]
    [LocallyConnectedSpace B] [Group G] {r : ℕ} {cover : B → GaloisCurveCover G r}
    (T : TopologicalCoverFamily cover) : LocallyConnectedSpace T.Total := by
  rw [locallyConnectedSpace_iff_connected_subsets]
  intro x N hN
  obtain ⟨U, e, -, hbU, hs, -, -⟩ := T.local_product (T.projection x)
  haveI : LocallyConnectedSpace (cover (T.projection x)).C :=
    ChartedSpace.locallyConnectedSpace ℂ (cover (T.projection x)).C
  haveI hSc : LocallyConnectedSpace e.source := e.isOpenEmbedding_restrict.locallyConnectedSpace
  have hxs : x ∈ e.source := by
    rw [hs]
    exact hbU
  have hN' : (Subtype.val ⁻¹' N : Set e.source) ∈ 𝓝 (⟨x, hxs⟩ : e.source) :=
    continuous_subtype_val.continuousAt.preimage_mem_nhds hN
  obtain ⟨V, hV, hVc, hVN⟩ :=
    (locallyConnectedSpace_iff_connected_subsets (α := e.source)).mp hSc _ _ hN'
  refine ⟨Subtype.val '' V, e.open_source.isOpenEmbedding_subtypeVal.image_mem_nhds.mpr hV,
    hVc.image _ continuous_subtype_val.continuousOn, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  exact hVN hy

theorem TopologicalCoverFamily.sphereProd_hloc_aux {B G : Type} [TopologicalSpace B]
    [LocallyConnectedSpace B] [Group G] {r : ℕ} {cover : B → GaloisCurveCover G r}
    (T : TopologicalCoverFamily cover) {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {β : B → E} {m : ℕ} {p : E → Fin m → ℂ} (hp : Continuous fun b ↦ p (β b))
    (hinj : ∀ b, Function.Injective (p (β b)))
    (hchart : ∀ (x : T.Total) (j : Fin m),
      T.sphere x = ((p (β (T.projection x)) j : ℂ) : OnePoint ℂ) →
      ∃ (X : Type) (_ : TopologicalSpace X) (ι : X → T.Total) (n : ℕ)
        (φ : OpenPartialHomeomorph X (E × ℂ)) (y : X), Topology.IsOpenEmbedding ι ∧ 0 < n ∧
        IsMovingPowerChart β (T.projection ∘ ι) (T.sphere ∘ ι) (fun t ↦ p t j) n φ ∧
        y ∈ φ.source ∧ ι y = x)
    (x : T.Total) :
    (𝓝 x).HasBasis (fun W ↦ W ∈ 𝓝 x ∧
      IsConnected (W ∩ T.sphereProd ⁻¹' {q | ∀ j, q.2 ≠ ((p (β q.1) j : ℂ) : OnePoint ℂ)})) id := by
  refine ⟨fun N ↦ ⟨fun hN ↦ ?_, fun ⟨W, ⟨hW, _⟩, hWN⟩ ↦ mem_of_superset hW hWN⟩⟩
  have hcont : ∀ j, Continuous fun y : T.Total ↦ p (β (T.projection y)) j :=
    fun j ↦ (continuous_apply j).comp (hp.comp T.continuous_projection)
  have hopen : ∀ j, IsOpen {y : T.Total |
      T.sphere y ≠ ((p (β (T.projection y)) j : ℂ) : OnePoint ℂ)} :=
    fun j ↦ isOpen_ne_fun T.continuous_sphere (OnePoint.continuous_coe.comp (hcont j))
  by_cases hbr : ∃ j, T.sphere x = ((p (β (T.projection x)) j : ℂ) : OnePoint ℂ)
  · obtain ⟨j, hj⟩ := hbr
    obtain ⟨X, _, ι, n, φ, y, hι, hn, hφ, hy, rfl⟩ := hchart x j hj
    have hO : ∀ᶠ z in 𝓝 (ι y), ∀ k, k ≠ j →
        T.sphere z ≠ ((p (β (T.projection z)) k : ℂ) : OnePoint ℂ) := by
      refine eventually_all.2 fun k ↦ ?_
      by_cases hkj : k = j
      · exact Eventually.of_forall fun _ h ↦ (h hkj).elim
      · have hk : T.sphere (ι y) ≠ ((p (β (T.projection (ι y))) k : ℂ) : OnePoint ℂ) := by
          intro h
          exact hkj (hinj _ (OnePoint.coe_injective (hj.symm.trans h))).symm
        exact mem_of_superset ((hopen k).mem_nhds hk) fun _ hz _ ↦ hz
    obtain ⟨W, hWU, hWo, hyW, hWc⟩ :=
      T.sphereProd_punctured_nhds_connected_aux hι hn hφ hy hj (inter_mem hN hO)
    refine ⟨W, ⟨hWo.mem_nhds hyW, ?_⟩, fun z hz ↦ (hWU hz).1⟩
    have heq : W ∩ T.sphereProd ⁻¹' {q | ∀ j, q.2 ≠ ((p (β q.1) j : ℂ) : OnePoint ℂ)} =
        W ∩ T.sphereProd ⁻¹' {q | q.2 ≠ (((fun t ↦ p t j) (β q.1) : ℂ) : OnePoint ℂ)} := by
      ext z
      constructor
      · rintro ⟨hzW, hzV⟩
        exact ⟨hzW, hzV j⟩
      · rintro ⟨hzW, hzj⟩
        refine ⟨hzW, fun k ↦ ?_⟩
        by_cases hk : k = j
        · subst hk
          exact hzj
        · exact (hWU hzW).2 k hk
    rw [heq]
    exact hWc
  · push_neg at hbr
    have hV : ∀ᶠ z in 𝓝 x, ∀ j,
        T.sphere z ≠ ((p (β (T.projection z)) j : ℂ) : OnePoint ℂ) :=
      eventually_all.2 fun j ↦ (hopen j).mem_nhds (hbr j)
    haveI := T.locallyConnectedSpace_total_aux
    obtain ⟨W, ⟨hWo, hxW, hWc⟩, hWN⟩ :=
      (LocallyConnectedSpace.open_connected_basis x).mem_iff.mp (inter_mem hN hV)
    refine ⟨W, ⟨hWo.mem_nhds hxW, ?_⟩, fun z hz ↦ (hWN hz).1⟩
    have heq : W ∩ T.sphereProd ⁻¹' {q | ∀ j, q.2 ≠ ((p (β q.1) j : ℂ) : OnePoint ℂ)} = W :=
      inter_eq_left.mpr fun z hz ↦ (hWN hz).2
    rw [heq]
    exact hWc

end HodgeLean.Foundations.Library.Hurwitz
