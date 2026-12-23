module

public import HodgeLean.Foundations.Program.RelativeFramePlumbingProofs
public import HodgeLean.Foundations.Program.PrymVariationFramesDefs
public import HodgeLean.Foundations.Program.CurveJacobianAPlane

@[expose] public section

/-! # Plumbing description, stages A′ and B: statement draft
Implications from the B6-2b configuration to the radius separation and the tent preimages of the
plumbing description; from an annulus point and a moving branch value to the explicit pullback of
sector forms along the root map; from the radius to an operator-norm analytic family of pulled-back
sector maps between fixed bounded holomorphic spaces; from a holomorphic form and a relatively
compact chart piece to a bounded coefficient; from a connected holomorphic finite covering of a
punctured disc to a power-map coordinate; from a nonvanishing family on a convex parameter set
times a punctured disc, standard on a collar, to a continuous normalized `n`-th root; and from a
continuous `n`-th root of a holomorphic function to its holomorphy.

Not claimed: any statement about the B6-2b total space `C` itself (the covering of B7a, the
components of B7b, B7e, B7f and the moving root B8 on `C`), the operator `δ_t`, its range (C9),
its kernel (C7), relative forms or frames. The finite piece cover, the bounded form space, its
Banach property and its coefficient maps (A13–A17 core) are the `rf2_` declarations of the C8 gate
and are not restated.
-/

noncomputable section
open Set Manifold Filter Topology
open scoped ContDiff BoundedContinuousFunction
namespace HodgeLean.Foundations.Program

/-- Radius separation (B1): eight radii are less than the distance of two moving branch values, and
four radii are less than the distance of each from `0` and from `1`. Hence the discs `D(b_i, 3r)`
are pairwise disjoint, avoid `0` and `1`, and meet no other tent disc. Source: the definition
`b6t_radius`, whose sum counts each pair of indices twice. -/
theorem rf3_radius_separation (b : Fin 10 → ℂ) (hb : b ∈ b6_chart) :
    (∀ i j : Fin 10, i ≠ j → 8 * b6t_radius b < dist (b i) (b j)) ∧
      ∀ i : Fin 10, 4 * b6t_radius b < ‖b i‖ ∧ 4 * b6t_radius b < ‖b i - 1‖ :=
  rf3_radius_separation_aux b hb

example := @rf3_radius_separation

/-- Tent preimages (B2): the plane push fixes every point outside the open tent discs, sends
`b_i` to `t_i`, maps each tent disc into itself, and for `r < ρ ≤ 3r` the preimage of `D(b_i, ρ)`
is `D(b_i, ρ)`. So `f_t⁻¹(D(b_i, ρ)) = f⁻¹(D(b_i, ρ))` for every fibre map `f_t`.
Source: `b6t_plane`, `b6t_discs`. -/
theorem rf3_tent_preimage (b : Fin 10 → ℂ) (hb : b ∈ b6_chart) (t : Fin 10 → ℂ)
    (ht : t ∈ b6t_polydisc b) :
    (∀ z : ℂ, (∀ i, b6t_radius b ≤ dist z (b i)) → b6t_plane b t z = z) ∧
      (∀ i : Fin 10, b6t_plane b t (b i) = t i ∧
        MapsTo (b6t_plane b t) (Metric.ball (b i) (b6t_radius b))
          (Metric.ball (b i) (b6t_radius b)) ∧
        ∀ ρ : ℝ, b6t_radius b < ρ → ρ ≤ 3 * b6t_radius b →
          b6t_plane b t ⁻¹' Metric.ball (b i) ρ = Metric.ball (b i) ρ) :=
  rf3_tent_preimage_aux b hb t ht

example := @rf3_tent_preimage

/-- Differential pullback of sector forms (A′, C3's pointwise identity): on the annulus `A_n`, with
`|ε| < r`, the root map satisfies `Φ_ε(u)ⁿ = uⁿ − ε`, has derivative `(1 − εu⁻ⁿ)^{1/n − 1}`, and the
pullback `(β ∘ Φ_ε) Φ_ε'` of the sector coefficient at the moving value `c + ε` is the explicit
multiplier formula with the fixed argument `c + uⁿ`. Source: Ahlfors, *Complex Analysis*, 3rd ed.,
Ch. 3, §4 (principal branch, `z^{a+b} = z^a z^b` for `z ≠ 0`). -/
theorem rf3_sector_pullback (n : ℕ) (hn : 1 ≤ n) (r : ℝ) (hr : 0 < r) (c ε : ℂ)
    (hε : ‖ε‖ < r) (u : ℂ) (hu : u ∈ b63r_annulus n r) (g : Fin n → ℂ → ℂ) :
    rf3_rootMap n ε u ^ n = u ^ n - ε ∧
      HasDerivAt (rf3_rootMap n ε) ((1 - ε * u ^ (-(n : ℤ))) ^ ((n : ℂ)⁻¹ - 1)) u ∧
      rf3_sectorCoeff n g (c + ε) (rf3_rootMap n ε u) *
          (1 - ε * u ^ (-(n : ℤ))) ^ ((n : ℂ)⁻¹ - 1) =
        rf3_sectorPull n g c ε u :=
  rf3_sector_pullback_aux n hn r hr c ε hε u hu g

example := @rf3_sector_pullback

/-- Analytic pullback operator (A′, the analytic input of C5): there is a family of bounded
operators from `n`-tuples of bounded holomorphic functions on `D(c, 2r)` to bounded holomorphic
functions on `A_n`, analytic in operator norm on `|ε| < r`, acting by the pulled-back sector
formula. Analyticity in `t`; Kato, *Perturbation Theory for Linear Operators*, 2nd ed., Ch. Source:
III, §3.1; `b63r_binomial_multiplier`. -/
theorem rf3_sectorPull_analytic (n : ℕ) (hn : 1 ≤ n) (r : ℝ) (hr : 0 < r) (c : ℂ) :
    ∃ S : ℂ → ((Fin n → b63r_bddHol (Metric.ball c (2 * r))) →L[ℂ]
        b63r_bddHol (b63r_annulus n r)),
      AnalyticOnNhd ℂ S (Metric.ball 0 r) ∧
        ∀ ε ∈ Metric.ball (0 : ℂ) r, ∀ (g : Fin n → b63r_bddHol (Metric.ball c (2 * r)))
          (u : b63r_annulus n r),
          ((S ε g : b63r_bddHol (b63r_annulus n r)) : b63r_annulus n r →ᵇ ℂ) u =
            rf3_sectorPull n (fun j ↦ rf3_extendBdd (g j)) c ε u :=
  rf3_sectorPull_analytic_aux n hn r hr c

example := @rf3_sectorPull_analytic

/-- Bounded restriction (A′): the coefficient of a holomorphic form in an analytic chart is a
bounded holomorphic function on every piece whose closure is compact and inside the chart
target. This places restrictions of global forms in the piece coefficient spaces.
Source: Forster, *Lectures on Riemann Surfaces*, §9; continuity on a compact set. -/
theorem rf3_holForm_coeff_bdd {C : Type} [TopologicalSpace C] [ChartedSpace ℂ C]
    [IsManifold 𝓘(ℂ, ℂ) ω C] (θ : b3_HolForm ℂ C) (e : OpenPartialHomeomorph C ℂ)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, ℂ) ω C) (V : Set ℂ)
    (hVc : IsCompact (closure V)) (hVe : closure V ⊆ e.target) :
    ∃ g ∈ b63r_bddHol V, ∀ z : V,
      (g : V →ᵇ ℂ) z = rf3_chartCoeff (θ : TangentBundle 𝓘(ℂ, ℂ) C → ℂ) e z :=
  rf3_holForm_coeff_bdd_aux θ e he V hVc hVe

example := @rf3_holForm_coeff_bdd

/-- Classification of connected finite coverings of a punctured disc (B7d): a holomorphic
covering of `D(c, ρ) ∖ {c}` of degree `k ≥ 1` by a connected Riemann surface is `c + vᵏ` for an
injective holomorphic `v` onto `{v ≠ 0 : |v|ᵏ < ρ}`.
Source: Forster, *Lectures on Riemann Surfaces*, §§4–5 (coverings and their lifts);
Hatcher, *Algebraic Topology*, Prop. 1.33 (lifting criterion) and §1.3 (classification). -/
theorem rf3_punctured_cover_classify {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y]
    [IsManifold 𝓘(ℂ, ℂ) ω Y] [ConnectedSpace Y] (c : ℂ) (ρ : ℝ) (k : ℕ) (hk : 0 < k)
    (q : Y → ℂ) (hq : MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) q)
    (hrange : ∀ y, q y ∈ Metric.ball c ρ \ {c})
    (hcov : IsCoveringMapOn q (Metric.ball c ρ \ {c}))
    (hdeg : ∀ z ∈ Metric.ball c ρ \ {c}, Nat.card (q ⁻¹' {z}) = k) :
    ∃ v : Y → ℂ, MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) v ∧ Function.Injective v ∧
      range v = {w : ℂ | w ≠ 0 ∧ ‖w‖ ^ k < ρ} ∧ ∀ y, q y = c + v y ^ k :=
  rf3_punctured_cover_classify_aux c ρ k hk q hq hrange hcov hdeg

example := @rf3_punctured_cover_classify

/-- Moving root (B8b–B8e, generic form): a family `F(t, u)`, continuous on a convex parameter set
times a disc, vanishing only at `u = 0`, and equal to `uⁿ − e(t)` with `|e(t)| < ρ'ⁿ` on the collar
`ρ' < |u| < ρ`, has a continuous `n`-th root equal to the principal root map on the collar. Source:
Hatcher, *Algebraic Topology*, Prop. 1.33 (lifting criterion for `z ↦ zⁿ`); the winding number of
`uⁿ − e` on a collar circle is `n`. -/
theorem rf3_moving_root {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : Set E) (hP : Convex ℝ P) (n : ℕ) (hn : 1 ≤ n) (ρ' ρ : ℝ) (hρ' : 0 < ρ')
    (hρ : ρ' < ρ) (F : E × ℂ → ℂ) (hF : ContinuousOn F (P ×ˢ Metric.ball 0 ρ))
    (hF0 : ∀ t ∈ P, ∀ u ∈ Metric.ball (0 : ℂ) ρ, F (t, u) = 0 ↔ u = 0) (e : E → ℂ)
    (he : ∀ t ∈ P, ‖e t‖ < ρ' ^ n)
    (hcollar : ∀ t ∈ P, ∀ u : ℂ, ρ' < ‖u‖ → ‖u‖ < ρ → F (t, u) = u ^ n - e t) :
    ∃ w : E × ℂ → ℂ, ContinuousOn w (P ×ˢ Metric.ball 0 ρ) ∧
      ∀ t ∈ P, ∀ u ∈ Metric.ball (0 : ℂ) ρ, w (t, u) ^ n = F (t, u) ∧
        (ρ' < ‖u‖ → w (t, u) = rf3_rootMap n (e t) u) :=
  rf3_moving_root_aux P hP n hn ρ' ρ hρ' hρ F hF hF0 e he hcollar

example := @rf3_moving_root

/-- Holomorphy of continuous roots (B8d–B8e): a continuous function on an open set whose `n`-th
power is holomorphic is holomorphic. Off the zeros it is a local branch of the root; at isolated
zeros the singularity is removable; on components where the power vanishes it is zero.
Source: Ahlfors, *Complex Analysis*, 3rd ed., Ch. 4, Thm. 7 (removable singularities);
inverse function theorem for `w ↦ wⁿ` at `w ≠ 0`. -/
theorem rf3_root_differentiable (U : Set ℂ) (hU : IsOpen U) (n : ℕ) (hn : 1 ≤ n)
    (w : ℂ → ℂ) (hw : ContinuousOn w U) (hwn : DifferentiableOn ℂ (fun z ↦ w z ^ n) U) :
    DifferentiableOn ℂ w U :=
  rf3_root_differentiable_aux U hU n hn w hw hwn

example := @rf3_root_differentiable

/-! ## Satisfiable instances, non-degenerate

Every check below uses only definitions and checked repository results, never a
statement of this file. -/

/-- The base configuration satisfies B1 and B2's premise, and the polydisc contains a parameter
other than the base, so the tent push is not the identity. -/
example : b6_base ∈ b6_chart ∧ ∃ t ∈ b6t_polydisc b6_base, t ≠ b6_base := by
  refine ⟨b6_base_mem, ?_⟩
  have hr := (b6t_discs b6_base b6_base_mem).1
  refine ⟨Function.update b6_base 0 (b6_base 0 + (b6t_radius b6_base / 2 : ℝ)), ?_, ?_⟩
  · intro i
    rw [Metric.mem_ball]
    by_cases hi : i = 0
    · subst hi
      simp only [Function.update_self, dist_self_add_left, Complex.norm_real, Real.norm_eq_abs]
      rw [abs_of_pos (by positivity)]
      linarith
    · simp [Function.update_of_ne hi, hr]
  · intro h
    have := congrFun h 0
    simp only [Function.update_self, add_eq_left, Complex.ofReal_eq_zero] at this
    linarith

/-- The pullback identity applies at a genuine moving value `ε = 1/2 ≠ 0`, degree two. -/
example : (6 / 5 : ℂ) ∈ b63r_annulus 2 1 ∧ ‖(1 / 2 : ℂ)‖ < 1 ∧ (1 / 2 : ℂ) ≠ 0 := by
  refine ⟨⟨?_, ?_⟩, ?_, by norm_num⟩ <;> norm_num [Complex.norm_div]

/-- The pulled-back operator family acts between nonzero spaces in degree two. -/
example : (b63r_annulus 2 1).Nonempty ∧
    ∃ g : Fin 2 → b63r_bddHol (Metric.ball (0 : ℂ) (2 * 1)), g ≠ 0 := by
  refine ⟨⟨6 / 5, ?_, ?_⟩, ?_⟩
  · norm_num [Complex.norm_div]
  · norm_num [Complex.norm_div]
  · refine ⟨fun _ ↦ ⟨BoundedContinuousFunction.const _ 1, fun _ ↦ 1, differentiableOn_const 1,
      fun _ ↦ rfl⟩, fun h ↦ ?_⟩
    have := congrArg (fun g : Fin 2 → b63r_bddHol (Metric.ball (0 : ℂ) (2 * 1)) ↦
      ((g 0 : b63r_bddHol _) : Metric.ball (0 : ℂ) (2 * 1) →ᵇ ℂ) ⟨0, by norm_num⟩) h
    simp at this

/-- The bounded-restriction premises hold for the nonzero form `dz` on the plane, the identity
chart and the unit disc. -/
example : ∃ θ : b3_HolForm ℂ ℂ, θ ≠ 0 ∧ chartAt ℂ (0 : ℂ) ∈ IsManifold.maximalAtlas 𝓘(ℂ, ℂ) ω ℂ ∧
    IsCompact (closure (Metric.ball (0 : ℂ) 1)) ∧
    closure (Metric.ball (0 : ℂ) 1) ⊆ (chartAt ℂ (0 : ℂ)).target := by
  refine ⟨⟨b3A_polyForm 1, b3A_polyForm_mem 1⟩, fun h ↦ ?_, IsManifold.chart_mem_maximalAtlas _,
    ?_, by simp⟩
  · have := congrArg (fun θ : b3_HolForm ℂ ℂ ↦ (θ : TangentBundle 𝓘(ℂ, ℂ) ℂ → ℂ)
      ⟨0, (show TangentSpace 𝓘(ℂ, ℂ) (0 : ℂ) from (1 : ℂ))⟩) h
    simp [b3A_polyForm] at this
  · rw [closure_ball _ one_ne_zero]
    exact isCompact_closedBall _ _

/-- The moving-root premises hold for a family of degree two that is not holomorphic in `u` and
whose collar value `e t = t` is not constant. -/
example : ∃ (P : Set ℂ) (F : ℂ × ℂ → ℂ) (e : ℂ → ℂ), Convex ℝ P ∧ (0 : ℂ) ∈ P ∧
    (1 / 4 : ℂ) ∈ P ∧ e 0 ≠ e (1 / 4) ∧
    ContinuousOn F (P ×ˢ Metric.ball 0 2) ∧
    (∀ t ∈ P, ∀ u ∈ Metric.ball (0 : ℂ) 2, F (t, u) = 0 ↔ u = 0) ∧
    (∀ t ∈ P, ‖e t‖ < (1 : ℝ) ^ 2) ∧
    (∀ t ∈ P, ∀ u : ℂ, 1 < ‖u‖ → ‖u‖ < 2 → F (t, u) = u ^ 2 - e t) := by
  refine ⟨Metric.ball 0 (1 / 2), fun p ↦ p.2 ^ 2 - p.1 * ((min 1 (‖p.2‖ ^ 2) : ℝ) : ℂ), id,
    convex_ball _ _, by simp, by norm_num, by norm_num, ?_, ?_, ?_, ?_⟩
  · exact Continuous.continuousOn (by fun_prop)
  · intro t ht u _
    constructor
    · intro h
      by_contra hu
      have hu' : 0 < ‖u‖ := norm_pos_iff.mpr hu
      have h1 : u ^ 2 = t * ((min 1 (‖u‖ ^ 2) : ℝ) : ℂ) := sub_eq_zero.mp h
      have h2 := congrArg norm h1
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (le_min zero_le_one (by positivity))] at h2
      have ht' : ‖t‖ < 1 / 2 := by simpa using ht
      have hmin : min 1 (‖u‖ ^ 2) ≤ ‖u‖ ^ 2 := min_le_right _ _
      have : ‖u‖ ^ 2 ≤ 1 / 2 * ‖u‖ ^ 2 := by
        calc ‖u‖ ^ 2 = ‖t‖ * min 1 (‖u‖ ^ 2) := h2
          _ ≤ 1 / 2 * ‖u‖ ^ 2 := mul_le_mul ht'.le hmin (by positivity) (by norm_num)
      nlinarith [pow_pos hu' 2]
    · rintro rfl
      simp
  · intro t ht
    have : ‖t‖ < 1 / 2 := by simpa using ht
    simp only [id, one_pow]
    linarith
  · intro t _ u hu _
    have : min 1 (‖u‖ ^ 2) = 1 := min_eq_left (by nlinarith)
    simp [this]

/-- Holomorphy of roots applies to a nonconstant root of degree three. -/
example : ContinuousOn (fun z : ℂ ↦ z) univ ∧
    DifferentiableOn ℂ (fun z : ℂ ↦ (fun z : ℂ ↦ z) z ^ 3) univ ∧
    (fun z : ℂ ↦ z) 0 ≠ (fun z : ℂ ↦ z) 1 :=
  ⟨continuousOn_id, (differentiable_id.pow 3).differentiableOn, by norm_num⟩

/-- The punctured unit disc, as the preimage of itself under squaring. -/
private def rf3_sqDisc : TopologicalSpace.Opens ℂ :=
  ⟨(fun v : ℂ ↦ v ^ 2) ⁻¹' (Metric.ball (0 : ℂ) 1 \ {0}),
    (Metric.isOpen_ball.sdiff isClosed_singleton).preimage (continuous_pow 2)⟩

/-- The classification premises hold for the squaring map from the punctured disc onto
itself: a connected covering of degree two, not one. -/
example : ConnectedSpace rf3_sqDisc ∧
    MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (fun y : rf3_sqDisc ↦ (y : ℂ) ^ 2) ∧
    (∀ y : rf3_sqDisc, (y : ℂ) ^ 2 ∈ Metric.ball (0 : ℂ) 1 \ {0}) ∧
    IsCoveringMapOn (fun y : rf3_sqDisc ↦ (y : ℂ) ^ 2) (Metric.ball (0 : ℂ) 1 \ {0}) ∧
    ∀ z ∈ Metric.ball (0 : ℂ) 1 \ {0},
      Nat.card ((fun y : rf3_sqDisc ↦ (y : ℂ) ^ 2) ⁻¹' {z}) = 2 := by
  have hS : IsOpen (Metric.ball (0 : ℂ) 1 \ {0}) := Metric.isOpen_ball.sdiff isClosed_singleton
  have hmem : ∀ y : rf3_sqDisc, (y : ℂ) ^ 2 ∈ Metric.ball (0 : ℂ) 1 \ {0} := fun y ↦ y.2
  have hcarrier : ∀ v : ℂ, v ∈ rf3_sqDisc ↔ v ≠ 0 ∧ ‖v‖ < 1 := by
    intro v
    change v ^ 2 ∈ Metric.ball (0 : ℂ) 1 \ {0} ↔ _
    simp only [Set.mem_sdiff, Metric.mem_ball, dist_zero_right, norm_pow, Set.mem_singleton_iff,
      pow_eq_zero_iff two_ne_zero.symm.symm]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h2, by nlinarith [norm_nonneg v]⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by nlinarith [norm_nonneg v], h1⟩
  refine ⟨?_, ?_, hmem, ?_, ?_⟩
  · have hset : (Metric.ball (0 : ℂ) 1 \ {0}) = (rf3_sqDisc : Set ℂ) := by
      ext v
      rw [SetLike.mem_coe, hcarrier]
      simp [and_comm]
    have hpre : IsPreconnected (Metric.ball (0 : ℂ) 1 \ {0}) :=
      b4cov_isPreconnected_diff_finite Metric.isOpen_ball (convex_ball _ _).isPreconnected
        (Set.finite_singleton 0) fun s _ ↦ b4cov_goodPoint (Module.finrank_self ℂ) s
    have hne : (Metric.ball (0 : ℂ) 1 \ {0}).Nonempty :=
      ⟨1 / 2, by norm_num [Metric.mem_ball]⟩
    rw [hset] at hpre hne
    exact isConnected_iff_connectedSpace.mp ⟨hne, hpre⟩
  · intro y
    have h1 : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (Subtype.val : rf3_sqDisc → ℂ) y :=
      (contMDiff_subtype_val (n := ω) (I := 𝓘(ℂ, ℂ)) y).mdifferentiableAt (by simp)
    have h2 : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (fun v : ℂ ↦ v ^ 2) (y : ℂ) :=
      ((differentiable_pow 2) (y : ℂ)).mdifferentiableAt
    exact h2.comp y h1
  · refine IsCoveringMapOn.of_isCoveringMap_subtype hS hmem ?_
    have hsub : Metric.ball (0 : ℂ) 1 \ {0} ⊆ ({0} : Set ℂ)ᶜ :=
      fun _ hz ↦ hz.2
    exact ((isCoveringMapOn_npow (𝕜 := ℂ) 2 (by norm_num)).mono
      hsub).isCoveringMap_restrictPreimage
  · intro z hz
    obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq z two_pos
    have hz0 : z ≠ 0 := hz.2
    have hs0 : s ≠ 0 := by rintro rfl; simp at hs; exact hz0 hs.symm
    have hsm : ∀ v : ℂ, v ^ 2 = z → v ∈ rf3_sqDisc := fun v hv ↦ by
      rw [hcarrier]
      have hz1 : ‖z‖ < 1 := by simpa using hz.1
      refine ⟨by rintro rfl; simp at hv; exact hz0 hv.symm, ?_⟩
      have : ‖v‖ ^ 2 < 1 := by rw [← norm_pow, hv]; exact hz1
      nlinarith [norm_nonneg v]
    have hroots : ∀ v : ℂ, v ^ 2 = z ↔ v = s ∨ v = -s := by
      intro v; rw [← hs]; exact sq_eq_sq_iff_eq_or_eq_neg
    let f : Bool → (fun y : rf3_sqDisc ↦ (y : ℂ) ^ 2) ⁻¹' {z} := fun b ↦
      ⟨⟨if b then s else -s, hsm _ (by cases b <;> simp [hs])⟩,
        by cases b <;> simp [hs]⟩
    have hf : Function.Bijective f := by
      constructor
      · intro a b hab
        have := congrArg (fun y : (fun y : rf3_sqDisc ↦ (y : ℂ) ^ 2) ⁻¹' {z} ↦ ((y : rf3_sqDisc) : ℂ)) hab
        simp only [f] at this
        cases a <;> cases b <;>
          simp only [Bool.false_eq_true, ite_true, ite_false] at this
        · rfl
        · exact absurd (by linear_combination -this / 2 : s = 0) hs0
        · exact absurd (by linear_combination this / 2 : s = 0) hs0
        · rfl
      · rintro ⟨y, hy⟩
        rcases (hroots y).mp hy with h | h
        · exact ⟨true, Subtype.ext (Subtype.ext (by simp [f, h]))⟩
        · exact ⟨false, Subtype.ext (Subtype.ext (by simp [f, h]))⟩
    rw [← Nat.card_eq_of_bijective f hf]
    simp

/-! ## Chain check

The stage served is the `analytic` coefficient condition in `b63e_relForm`
(`PrymVariationFramesDefs.lean:25`): an analytic `a` on parameter chart targets. On the annulus
`W_x`, the inner coefficient of a kernel family is the pulled-back sector formula. An analytic
parameter family of sector data and an analytic moving value give, through
`rf3_sectorPull_analytic` and stage A's `b63r_eval_analytic`, a jointly analytic coefficient
function of exactly that shape. -/

example : (b63e_relForm : (b : Fin 10 → ℂ) → (C : Type) → [TopologicalSpace C] →
    [ChartedSpace ((Fin 10 → ℂ) × ℂ) (b6t_polydisc b × C)] →
    (V : Set (Fin 10 → ℂ)) → (hV : V ⊆ b6t_polydisc b) →
    [∀ t : V, ChartedSpace ℂ (b63l_parameterFibre b C V hV t)] →
    [∀ t : V, IsManifold 𝓘(ℂ, ℂ) ω (b63l_parameterFibre b C V hV t)] →
    Set (Fin 10 → ℂ) →
    Submodule ℂ ((t : V) → TangentBundle 𝓘(ℂ, ℂ) (b63l_parameterFibre b C V hV t) → ℂ)) =
    b63e_relForm := rfl

example (n : ℕ) (hn : 1 ≤ n) (r : ℝ) (hr : 0 < r) (c : ℂ) {k : ℕ} (W : Set (Fin k → ℂ))
    (hW : IsOpen W) (ε : (Fin k → ℂ) → ℂ) (hε : AnalyticOnNhd ℂ ε W)
    (hεr : MapsTo ε W (Metric.ball 0 r))
    (g : (Fin k → ℂ) → Fin n → b63r_bddHol (Metric.ball c (2 * r)))
    (hg : AnalyticOnNhd ℂ g W) :
    ∃ a : (Fin k → ℂ) × ℂ → ℂ, AnalyticOnNhd ℂ a (W ×ˢ b63r_annulus n r) ∧
      ∀ p ∈ W ×ˢ b63r_annulus n r,
        a p = rf3_sectorPull n (fun j ↦ rf3_extendBdd (g p.1 j)) c (ε p.1) p.2 := by
  classical
  obtain ⟨S, hS, hSf⟩ := rf3_sectorPull_analytic n hn r hr c
  have hA : IsOpen (b63r_annulus n r) :=
    (isOpen_lt continuous_const (continuous_norm.pow n)).inter
      (isOpen_lt (continuous_norm.pow n) continuous_const)
  have he : AnalyticOnNhd ℂ (fun p ↦ S (ε p) (g p)) W := by
    intro p hp
    have h1 : AnalyticAt ℂ (fun p ↦ (S (ε p), g p)) p :=
      ((hS.comp hε hεr) p hp).prod (hg p hp)
    exact (ContinuousLinearMap.id ℂ _).analyticAt_bilinear _ |>.comp h1
  refine ⟨_, b63r_eval_analytic hA W hW _ he, fun p hp ↦ ?_⟩
  rw [dite_eq_left_of_eq_true (eq_true hp.2)]
  exact hSf (ε p.1) (hεr hp.1) (g p.1) ⟨p.2, hp.2⟩

end HodgeLean.Foundations.Program
