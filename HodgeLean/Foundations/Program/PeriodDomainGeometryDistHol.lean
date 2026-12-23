module

public import HodgeLean.Foundations.Program.PeriodDomainGeometryDistCurve
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.LocallyConvex.HahnBanach

@[expose] public section

/-!
# Track D1b: holomorphic curves in the period domain and the distance

A holomorphic family of subspaces is continuous in the topology of flags: if `F(z)` is a
holomorphic frame, the orthogonal projection onto its span is `F (F† F)⁻¹ F†`, continuous where
`F` is injective. With the holomorphy of chart transitions this makes the chart coordinates of a
holomorphic map `Φ : U → D` complex differentiable near every centre, hence `C¹`; the image of a
`C¹` curve `c` in `U` is then admissible, with speed `‖Φ'(c t)‖ |c'(t)|`. This bounds the
distance by `∫ ‖Φ'(c t)‖ |c'(t)| dt`. The inputs on charts are hypotheses below;
`PeriodDomainGeometryProofs` supplies them.
-/

noncomputable section

open Module Set Topology Filter
open scoped TensorProduct ComplexConjugate ENNReal Matrix InnerProductSpace

namespace HodgeLean.Foundations.Program

open HodgeBlocks

variable {V : Type*} [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V]
variable (n : ℤ) (Q : LinearMap.BilinForm ℚ V) (f : ℤ → ℕ)

local notation "EV" => EuclideanSpace ℂ (Fin (finrank ℂ (ℂ ⊗[ℚ] V)))
local notation "MatV" => Fin (finrank ℂ (ℂ ⊗[ℚ] V)) → Fin (finrank ℂ (ℂ ⊗[ℚ] V)) → ℂ

/-! ### Projections onto the span of a frame -/

section Frame

variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup X] [InnerProductSpace ℂ X] [FiniteDimensional ℂ X]

/-- `F (F† F)⁻¹ F†`, the orthogonal projection onto the range of an injective `F`. -/
def PeriodDomainGeometryDist_frameProj (F : X →L[ℂ] E) : E →L[ℂ] E :=
  F ∘L (Ring.inverse (ContinuousLinearMap.adjoint F ∘L F)) ∘L ContinuousLinearMap.adjoint F

theorem PeriodDomainGeometryDist_isUnit_gram {F : X →L[ℂ] E} (hF : Function.Injective F) :
    IsUnit (ContinuousLinearMap.adjoint F ∘L F) := by
  rw [ContinuousLinearMap.isUnit_iff_bijective]
  have hinj : Function.Injective (ContinuousLinearMap.adjoint F ∘L F) := by
    intro x y hxy
    apply hF
    have h0 : (ContinuousLinearMap.adjoint F ∘L F) (x - y) = 0 := by
      rw [map_sub, hxy, sub_self]
    have : ⟪F (x - y), F (x - y)⟫_ℂ = 0 := by
      rw [← ContinuousLinearMap.adjoint_inner_left]
      change ⟪(ContinuousLinearMap.adjoint F ∘L F) (x - y), x - y⟫_ℂ = 0
      rw [h0, inner_zero_left]
    rw [inner_self_eq_zero, map_sub, sub_eq_zero] at this
    exact this
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

/-- For injective `F`, `F (F† F)⁻¹ F†` is the orthogonal projection onto the range of `F`.
Source: Horn--Johnson, *Matrix Analysis*, §7.3 (orthogonal projections from frames). -/
theorem PeriodDomainGeometryDist_frameProj_eq {F : X →L[ℂ] E} (hF : Function.Injective F) :
    PeriodDomainGeometryDist_frameProj F = (LinearMap.range (F : X →ₗ[ℂ] E)).starProjection := by
  obtain ⟨u, hu⟩ := PeriodDomainGeometryDist_isUnit_gram hF
  ext1 v
  symm
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · exact LinearMap.mem_range_self _ _
  · rintro _ ⟨c, rfl⟩
    change ⟪v - F _, F c⟫_ℂ = 0
    rw [← ContinuousLinearMap.adjoint_inner_left, map_sub]
    have : ContinuousLinearMap.adjoint F (F (Ring.inverse (ContinuousLinearMap.adjoint F ∘L F)
        (ContinuousLinearMap.adjoint F v))) = ContinuousLinearMap.adjoint F v := by
      change (ContinuousLinearMap.adjoint F ∘L F) (Ring.inverse (ContinuousLinearMap.adjoint F ∘L F)
        (ContinuousLinearMap.adjoint F v)) = _
      rw [← hu, Ring.inverse_unit, ← mul_apply_eq_comp, Units.mul_inv,
        one_apply_eq_self]
    simp [this]

theorem PeriodDomainGeometryDist_frameProj_continuousAt {F : ℂ → X →L[ℂ] E} {z₀ : ℂ}
    (hF : ContinuousAt F z₀) (hinj : Function.Injective (F z₀)) :
    ContinuousAt (fun z ↦ PeriodDomainGeometryDist_frameProj (F z)) z₀ := by
  obtain ⟨u, hu⟩ := PeriodDomainGeometryDist_isUnit_gram hinj
  have hadj : ContinuousAt (fun z ↦ ContinuousLinearMap.adjoint (F z)) z₀ :=
    (ContinuousLinearMap.adjoint (𝕜 := ℂ) (E := X) (F := E)).continuous.continuousAt.comp hF
  have hM : ContinuousAt (fun z ↦ ContinuousLinearMap.adjoint (F z) ∘L F z) z₀ :=
    hadj.clm_comp hF
  have hinv : ContinuousAt (fun z ↦ Ring.inverse (ContinuousLinearMap.adjoint (F z) ∘L F z)) z₀ := by
    exact (NormedRing.inverse_continuousAt u).comp_of_eq hM hu.symm
  exact hF.clm_comp (hinv.clm_comp hadj)

end Frame

/-! ### Holomorphic families are continuous -/

/-- The frame operator `c ↦ Σ c_i v_i` of a family of vectors. -/
def PeriodDomainGeometryDist_frameOp {m : ℕ} (v : Fin m → EV) :
    EuclideanSpace ℂ (Fin m) →L[ℂ] EV :=
  ∑ i, (EuclideanSpace.proj i : EuclideanSpace ℂ (Fin m) →L[ℂ] ℂ).smulRight (v i)

omit [Module.Finite ℚ V] in
theorem PeriodDomainGeometryDist_frameOp_apply {m : ℕ} (v : Fin m → EV)
    (c : EuclideanSpace ℂ (Fin m)) : PeriodDomainGeometryDist_frameOp v c = ∑ i, c i • v i := by
  simp [PeriodDomainGeometryDist_frameOp]

/-- A holomorphic family of subspaces is continuous for the topology of the Grassmannian:
the projection onto its value is `F (F† F)⁻¹ F†` for a holomorphic frame `F`.
Source: Griffiths--Harris, *Principles of Algebraic Geometry*, ch. 1, §5; Kato, *Perturbation
Theory for Linear Operators*, ch. I, §4.6. -/
theorem PeriodDomainGeometryDist_continuousAt_proj {W : ℂ → Submodule ℂ (ℂ ⊗[ℚ] V)} {U : Set ℂ}
    (hW : d1_IsHolomorphicFamilyOn ℂ W U) {z₀ : ℂ} (hz₀ : z₀ ∈ U) :
    ContinuousAt (fun z ↦ d1b_proj (W z)) z₀ := by
  obtain ⟨O, hO, hz₀O, -, m, s, hs, hspan⟩ := hW z₀ hz₀
  set e : (Fin (finrank ℂ (ℂ ⊗[ℚ] V)) → ℂ) →L[ℂ] EV :=
    LinearMap.toContinuousLinearMap (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap
  have he (x : ℂ ⊗[ℚ] V) : d1b_euclid V x = e (d1_coord (ℂ ⊗[ℚ] V) x) := rfl
  set v : ℂ → Fin m → EV := fun z i ↦ d1b_euclid V (s i z)
  have hv : ContinuousAt v z₀ := by
    refine continuousAt_pi.mpr fun i ↦ ?_
    have h1 : ContinuousAt (d1_coord (ℂ ⊗[ℚ] V) ∘ s i) z₀ :=
      ((hs i).continuousOn).continuousAt (hO.mem_nhds hz₀O)
    exact e.continuous.continuousAt.comp h1
  set F : ℂ → EuclideanSpace ℂ (Fin m) →L[ℂ] EV := fun z ↦ PeriodDomainGeometryDist_frameOp (v z)
  have hF : ContinuousAt F z₀ := by
    have : Continuous (fun w : Fin m → EV ↦ PeriodDomainGeometryDist_frameOp w) := by
      unfold PeriodDomainGeometryDist_frameOp
      refine continuous_finsetSum _ fun i _ ↦ ?_
      exact (ContinuousLinearMap.smulRightL ℂ _ EV
        (EuclideanSpace.proj i : EuclideanSpace ℂ (Fin m) →L[ℂ] ℂ)).continuous.comp
        (continuous_apply i)
    exact this.continuousAt.comp hv
  have hFapp (z : ℂ) (c : EuclideanSpace ℂ (Fin m)) :
      F z c = d1b_euclid V (∑ i, c i • s i z) := by
    simp [F, PeriodDomainGeometryDist_frameOp_apply, v, map_sum, map_smul]
  have hinj (z : ℂ) (hz : z ∈ O) : Function.Injective (F z) := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    rw [hFapp, map_eq_zero_iff _ (d1b_euclid V).injective] at hc
    have := Fintype.linearIndependent_iff.mp (hspan z hz).1 (fun i ↦ c i) hc
    ext i
    simpa using this i
  have hrange (z : ℂ) (hz : z ∈ O) : LinearMap.range (F z : EuclideanSpace ℂ (Fin m) →ₗ[ℂ] EV) =
      (W z).map (d1b_euclid V).toLinearMap := by
    rw [← (hspan z hz).2]
    apply le_antisymm
    · rintro _ ⟨c, rfl⟩
      refine ⟨∑ i, c i • s i z, Submodule.sum_mem _ fun i _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩), (hFapp z c).symm⟩
    · rw [Submodule.map_span, Submodule.span_le]
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      refine ⟨EuclideanSpace.single i 1, ?_⟩
      change F z (EuclideanSpace.single i 1) = _
      rw [hFapp]
      rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj]) (by simp)]
      simp
  have heq : (fun z ↦ PeriodDomainGeometryDist_frameProj (F z)) =ᶠ[𝓝 z₀]
      fun z ↦ d1b_proj (W z) := by
    filter_upwards [hO.mem_nhds hz₀O] with z hz
    rw [PeriodDomainGeometryDist_frameProj_eq (hinj z hz)]
    simp only [d1b_proj, hrange z hz]
  exact (PeriodDomainGeometryDist_frameProj_continuousAt hF (hinj z₀ hz₀O)).congr heq

/-- A map whose steps are holomorphic families is continuous into the space of flags. -/
theorem PeriodDomainGeometryDist_continuousOn_of_holomorphic (Φ : ℂ → d1b_Flag V) {U : Set ℂ}
    (hΦ : ∀ p, d1_IsHolomorphicFamilyOn ℂ (fun z ↦ Φ z p) U) : ContinuousOn Φ U := by
  intro z₀ hz₀
  refine ContinuousAt.continuousWithinAt ?_
  have hind : IsInducing (d1b_flagEmbedding V) := ⟨rfl⟩
  rw [hind.continuousAt_iff]
  exact continuousAt_pi.mpr fun p ↦ PeriodDomainGeometryDist_continuousAt_proj (hΦ p) hz₀

/-! ### Chart coordinates of holomorphic maps -/

/-- The chart coordinates of a holomorphic map `Φ : U → D`, centred at `Φ z₀`, are complex
differentiable near `z₀`: near `z₁` they are the transition from the chart at `Φ z₁` applied to
the coordinates centred at `Φ z₁`. The hypotheses are the chart inputs: holomorphy at the centre,
holomorphy of transitions, the description of cells by opposition, its openness, and
`G ⊕ σG`.
Source: Griffiths--Schmid, Acta Math. 123 (1969), §3; Carlson--Müller-Stach--Peters, §4.3. -/
theorem PeriodDomainGeometryDist_chart_eventually (Φ : ℂ → d1b_Flag V) {U : Set ℂ}
    (hU : IsOpen U) (hΦ : ∀ p, d1_IsHolomorphicFamilyOn ℂ (fun z ↦ Φ z p) U)
    (hD : ∀ z ∈ U, Φ z ∈ d1_PeriodDomain n Q f)
    (hchart : ∀ z₁ ∈ U,
      DifferentiableAt ℂ (fun z ↦ PeriodDomainGeometryDist_coordAt Q (Φ z₁) (Φ z)) z₁)
    (htrans : ∀ G₀ G₁ : d1b_Flag V, G₀ ∈ d1_PeriodDomain n Q f → G₁ ∈ d1_PeriodDomain n Q f →
      AnalyticOnNhd ℂ (fun Y : d1b_nilCoord Q (d1b_conj G₁) ↦
        d1b_chartInv Q G₀ (d1b_conj G₀) (d1b_cell G₁ (Y : MatV)))
        {Y | d1b_IsOpposite n (d1b_cell G₁ (Y : MatV)) (d1b_conj G₀)})
    (hrange : ∀ G H : d1b_Flag V, G ∈ d1_PeriodDomain n Q f → H ∈ d1_PeriodDomain n Q f →
      d1b_IsOpposite n H (d1b_conj G) →
        H ∈ range (fun Y : d1b_nilCoord Q (d1b_conj G) ↦ d1b_cell G (Y : MatV)))
    (hopen : ∀ C H₀ : d1b_Flag V, H₀ ∈ d1_PeriodDomain n Q f → d1b_IsOpposite n H₀ C →
      ∀ᶠ H : d1b_Flag V in 𝓝 H₀, H ∈ d1_PeriodDomain n Q f → d1b_IsOpposite n H C)
    (hopp : ∀ G : d1b_Flag V, G ∈ d1_PeriodDomain n Q f → d1b_IsOpposite n G (d1b_conj G))
    {z₀ : ℂ} (hz₀ : z₀ ∈ U) :
    ∀ᶠ z₁ in 𝓝 z₀,
      DifferentiableAt ℂ (fun z ↦ PeriodDomainGeometryDist_coordAt Q (Φ z₀) (Φ z)) z₁ := by
  have hcont := PeriodDomainGeometryDist_continuousOn_of_holomorphic Φ hΦ
  have hcontAt (z : ℂ) (hz : z ∈ U) : ContinuousAt Φ z := hcont.continuousAt (hU.mem_nhds hz)
  set G₀ := Φ z₀
  set C₀ := d1b_conj G₀
  have hN : ∀ᶠ z₁ in 𝓝 z₀, z₁ ∈ U ∧ d1b_IsOpposite n (Φ z₁) C₀ := by
    filter_upwards [hU.mem_nhds hz₀, (hcontAt z₀ hz₀).eventually
      (hopen C₀ G₀ (hD z₀ hz₀) (hopp G₀ (hD _ hz₀)))] with z hz h
    exact ⟨hz, h (hD z hz)⟩
  filter_upwards [hN] with z₁ hz₁
  obtain ⟨hz₁U, hz₁opp⟩ := hz₁
  set G₁ := Φ z₁
  set C₁ := d1b_conj G₁
  set Y : ℂ → d1b_nilCoord Q C₁ := fun z ↦ d1b_chartInv Q G₁ C₁ (Φ z)
  have hev : ∀ᶠ z in 𝓝 z₁, d1b_cell G₁ (Y z : MatV) = Φ z := by
    filter_upwards [hU.mem_nhds hz₁U, (hcontAt z₁ hz₁U).eventually
      (hopen C₁ G₁ (hD z₁ hz₁U) (hopp G₁ (hD _ hz₁U)))] with z hz h
    exact Function.invFun_eq (hrange G₁ (Φ z) (hD z₁ hz₁U) (hD z hz) (h (hD z hz)))
  obtain ⟨π, hπ⟩ := Submodule.ClosedComplemented.of_finiteDimensional (d1b_nilCoord Q C₁)
  set T : d1b_nilCoord Q C₁ → d1b_nilCoord Q C₀ := fun Yv ↦
    d1b_chartInv Q G₀ C₀ (d1b_cell G₁ (Yv : MatV))
  have hπY (z : ℂ) : π (Y z : MatV) = Y z := hπ (Y z)
  have hT : AnalyticAt ℂ T (π (Y z₁ : MatV)) := by
    rw [hπY]
    refine htrans G₀ G₁ (hD z₀ hz₀) (hD z₁ hz₁U) (Y z₁) ?_
    show d1b_IsOpposite n (d1b_cell G₁ (Y z₁ : MatV)) C₀
    rw [hev.self_of_nhds]
    exact hz₁opp
  have hY : DifferentiableAt ℂ (fun z ↦ π (Y z : MatV)) z₁ :=
    π.differentiableAt.comp z₁ (hchart z₁ hz₁U)
  have h1 := DifferentiableAt.comp (g := T) (f := fun z ↦ π (Y z : MatV)) z₁
    hT.differentiableAt hY
  have hcomp : DifferentiableAt ℂ (fun z ↦ (T (π (Y z : MatV)) : MatV)) z₁ :=
    DifferentiableAt.comp (g := ⇑(d1b_nilCoord Q C₀).subtypeL) z₁
      (d1b_nilCoord Q C₀).subtypeL.differentiableAt h1
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards [hev] with z hz
  simp only [T, hπY]
  rw [hz]
  rfl

/-! ### The distance along holomorphic curves -/

/-- `‖w X‖² = |w|² ‖X‖²` for the Griffiths--Schmid norm and complex `w`.
Source: Griffiths--Schmid, Acta Math. 123 (1969), §3. -/
theorem PeriodDomainGeometryDist_gsNormSq_csmul (G : d1b_Flag V) (w : ℂ)
    (X : Module.End ℂ (ℂ ⊗[ℚ] V)) :
    d1b_gsNormSq n Q G (w • X) = ‖w‖ ^ 2 * d1b_gsNormSq n Q G X := by
  unfold d1b_gsNormSq
  simp only [map_smul, Matrix.conjTranspose_smul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.trace_smul, smul_eq_mul, Complex.star_def]
  rw [← mul_assoc, Complex.mul_conj', ← Complex.ofReal_pow, Complex.re_ofReal_mul]

/-- The distance between the ends of the image of a `C¹` curve under a holomorphic map is at
most the length `∫ ‖Φ'(c t)‖ |c'(t)| dt`. The hypotheses are the chart inputs of
`PeriodDomainGeometryDist_chart_eventually`.
Source: Griffiths--Schmid, Acta Math. 123 (1969), §9; do Carmo, *Riemannian Geometry*, ch. 7. -/
theorem PeriodDomainGeometryDist_dist_le_integral (Φ : ℂ → d1b_Flag V) {U : Set ℂ}
    (hU : IsOpen U) (hΦ : ∀ p, d1_IsHolomorphicFamilyOn ℂ (fun z ↦ Φ z p) U)
    (hD : ∀ z ∈ U, Φ z ∈ d1_PeriodDomain n Q f)
    (hchart : ∀ z₁ ∈ U,
      DifferentiableAt ℂ (fun z ↦ PeriodDomainGeometryDist_coordAt Q (Φ z₁) (Φ z)) z₁)
    (htrans : ∀ G₀ G₁ : d1b_Flag V, G₀ ∈ d1_PeriodDomain n Q f → G₁ ∈ d1_PeriodDomain n Q f →
      AnalyticOnNhd ℂ (fun Y : d1b_nilCoord Q (d1b_conj G₁) ↦
        d1b_chartInv Q G₀ (d1b_conj G₀) (d1b_cell G₁ (Y : MatV)))
        {Y | d1b_IsOpposite n (d1b_cell G₁ (Y : MatV)) (d1b_conj G₀)})
    (hrange : ∀ G H : d1b_Flag V, G ∈ d1_PeriodDomain n Q f → H ∈ d1_PeriodDomain n Q f →
      d1b_IsOpposite n H (d1b_conj G) →
        H ∈ range (fun Y : d1b_nilCoord Q (d1b_conj G) ↦ d1b_cell G (Y : MatV)))
    (hopen : ∀ C H₀ : d1b_Flag V, H₀ ∈ d1_PeriodDomain n Q f → d1b_IsOpposite n H₀ C →
      ∀ᶠ H : d1b_Flag V in 𝓝 H₀, H ∈ d1_PeriodDomain n Q f → d1b_IsOpposite n H C)
    (hopp : ∀ G : d1b_Flag V, G ∈ d1_PeriodDomain n Q f → d1b_IsOpposite n G (d1b_conj G))
    {c : ℝ → ℂ} (hc : ContDiffOn ℝ 1 c (Icc 0 1)) (hcU : ∀ t ∈ Icc (0 : ℝ) 1, c t ∈ U) :
    d1b_dist n Q f (Φ (c 0)) (Φ (c 1)) ≤ ENNReal.ofReal
      (∫ t in (0 : ℝ)..1, Real.sqrt (d1b_speedSq n Q Φ (c t)) * ‖derivWithin c (Icc 0 1) t‖) := by
  set γ : ℝ → d1b_Flag V := fun t ↦ Φ (c t)
  have hcont := PeriodDomainGeometryDist_continuousOn_of_holomorphic Φ hΦ
  have hloc (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      ContDiffWithinAt ℝ 1 (PeriodDomainGeometryDist_coord Q γ t) (Icc 0 1) t ∧
        d1b_curveSpeed n Q γ t =
          Real.sqrt (d1b_speedSq n Q Φ (c t)) * ‖derivWithin c (Icc 0 1) t‖ := by
    set z₀ := c t
    set F : ℂ → MatV := fun z ↦ PeriodDomainGeometryDist_coordAt Q (Φ z₀) (Φ z)
    have hFa : AnalyticAt ℂ F z₀ := Complex.analyticAt_iff_eventually_differentiableAt.mpr
      (PeriodDomainGeometryDist_chart_eventually n Q f Φ hU hΦ hD hchart htrans hrange hopen hopp
        (hcU t ht))
    have hcd : DifferentiableWithinAt ℝ c (Icc 0 1) t :=
      (hc.differentiableOn one_ne_zero) t ht
    refine ⟨((hFa.contDiffAt (n := 1)).restrict_scalars ℝ).comp_contDiffWithinAt t (hc t ht), ?_⟩
    have hFd : HasFDerivAt F (((1 : ℂ →L[ℂ] ℂ).smulRight (deriv F z₀)).restrictScalars ℝ) z₀ :=
      hFa.differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ
    have hd : derivWithin (PeriodDomainGeometryDist_coord Q γ t) (Icc 0 1) t =
        derivWithin c (Icc 0 1) t • deriv F z₀ := by
      have := (hFd.comp_hasDerivWithinAt t hcd.hasDerivWithinAt).derivWithin
        (uniqueDiffOn_Icc zero_lt_one t ht)
      rw [show PeriodDomainGeometryDist_coord Q γ t = F ∘ c from rfl]
      simpa using this
    unfold d1b_curveSpeed
    rw [show (fun s ↦ (d1b_chartInv Q (γ t) (d1b_conj (γ t)) (γ s)).1) =
      PeriodDomainGeometryDist_coord Q γ t from rfl, hd, map_smul,
      PeriodDomainGeometryDist_gsNormSq_csmul, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (norm_nonneg _), mul_comm]
    rfl
  have hadm : d1b_IsAdmissible n Q f γ := by
    refine ⟨fun t ht ↦ hD _ (hcU t ht), ?_, fun t ht ↦ (hloc t ht).1⟩
    exact hcont.comp hc.continuousOn hcU
  refine (iInf₂_le γ ⟨hadm, rfl, rfl⟩).trans (le_of_eq ?_)
  refine congrArg ENNReal.ofReal (intervalIntegral.integral_congr fun t ht ↦ ?_)
  rw [uIcc_of_le zero_le_one] at ht
  exact (hloc t ht).2

end HodgeLean.Foundations.Program
