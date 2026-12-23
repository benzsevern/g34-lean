module

public import HodgeLean.Foundations.Program.G34Native.Assembly.JointPeriodPlane
public import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryGraphChartAnalytic
public import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryFamilyPullback

/-! # The scale-`c` joint period is analytic on the unit germ (unit FM-3, binder `han`)

* (a) `flatPlane_holomorphic`: the family `t ↦ (p.marking ⊗ ℂ) (d1_periodMap D.variation posPart _ ref
  (t / r) 1)` is a holomorphic family of subspaces (`d1_IsHolomorphicFamilyOn`) on
  `SlitPatch ∩ g34UnitGerm`. It is `d1_periodMap_holomorphic` composed with the rescaling
  `t ↦ t / r` (`unitBaseOf`, holomorphic on the unit germ) through
  `boundary_holomorphicFamily_comp`, then read through the fixed injective map `p.marking ⊗ ℂ`
  (`holomorphicFamily_map`).
* (b) `graphCoord_analyticOnNhd_of_holomorphicFamily`: if the image of the balanced graph planes
  `weil_period_F r (Z t)` along a fixed injective linear map is a holomorphic family, then the
  entries of `Z` are analytic. Local holomorphic frames give a head matrix (the spectral
  coordinates `graphHead`, after a left inverse of the map) that is invertible because the plane is
  a graph (`graphHead_injOn`); the graph vector of column `i` is the frame combination with
  coefficients from the inverse head matrix, and its trailing coordinate is `2 r Z`
  (`boundary_matrix_inverse_analytic`, `weil_period_spectral_frame_trailing`).
* (c) `jointPeriodScaled_analytic`: `AnalyticOnNhd ℂ (jointPeriodScaled hc hcells)
  (SlitPatch ∩ g34UnitGerm)`, in exactly the type of the `han` binder of
  `g34_actual_theoremA_of_premises` at `germ := g34UnitGerm`. From (a), (b) and the FM-2b plane
  formula `jointPeriodScaled_plane_unit` (whose model side carries the inverted similitude
  `cellsSimilitude c⁻¹`; a constant injective map, so it does not affect analyticity).

Independent of the FM-0 ruling. No assembly binder is edited here.
Assembly instrument: assumes the listed premises; it is not evidence that they hold. -/

@[expose] public section

noncomputable section

open Set Filter Topology Manifold
open HodgeLean.Foundations.Program HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Adapters
open scoped TensorProduct ContDiff Matrix

namespace HodgeLean.Foundations.Program.G34Native.G34JointPeriodAnalytic

open G34RetainedMarkNonchoice G34JointPeriodScaled G34PositivePart G34ModelCoordinates
open G34JointPeriodPlane
open MarkedReferencePrymEndpoint (boundaryAnchor)

/-! ### Holomorphic families: congruence and images along injective maps -/

section Families

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {B : Type*} [TopologicalSpace B] [ChartedSpace E B]
variable {H H' : Type*} [AddCommGroup H] [Module ℂ H] [Module.Finite ℂ H]
  [AddCommGroup H'] [Module ℂ H'] [Module.Finite ℂ H']

/-- A holomorphic family on `U` stays one after changing it off `U`.
Source: `d1_IsHolomorphicFamilyOn` (the frames live on open subsets of `U`). -/
theorem holomorphicFamily_congr {G G' : B → Submodule ℂ H} {U : Set B}
    (hG : d1_IsHolomorphicFamilyOn E G U) (h : ∀ b ∈ U, G b = G' b) :
    d1_IsHolomorphicFamilyOn E G' U := by
  intro b₁ hb₁
  obtain ⟨W, hWo, hb₁W, hWU, k, σ, hσ, hspan⟩ := hG b₁ hb₁
  refine ⟨W, hWo, hb₁W, hWU, k, σ, hσ, fun b hb ↦ ?_⟩
  obtain ⟨hli, hsp⟩ := hspan b hb
  exact ⟨hli, hsp.trans (h b (hWU hb))⟩

/-- The image of a holomorphic family along a fixed injective linear map is a holomorphic family.
Source: Griffiths, Publ. Math. IHES 38 (1970), §1 (holomorphic frames); a linear map is
holomorphic in coordinates (`ContinuousLinearMap.contMDiff`). -/
theorem holomorphicFamily_map {G : B → Submodule ℂ H} {U : Set B}
    (hG : d1_IsHolomorphicFamilyOn E G U) (A : H →ₗ[ℂ] H') (hA : Function.Injective A) :
    d1_IsHolomorphicFamilyOn E (fun b ↦ (G b).map A) U := by
  intro b₁ hb₁
  obtain ⟨W, hWo, hb₁W, hWU, k, σ, hσ, hspan⟩ := hG b₁ hb₁
  refine ⟨W, hWo, hb₁W, hWU, k, fun i b ↦ A (σ i b), fun i ↦ ?_, fun b hb ↦ ?_⟩
  · let L : (Fin (Module.finrank ℂ H) → ℂ) →L[ℂ] (Fin (Module.finrank ℂ H') → ℂ) :=
      LinearMap.toContinuousLinearMap
        ((d1_coord H').toLinearMap ∘ₗ A ∘ₗ (d1_coord H).symm.toLinearMap)
    have hcomp : (d1_coord H' ∘ fun b ↦ A (σ i b)) = L ∘ (d1_coord H ∘ σ i) := by
      funext b
      simp [L]
    show ContMDiffOn _ _ _ (d1_coord H' ∘ fun b ↦ A (σ i b)) W
    rw [hcomp]
    exact L.contMDiff.comp_contMDiffOn (hσ i)
  · obtain ⟨hli, hsp⟩ := hspan b hb
    refine ⟨hli.map' A (LinearMap.ker_eq_bot.mpr hA), ?_⟩
    show Submodule.span ℂ (Set.range fun i ↦ A (σ i b)) = (G b).map A
    rw [← hsp, Submodule.map_span, ← Set.range_comp]
    rfl

end Families

/-! ### Graph coordinates of a holomorphic family of balanced graphs -/

section Graph

variable {n : ℕ}

/-- The head coordinates of the balanced graph: the negative spectral coordinates on the `inl` block
and the positive ones on the `inr` block. Source: `weil_period_spectral`; van Geemen, LNM 1594,
§§5.7–5.10 (citation not checked against the text). -/
def graphHead (n : ℕ) :
    (ℂ ⊗[ℤ] weil_period_Lattice (Fin n ⊕ Fin n)) →ₗ[ℂ] (Fin n ⊕ Fin n → ℂ) :=
  LinearMap.pi (Sum.elim (fun k ↦ weil_period_spectral (-1) (Sum.inl k))
    (fun k ↦ weil_period_spectral 1 (Sum.inr k)))

example (x : ℂ ⊗[ℤ] weil_period_Lattice (Fin 1 ⊕ Fin 1)) :
    graphHead 1 x (Sum.inl 0) = weil_period_spectral (-1) (Sum.inl 0) x := rfl

/-- The head coordinates of a graph frame vector.
Source: `weil_period_spectral_frame_left`, `weil_period_spectral_frame_right`. -/
theorem graphHead_frame (r : Fin n ⊕ Fin n → ℝ) (Z : Matrix (Fin n) (Fin n) ℂ)
    (a : Fin n ⊕ Fin n) :
    graphHead n (weil_period_frame r Z a) = Pi.single a (2 * (r a : ℂ)) := by
  funext b
  cases b with
  | inl k =>
    show weil_period_spectral (-1) (Sum.inl k) (weil_period_frame r Z a) = _
    rw [weil_period_spectral_frame_left, Pi.single_apply]
    by_cases h : a = Sum.inl k
    · subst h
      simp
    · rw [if_neg h, if_neg (Ne.symm h)]
  | inr k =>
    show weil_period_spectral 1 (Sum.inr k) (weil_period_frame r Z a) = _
    rw [weil_period_spectral_frame_right, Pi.single_apply]
    by_cases h : a = Sum.inr k
    · subst h
      simp
    · rw [if_neg h, if_neg (Ne.symm h)]

/-- The head coordinates are injective on a balanced graph plane.
Source: `graphHead_frame`, `Submodule.mem_span_range_iff_exists_fun`. -/
theorem graphHead_injOn (r : Fin n ⊕ Fin n → ℝ) (hr : ∀ i, r i ≠ 0)
    (Z : Matrix (Fin n) (Fin n) ℂ) {x : ℂ ⊗[ℤ] weil_period_Lattice (Fin n ⊕ Fin n)}
    (hx : x ∈ weil_period_F r Z) (h0 : graphHead n x = 0) : x = 0 := by
  obtain ⟨g, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hx
  have hg : ∀ a, g a = 0 := by
    intro a
    have h := congrFun h0 a
    simp only [map_sum, map_smul, graphHead_frame, Finset.sum_apply, Pi.smul_apply,
      Pi.single_apply, smul_eq_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
      if_true, Pi.zero_apply] at h
    exact (mul_eq_zero.mp h).resolve_right
      (mul_ne_zero (by norm_num) (by exact_mod_cast hr a))
  simp only [hg, zero_smul, Finset.sum_const_zero]

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]

/-- A linear functional of a holomorphic map into a finite-dimensional space is analytic on an
open set of the model space.
Source: `contMDiffOn_iff_contDiffOn`, `contDiffOn_omega_iff_analyticOn`. -/
theorem analyticOnNhd_functional_of_isHolomorphicOn {σ : E → V} {W : Set E} (hW : IsOpen W)
    (hσ : d1_IsHolomorphicOn E σ W) (ℓ : V →ₗ[ℂ] ℂ) :
    AnalyticOnNhd ℂ (fun t ↦ ℓ (σ t)) W := by
  have h1 : AnalyticOnNhd ℂ (d1_coord V ∘ σ) W :=
    hW.analyticOn_iff_analyticOnNhd.mp
      ((contDiffOn_omega_iff_analyticOn hW.uniqueDiffOn).mp (contMDiffOn_iff_contDiffOn.mp hσ))
  let L : (Fin (Module.finrank ℂ V) → ℂ) →L[ℂ] ℂ :=
    LinearMap.toContinuousLinearMap (ℓ ∘ₗ (d1_coord V).symm.toLinearMap)
  intro t ht
  have h2 : AnalyticAt ℂ (L ∘ (d1_coord V ∘ σ)) t := (L.analyticAt _).comp (h1 t ht)
  refine h2.congr (Filter.Eventually.of_forall fun s ↦ ?_)
  simp [L]

set_option maxHeartbeats 400000 in
/-- **FM-3(b).** If the image of the balanced graph planes `weil_period_F r (Z t)` along a fixed
injective linear map is a holomorphic family on `U`, then every entry of `Z` is analytic on `U`.
Source: Griffiths--Harris, *Principles of Algebraic Geometry*, ch. 1, §5 (affine charts of the
Grassmannian; citation not checked against the text); `boundary_matrix_inverse_analytic`. -/
theorem graphCoord_analyticOnNhd_of_holomorphicFamily (r : Fin n ⊕ Fin n → ℝ)
    (hr : ∀ i, r i ≠ 0) (φ : (ℂ ⊗[ℤ] weil_period_Lattice (Fin n ⊕ Fin n)) →ₗ[ℂ] V)
    (hφ : Function.Injective φ) (Z : E → Matrix (Fin n) (Fin n) ℂ) (U : Set E)
    (hhol : d1_IsHolomorphicFamilyOn E (fun t ↦ (weil_period_F r (Z t)).map φ) U)
    (j i : Fin n) :
    AnalyticOnNhd ℂ (fun t ↦ Z t j i) U := by
  intro t₁ ht₁
  obtain ⟨W, hWo, ht₁W, -, m, σ, hσ, hspan⟩ := hhol t₁ ht₁
  obtain ⟨ψ, hψ⟩ := φ.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hφ)
  have hψφ : ∀ x, ψ (φ x) = x := fun x ↦ by
    simpa using LinearMap.congr_fun hψ x
  -- the number of frame vectors is the rank of the graph
  have hcard : Fintype.card (Fin m) = Fintype.card (Fin n ⊕ Fin n) := by
    obtain ⟨hli, hsp⟩ := hspan t₁ ht₁W
    rw [← finrank_span_eq_card hli, hsp,
      ← LinearEquiv.finrank_eq (Submodule.equivMapOfInjective φ hφ _), weil_period_F,
      finrank_span_eq_card (weil_period_frame_independent r hr (Z t₁))]
  let e : Fin m ≃ (Fin n ⊕ Fin n) := Fintype.equivOfCardEq hcard
  let h : V →ₗ[ℂ] (Fin n ⊕ Fin n → ℂ) := graphHead n ∘ₗ ψ
  let τ : V →ₗ[ℂ] ℂ := weil_period_spectral (-1) (Sum.inr j) ∘ₗ ψ
  let A : E → Matrix (Fin m) (Fin m) ℂ := fun t ↦ Matrix.of fun k l ↦ h (σ l t) (e k)
  -- `h` is injective on the planes
  have hinj : ∀ t ∈ W, ∀ v ∈ (weil_period_F r (Z t)).map φ, h v = 0 → v = 0 := by
    intro t _ v hv hv0
    obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hv
    have : graphHead n x = 0 := by
      have := hv0
      simp only [h, LinearMap.comp_apply, hψφ] at this
      exact this
    rw [graphHead_injOn r hr (Z t) hx this, map_zero]
  have hmulVec : ∀ t c, A t *ᵥ c = fun k ↦ h (∑ l, c l • σ l t) (e k) := by
    intro t c
    funext k
    simp only [Matrix.mulVec, dotProduct, A, Matrix.of_apply, map_sum, map_smul,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
  have hmem : ∀ t ∈ W, ∀ c : Fin m → ℂ,
      ∑ l, c l • σ l t ∈ (weil_period_F r (Z t)).map φ := by
    intro t ht c
    have hsp : Submodule.span ℂ (Set.range fun l ↦ σ l t) = (weil_period_F r (Z t)).map φ :=
      (hspan t ht).2
    rw [← hsp]
    exact Submodule.sum_mem _ fun l _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
  have hunit : ∀ t ∈ W, IsUnit (A t) := by
    intro t ht
    rw [← Matrix.mulVec_injective_iff_isUnit]
    intro c c' hcc
    have hsub : A t *ᵥ (c - c') = 0 := by rw [Matrix.mulVec_sub, hcc, sub_self]
    rw [hmulVec] at hsub
    have h0 : h (∑ l, (c - c') l • σ l t) = 0 := by
      funext b
      have := congrFun hsub (e.symm b)
      simpa only [Equiv.apply_symm_apply, Pi.zero_apply] using this
    have hv := hinj t ht _ (hmem t ht (c - c')) h0
    have hz := Fintype.linearIndependent_iff.mp (hspan t ht).1 (c - c') hv
    funext l
    have hl := hz l
    rw [Pi.sub_apply, sub_eq_zero] at hl
    exact hl
  have hdet : ∀ t ∈ W, (A t).det ≠ 0 := fun t ht ↦
    ((Matrix.isUnit_iff_isUnit_det _).mp (hunit t ht)).ne_zero
  let y : Fin m → ℂ := fun k ↦
    (Pi.single (Sum.inl i) (2 * (r (Sum.inl i) : ℂ)) : Fin n ⊕ Fin n → ℂ) (e k)
  -- the formula for the entry on `W`
  have hformula : ∀ t ∈ W, Z t j i = (2 * (r (Sum.inr j) : ℂ))⁻¹ *
      ∑ l, (∑ k, (A t)⁻¹ l k * y k) * τ (σ l t) := by
    intro t ht
    let c : Fin m → ℂ := (A t)⁻¹ *ᵥ y
    have hAc : A t *ᵥ c = y := by
      simp only [c, Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (hunit t ht)),
        Matrix.one_mulVec]
    have hw : φ (weil_period_frame r (Z t) (Sum.inl i)) ∈ (weil_period_F r (Z t)).map φ :=
      Submodule.mem_map_of_mem (Submodule.subset_span ⟨Sum.inl i, rfl⟩)
    have hhead : h (∑ l, c l • σ l t) = h (φ (weil_period_frame r (Z t) (Sum.inl i))) := by
      funext b
      have hb := congrFun hAc (e.symm b)
      rw [hmulVec] at hb
      simp only [Equiv.apply_symm_apply, y] at hb
      rw [hb]
      simp only [h, LinearMap.comp_apply, hψφ, graphHead_frame]
    have heq : ∑ l, c l • σ l t = φ (weil_period_frame r (Z t) (Sum.inl i)) := by
      have hd := hinj t ht _ (Submodule.sub_mem _ (hmem t ht c) hw)
        (by rw [map_sub, hhead, sub_self])
      exact sub_eq_zero.mp hd
    have hτ := congrArg τ heq
    simp only [τ, LinearMap.comp_apply, hψφ, weil_period_spectral_frame_trailing, Sum.elim_inl,
      map_sum, map_smul, smul_eq_mul] at hτ
    have hne : (2 * (r (Sum.inr j) : ℂ)) ≠ 0 :=
      mul_ne_zero (by norm_num) (by exact_mod_cast hr _)
    rw [eq_inv_mul_iff_mul_eq₀ hne, ← hτ]
    simp only [c, Matrix.mulVec, dotProduct, τ, LinearMap.comp_apply]
  -- analyticity of the formula on `W`
  have hAan : ∀ k l, AnalyticOnNhd ℂ (fun t ↦ A t k l) W := fun k l ↦
    analyticOnNhd_functional_of_isHolomorphicOn hWo (hσ l) (LinearMap.proj (e k) ∘ₗ h)
  have hτan : ∀ l, AnalyticOnNhd ℂ (fun t ↦ τ (σ l t)) W := fun l ↦
    analyticOnNhd_functional_of_isHolomorphicOn hWo (hσ l) τ
  have hinv : ∀ l k, AnalyticOnNhd ℂ (fun t ↦ (A t)⁻¹ l k) W := fun l k ↦
    boundary_matrix_inverse_analytic A W hAan hdet l k
  have han : AnalyticOnNhd ℂ (fun t ↦ (2 * (r (Sum.inr j) : ℂ))⁻¹ *
      ∑ l, (∑ k, (A t)⁻¹ l k * y k) * τ (σ l t)) W := by
    refine analyticOnNhd_const.mul (Finset.analyticOnNhd_fun_sum _ fun l _ ↦ ?_)
    exact (Finset.analyticOnNhd_fun_sum _ fun k _ ↦ (hinv l k).mul analyticOnNhd_const).mul
      (hτan l)
  exact (han t₁ ht₁W).congr (Filter.eventuallyEq_of_mem (hWo.mem_nhds ht₁W)
    fun t ht ↦ (hformula t ht).symm)

end Graph

/-! ### The actual slit datum and the rescaling -/

set_option hygiene false in
local notation "D" => MarkedPhiPoweredTransportSplit.rootData G34ActualPins.slitComparison.data
set_option hygiene false in
local notation "ref" =>
  boundaryAnchor (MarkedPhiPoweredTransportSplit.rootData G34ActualPins.slitComparison.data)
set_option quotPrecheck false in
local notation "L" => (D).variation.L

local notation "Base" => (Fin 17 → ℂ)
local notation "Win" => (marked_smoothing_domain retainedSmoothingW)
local notation "SlitPatch" => (marked_smoothing_domain retainedSmoothingW : Set Base)

open scoped Classical in
/-- The rescaled point `t / r` of a point of the base, as a point of the punctured polydisc where
it lies there (the reference otherwise).
Source: `G34RetainedMarkNonchoice.unitBase`. -/
def unitBaseOf (t : Base) : boundary_punctured 17 :=
  if h : (fun j ↦ t j / ((D).radius : ℂ)) ∈ boundary_punctured 17 then ⟨_, h⟩ else ref

/-- On the unit part, `unitBaseOf` is the rescaled point `unitBase`.
Source: `unitBaseOf` (`dif_pos`). -/
theorem unitBaseOf_eq {t : Win} (hu : UnitPart G34ActualPins.slitComparison t) :
    unitBaseOf t.val = unitBase hu :=
  dif_pos hu

example {t : Win} (hu : UnitPart G34ActualPins.slitComparison t) :
    (unitBaseOf t.val).val = fun j ↦ t.val j / ((D).radius : ℂ) := by
  rw [unitBaseOf_eq hu]
  rfl

/-- The domain `SlitPatch ∩ g34UnitGerm` is open.
Source: `marked_smoothing_domain`, `g34UnitGerm`. -/
theorem slitPatch_inter_unitGerm_isOpen :
    IsOpen (SlitPatch ∩ (g34UnitGerm : Set Base)) :=
  (marked_smoothing_domain retainedSmoothingW).isOpen.inter g34UnitGerm.isOpen

/-- A point of `SlitPatch ∩ g34UnitGerm` lies in the unit part.
Source: `G34RetainedMarkNonchoice.unitPart_of_unitGerm`. -/
theorem unitPart_of_mem {t : Base} (ht : t ∈ SlitPatch ∩ (g34UnitGerm : Set Base)) :
    UnitPart G34ActualPins.slitComparison (⟨t, ht.1⟩ : Win) :=
  unitPart_of_unitGerm ht.2

set_option maxHeartbeats 400000 in
/-- The rescaling `unitBaseOf` is holomorphic on `SlitPatch ∩ g34UnitGerm`.
Source: `ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff`; the map `t ↦ t / r` is linear. -/
theorem unitBaseOf_contMDiffOn :
    ContMDiffOn 𝓘(ℂ, Base) 𝓘(ℂ, Base) ω unitBaseOf (SlitPatch ∩ (g34UnitGerm : Set Base)) := by
  intro t ht
  apply ContMDiffAt.contMDiffWithinAt
  have hlin : ContDiff ℂ ω (fun s : Base ↦ fun j ↦ s j / ((D).radius : ℂ)) := by
    exact contDiff_pi.2 fun j ↦ (contDiff_apply ℂ (fun _ : Fin 17 ↦ ℂ) j).div_const _
  have heq : (Subtype.val ∘ unitBaseOf) =ᶠ[𝓝 t] (fun s : Base ↦ fun j ↦ s j / ((D).radius : ℂ)) :=
    Filter.eventuallyEq_of_mem (slitPatch_inter_unitGerm_isOpen.mem_nhds ht) fun s hs ↦ by
      exact congrArg Subtype.val (unitBaseOf_eq (t := ⟨s, hs.1⟩) (unitPart_of_mem hs))
  have h : ContMDiffAt 𝓘(ℂ, Base) 𝓘(ℂ, Base) ω (Subtype.val ∘ unitBaseOf) t :=
    hlin.contMDiff.contMDiffAt.congr_of_eventuallyEq heq
  exact (ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff
    (U := boundary_punctured 17) unitBaseOf _ _).mp h

/-- The rescaling maps `SlitPatch ∩ g34UnitGerm` into the positive region.
Source: `G34PositivePart.unitBase_mem_posPart`. -/
theorem unitBaseOf_mapsTo :
    MapsTo unitBaseOf (SlitPatch ∩ (g34UnitGerm : Set Base)) posPart := by
  intro t ht
  have h := unitBaseOf_eq (t := ⟨t, ht.1⟩) (unitPart_of_mem ht)
  show unitBaseOf t ∈ posPart
  rw [show unitBaseOf t = unitBase (unitPart_of_mem ht) from h]
  exact unitBase_mem_posPart (unitPart_of_mem ht)

/-- The marking of the joint appendix pin, base-changed to `ℂ`, is injective.
Source: `LinearEquiv.baseChange`. -/
theorem marking_baseChange_injective :
    Function.Injective
      (G34ActualJointMark.jointAppendixCells.marking.toLinearMap.baseChange ℂ) := by
  have he : G34ActualJointMark.jointAppendixCells.marking.toLinearMap.baseChange ℂ =
      (G34ActualJointMark.jointAppendixCells.marking.baseChange ℚ ℂ _ _).toLinearMap := rfl
  rw [he]
  exact (G34ActualJointMark.jointAppendixCells.marking.baseChange ℚ ℂ _ _).injective

/-! ### FM-3(a): the flat plane is holomorphic -/

set_option maxHeartbeats 400000 in
/-- **FM-3(a).** The flat plane `t ↦ (p.marking ⊗ ℂ) (d1_periodMap D.variation posPart _ ref (t / r) 1)`
is a holomorphic family of subspaces on `SlitPatch ∩ g34UnitGerm`. Source: Griffiths, *Periods of
integrals on algebraic manifolds I*, Amer. J. Math. 90 (1968), §1 (`d1_periodMap_holomorphic`; citation
not checked against the text); `boundary_holomorphicFamily_comp`. -/
theorem flatPlane_holomorphic :
    d1_IsHolomorphicFamilyOn Base
      (fun t : Base ↦ (d1_periodMap (D).variation posPart posPart_isSimplyConnected refPos
        (unitBaseOf t) 1).map
          (G34ActualJointMark.jointAppendixCells.marking.toLinearMap.baseChange ℂ))
      (SlitPatch ∩ (g34UnitGerm : Set Base)) := by
  have h1 := d1_periodMap_holomorphic (D).variation posPart posPart_isSimplyConnected
    posPart_isOpen refPos 1
  have h2 := boundary_holomorphicFamily_comp _ _ h1 unitBaseOf _ slitPatch_inter_unitGerm_isOpen
    unitBaseOf_contMDiffOn unitBaseOf_mapsTo
  exact holomorphicFamily_map h2 _ marking_baseChange_injective

/-! ### FM-3(c): the binder `han` -/

set_option maxHeartbeats 400000 in
/-- On the unit part, `d1_periodMap` at the rescaled point is the flat transport of `F¹` from it.
Source: `d1_periodMap` (branch `b ∈ posPart`), `unitBaseOf_eq`. -/
theorem periodMap_unitBaseOf {t : Win} (hu : UnitPart G34ActualPins.slitComparison t) :
    d1_periodMap (D).variation posPart posPart_isSimplyConnected refPos (unitBaseOf t.val) 1 =
      ((D).variation.F 1 (unitBase hu)).map
        ((L).flatTransport posPart posPart_isSimplyConnected (unitBasePos hu) refPos).toLinearMap := by
  rw [unitBaseOf_eq hu]
  exact dif_pos (unitBase_mem_posPart hu)

/-- The model-side map of the FM-2b plane formula is injective.
Source: `LinearEquiv.baseChange`, `weil_period_homologyEquiv`. -/
theorem modelSide_injective {c : ℚ} (hc : c ≠ 0) :
    Function.Injective
      (((modelCoords G34ActualPins.retainedSeed).trans
          ((cellsSimilitudeEquiv (ratCast_ne_zero' hc)).restrictScalars ℚ).symm).toLinearMap.baseChange
            ℂ ∘ₗ
        (weil_period_homologyEquiv 3 1 (by norm_num) G34ActualPins.retainedSeed).toLinearMap) := by
  let μ := (modelCoords G34ActualPins.retainedSeed).trans
    ((cellsSimilitudeEquiv (ratCast_ne_zero' hc)).restrictScalars ℚ).symm
  have he : μ.toLinearMap.baseChange ℂ = (μ.baseChange ℚ ℂ _ _).toLinearMap := rfl
  have hbc : Function.Injective (μ.toLinearMap.baseChange ℂ) := by
    rw [he]
    exact (μ.baseChange ℚ ℂ _ _).injective
  exact hbc.comp (weil_period_homologyEquiv 3 1 (by norm_num) G34ActualPins.retainedSeed).injective

/-- A coordinate of a point of `ℂ^{16}` is an entry of its `4 × 4` matrix.
Source: `wtr_toMat`. -/
theorem coord_eq_wtr_toMat (z : Fin (4 ^ 2) → ℂ) (k : Fin (4 ^ 2)) :
    z k = wtr_toMat 4 z (finProdFinEquiv.symm (Fin.cast (sq 4) k)).1
      (finProdFinEquiv.symm (Fin.cast (sq 4) k)).2 := by
  simp only [wtr_toMat, Matrix.of_apply, Prod.mk.eta, Equiv.apply_symm_apply,
    Fin.cast_cast, Fin.cast_eq_self]

set_option maxHeartbeats 400000 in
/-- **FM-3(c).** The scale-`c` joint period is analytic on `SlitPatch ∩ g34UnitGerm`: the binder
`han` of `g34_actual_theoremA_of_premises` at `period := jointPeriodScaled hc hcells` and
`germ := g34UnitGerm`. Source: G34 v1.5 (`weil-qsqrt3-v1.5.tex`), §6, proof of Theorem
`thm:transfer`, TeX l.369 (the period map is holomorphic, being built from one marking transported
over a simply connected polydisc; checked against source); `flatPlane_holomorphic`,
`graphCoord_analyticOnNhd_of_holomorphicFamily`, `jointPeriodScaled_plane_unit` (FM-2b). -/
theorem jointPeriodScaled_analytic {c : ℚ} (hc : c ≠ 0)
    (hcells : CellsReadsSlitForm G34ActualJointMark.jointAppendixCells c) :
    AnalyticOnNhd ℂ (jointPeriodScaled hc hcells) (SlitPatch ∩ (g34UnitGerm : Set Base)) := by
  have hhol : d1_IsHolomorphicFamilyOn Base
      (fun t ↦ (weil_period_F (weil_period_normalization 3 1)
        (wtr_toMat 4 (jointPeriodScaled hc hcells t))).map
          (((modelCoords G34ActualPins.retainedSeed).trans
            ((cellsSimilitudeEquiv (ratCast_ne_zero' hc)).restrictScalars ℚ).symm).toLinearMap.baseChange
              ℂ ∘ₗ
            (weil_period_homologyEquiv 3 1 (by norm_num) G34ActualPins.retainedSeed).toLinearMap))
      (SlitPatch ∩ (g34UnitGerm : Set Base)) := by
    refine holomorphicFamily_congr flatPlane_holomorphic fun t ht ↦ ?_
    have hu := unitPart_of_mem ht
    have hplane := jointPeriodScaled_plane_unit hc hcells hu
    have hpm := periodMap_unitBaseOf hu
    exact (congrArg (fun X ↦ X.map
      (G34ActualJointMark.jointAppendixCells.marking.toLinearMap.baseChange ℂ)) hpm).trans
        hplane.symm
  have hZ := graphCoord_analyticOnNhd_of_holomorphicFamily (weil_period_normalization 3 1)
    (weil_period_normalization_ne 3 1 (by norm_num)) _ (modelSide_injective hc)
    (fun t ↦ wtr_toMat 4 (jointPeriodScaled hc hcells t)) _ hhol
  intro t ht
  refine AnalyticAt.pi (f := fun k s ↦ jointPeriodScaled hc hcells s k) fun k ↦ ?_
  have hk := hZ (finProdFinEquiv.symm (Fin.cast (sq 4) k)).1
    (finProdFinEquiv.symm (Fin.cast (sq 4) k)).2 t ht
  refine hk.congr (Filter.Eventually.of_forall fun s ↦ ?_)
  exact (coord_eq_wtr_toMat (jointPeriodScaled hc hcells s) k).symm

#print axioms holomorphicFamily_congr
#print axioms holomorphicFamily_map
#print axioms graphHead_frame
#print axioms graphHead_injOn
#print axioms analyticOnNhd_functional_of_isHolomorphicOn
#print axioms graphCoord_analyticOnNhd_of_holomorphicFamily
#print axioms unitBaseOf_eq
#print axioms slitPatch_inter_unitGerm_isOpen
#print axioms unitPart_of_mem
#print axioms unitBaseOf_contMDiffOn
#print axioms unitBaseOf_mapsTo
#print axioms marking_baseChange_injective
#print axioms flatPlane_holomorphic
#print axioms periodMap_unitBaseOf
#print axioms modelSide_injective
#print axioms coord_eq_wtr_toMat
#print axioms jointPeriodScaled_analytic

end HodgeLean.Foundations.Program.G34Native.G34JointPeriodAnalytic
