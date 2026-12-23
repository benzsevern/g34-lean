module

public import HodgeLean.Foundations.Program.PeriodMultiplicationVariationProofsPart1

@[expose] public section

noncomputable section
open Set Filter Topology Manifold Metric
open scoped TensorProduct ContDiff
namespace HodgeLean.Foundations.Program
attribute [local instance] Classical.propDecidable
attribute [local instance] rf8_SharedFamily.topC rf8_SharedFamily.chartC
  rf8_SharedFamily.manC rf8_SharedFamily.t2C rf8_SharedFamily.compactC
  rf8_SharedFamily.connectedC rf8_SharedFamily.actionC rf8_SharedFamily.totalChart
  rf8_SharedFamily.totalMan rf8_SharedFamily.fibreChart rf8_SharedFamily.fibreMan
  rf8_SharedFamily.fibreT2 rf8_SharedFamily.fibreCompact rf8_SharedFamily.fibreConnected
  rf8_SharedFamily.fibreFaithful

attribute [local instance] b3Forms_isManifold_real

/-- Pull a scalar coordinate derivative back to the real tangent space. -/
theorem b66m_cochain_real_derivative (R : rf8_SharedFamily)
    (t : b6t_polydisc mr_base) (u : b66k_Cochain R) (a b : b66k_Index R)
    (p : rf8_fibre R.C t) (ha : p.val ∈ (R.atlas.A a).source)
    (d : ℂ)
    (hd : HasDerivAt (fun z => u a b ((R.atlas.A a).symm (t.val, z)).2)
      d (b66m_sc_slice R t a p)) (w : ℂ) :
    (show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ)
      (fun y : rf8_fibre R.C t => u a b y.val.2) p) w =
        d * b66m_sc_sliceD R t a p w := by
  let f : ℂ → ℂ := fun z => u a b ((R.atlas.A a).symm (t.val, z)).2
  have heq : (fun y : rf8_fibre R.C t => u a b y.val.2) =ᶠ[𝓝 p]
      f ∘ b66m_sc_slice R t a := by
    filter_upwards [(b66m_sc_open_source R t a).mem_nhds ha] with y hy
    exact congrArg (u a b) (b66m_sc_inv_slice R t a y hy).symm
  have hs := (b66m_sc_slice_contMDiffAt R t a p ha).mdifferentiableAt (by simp)
  have hD := (HasMFDerivAt.comp (g := f) (f := b66m_sc_slice R t a) p
    hd.hasFDerivAt.hasMFDerivAt hs.hasMFDerivAt).congr_of_eventuallyEq_abuse heq
  refine ((b3A_mdifferentiableAt_real hD.mdifferentiableAt).2 w).trans ?_
  rw [hD.mfderiv]
  change b66m_sc_sliceD R t a p w • d = d * b66m_sc_sliceD R t a p w
  exact mul_comm (b66m_sc_sliceD R t a p w) d

/-- The derivative of a relative coefficient, read as a local tangent form. -/
def b66m_parameterLocalForm (R : rf8_SharedFamily) (t : b6t_polydisc mr_base)
    {U : Set (Fin 10 → ℂ)}
    (θ : b63e_relForm mr_base R.C (b6t_polydisc mr_base) (Subset.refl _) U)
    (h : Fin 10 → ℂ) (a : b66k_Index R) :
    TangentBundle 𝓘(ℂ, ℂ) (rf8_fibre R.C t) → ℂ := fun p =>
  fderiv ℂ (b66m_relCoef R θ a) (t.val, b66m_sc_slice R t a p.1) (h, 0) *
    b66m_sc_sliceD R t a p.1 p.2

/-- The actual parameter local forms differ by the differential of contraction. -/
theorem b66m_parameterLocalForm_overlap (R : rf8_SharedFamily)
    (t : b6t_polydisc mr_base) {U : Set (Fin 10 → ℂ)} (hU : IsOpen U) (ht : t.val ∈ U)
    (θ : b63e_relForm mr_base R.C (b6t_polydisc mr_base) (Subset.refl _) U)
    (q : b66g_Coeff R)
    (hq : ∀ a (p : rf8_fibre R.C t), p.val ∈ (R.atlas.A a).source → ∀ w : ℂ,
      θ.val t ⟨p, w⟩ = q a p.val.2 * b66m_sc_sliceD R t a p w)
    (h : Fin 10 → ℂ) (a b : b66k_Index R) (p : rf8_fibre R.C t)
    (ha : p.val ∈ (R.atlas.A a).source) (hb : p.val ∈ (R.atlas.A b).source)
    (w : ℂ) :
    b66m_parameterLocalForm R t θ h a ⟨p, w⟩ -
      b66m_parameterLocalForm R t θ h b ⟨p, w⟩ =
    (show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ)
      (fun y : rf8_fibre R.C t =>
        b66g_contract R q (b66k_cocycle R t h) a b y.val.2) p) w := by
  have hz : b66m_sc_slice R t a p ∈ b66k_refinementDomain R t 1 a b := by
    refine ⟨b66m_sc_slice_domain R t a p ha, ?_⟩
    rw [b66m_sc_inv_slice R t a p ha, one_smul, ← b66m_sc_fibre_val R t p]
    exact hb
  have hd := (b66m_relCoef_derivative_overlap R hU ht θ q hq h).2 a b _ hz
  rw [b66m_cochain_real_derivative R t _ a b p ha _ hd w]
  have hsb : b66k_transition R a b (t.val, b66m_sc_slice R t a p) =
      b66m_sc_slice R t b p := by
    change (R.atlas.A b ((R.atlas.A a).symm
      (t.val, (R.atlas.A a p.val).2))).2 = _
    rw [← b66m_sc_slice_value R t a p ha, (R.atlas.A a).left_inv ha]
    rfl
  have hv : fderiv ℂ (b66k_transition R a b)
      (t.val, b66m_sc_slice R t a p) (0, 1) = b66k_vertical R t a b p.val.2 := by
    unfold b66k_vertical
    rw [← b66m_sc_fibre_val R t p, b66m_sc_slice_value R t a p ha]
    rfl
  simp only [b66m_parameterLocalForm]
  rw [hsb, hv, b66m_rs_slice_change R t a b p ha hb w]
  ring

/-- The corrected parameter form has its displayed expression in every retained chart. -/
theorem b66m_correctedParameterForm_local (R : rf8_SharedFamily)
    (t : b6t_polydisc mr_base) {U : Set (Fin 10 → ℂ)} (hU : IsOpen U) (ht : t.val ∈ U)
    (θ : b63e_relForm mr_base R.C (b6t_polydisc mr_base) (Subset.refl _) U)
    (q : b66g_Coeff R) (hqf : q ∈ b66g_forms R t 1)
    (hq : ∀ a (p : rf8_fibre R.C t), p.val ∈ (R.atlas.A a).source → ∀ w : ℂ,
      θ.val t ⟨p, w⟩ = q a p.val.2 * b66m_sc_sliceD R t a p w)
    (h : Fin 10 → ℂ)
    (ρ : SmoothPartitionOfUnity (b66k_Index R) 𝓘(ℝ, ℂ) (rf8_fibre R.C t) univ)
    (hρ : ρ.IsSubordinate fun a => {p | p.val ∈ (R.atlas.A a).source})
    (a : b66k_Index R) (p : rf8_fibre R.C t)
    (ha : p.val ∈ (R.atlas.A a).source) (w : ℂ) :
    b66m_correctedLocalForm R t ρ (b66g_contract R q (b66k_cocycle R t h))
      (b66m_parameterLocalForm R t θ h) ⟨p, w⟩ =
    b66m_parameterLocalForm R t θ h a ⟨p, w⟩ -
      (show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ)
        (b66m_sc_tau R t ρ (b66g_contract R q (b66k_cocycle R t h)) a) p) w := by
  apply b66m_correctedLocalForm_local R t ρ hρ _
    (b66m_rs_contract_mem R t hqf (b66k_cocycle_mem R t h))
    (b66m_parameterLocalForm R t θ h)
    (b66m_parameterLocalForm_overlap R t hU ht θ q hq h) a p ha w


/-- The antilinear component of the actual corrected parameter form. -/
theorem b66m_correctedParameterForm_antilinear (R : rf8_SharedFamily)
    (t : b6t_polydisc mr_base) {U : Set (Fin 10 → ℂ)}
    (θ : b63e_relForm mr_base R.C (b6t_polydisc mr_base) (Subset.refl _) U)
    (q : b66g_Coeff R) (h : Fin 10 → ℂ)
    (ρ : SmoothPartitionOfUnity (b66k_Index R) 𝓘(ℝ, ℂ) (rf8_fibre R.C t) univ)
    (p : rf8_fibre R.C t) (w : ℂ) :
    (b66m_correctedLocalForm R t ρ (b66g_contract R q (b66k_cocycle R t h))
        (b66m_parameterLocalForm R t θ h) ⟨p, w⟩ + Complex.I *
      b66m_correctedLocalForm R t ρ (b66g_contract R q (b66k_cocycle R t h))
        (b66m_parameterLocalForm R t θ h) ⟨p, Complex.I • w⟩) / 2 =
      -b66m_sc_gamma R t ρ (b66g_contract R q (b66k_cocycle R t h)) ⟨p, w⟩ := by
  apply b66m_correctedLocalForm_antilinear
  intro a y v
  simp only [b66m_parameterLocalForm, smul_eq_mul]
  rw [b66m_rs_clm_apply (b66m_sc_sliceD R t a y) (Complex.I * v),
    b66m_rs_clm_apply (b66m_sc_sliceD R t a y) v]
  ring

/-- Potential endpoint differences along a retained polygon give its scalar cocycle terms. -/
theorem b66m_polygon_potential_endpoints (R : rf8_SharedFamily)
    (t : b6t_polydisc mr_base)
    (ρ : SmoothPartitionOfUnity (b66k_Index R) 𝓘(ℝ, ℂ) (rf8_fibre R.C t) univ)
    (hρ : ρ.IsSubordinate fun a => {p | p.val ∈ (R.atlas.A a).source})
    (u : b66k_Cochain R) (hu : u ∈ b66g_scalarCycles R t)
    {c : ℝ → R.C} (K : b63e_Cover mr_base R.C t.val (fun τ => (t, c τ)))
    (a : ℤ → b66k_Index R) (hφ : ∀ k, K.φ k = R.atlas.A (a k))
    (ha : ∀ k, a (k + K.N) = a k) :
    (∑ k ∈ Finset.range K.N,
      (b66m_sc_tau R t ρ u (a k)
        (b66m_sc_pt R t (K.v (k + 1) t.val).2) -
      b66m_sc_tau R t ρ u (a k)
        (b66m_sc_pt R t (K.v k t.val).2))) =
      -∑ k ∈ Finset.range K.N,
        u (a (k + 1)) (a k) (K.v (k + 1) t.val).2 := by
  let p : ℤ → rf8_fibre R.C t := fun k => b66m_sc_pt R t (K.v k t.val).2
  have hp : ∀ k, (p k).val = K.v k t.val := by
    intro k
    apply Prod.ext
    · rw [K.v_u₀]
      rfl
    · rfl
  let F : ℕ → ℂ := fun k => b66m_sc_tau R t ρ u (a k) (p k)
  have hperiod : F K.N = F 0 := by
    have haN : a (K.N : ℤ) = a 0 := by simpa using ha 0
    have hpN : p (K.N : ℤ) = p 0 := by
      apply Subtype.ext
      rw [hp, hp]
      simpa using K.v_add 0 t.val
    simp only [F, haN, hpN, Nat.cast_zero]
  have hterm : ∀ k : ℕ,
      b66m_sc_tau R t ρ u (a k) (p (k + 1)) -
        b66m_sc_tau R t ρ u (a k) (p k) =
      -u (a (k + 1)) (a k) (K.v (k + 1) t.val).2 + (F (k + 1) - F k) := by
    intro k
    have hpa : (p (k + 1)).val ∈ (R.atlas.A (a k)).source := by
      rw [hp, ← hφ k]
      exact (K.cond_u₀ k).2.1
    have hpb : (p (k + 1)).val ∈ (R.atlas.A (a (k + 1))).source := by
      rw [hp, ← hφ (k + 1)]
      exact (K.φ (k + 1)).map_target (K.ball_sub (k + 1) (K.cond_u₀ (k + 1)).1)
    have he := b66m_sc_tau_sub R t ρ hρ hu (a (k + 1)) (a k)
      (p (k + 1)) hpb hpa
    change _ - _ = u (a (k + 1)) (a k) (K.v (k + 1) t.val).2 at he
    simp only [F, Nat.cast_add, Nat.cast_one]
    linear_combination -he
  change (∑ k ∈ Finset.range K.N,
    (b66m_sc_tau R t ρ u (a k) (p (k + 1)) -
      b66m_sc_tau R t ρ u (a k) (p k))) = _
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, Finset.sum_neg_distrib,
    Finset.sum_range_sub F, hperiod, sub_self, add_zero]

/-- The real differential of a smooth local function is smooth on the tangent bundle. -/
theorem b66m_realDifferential_smooth (R : rf8_SharedFamily)
    (t : b6t_polydisc mr_base) (f : rf8_fibre R.C t → ℂ)
    (S : Set (rf8_fibre R.C t)) (hS : IsOpen S)
    (hf : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f S)
    (p : TangentBundle 𝓘(ℂ, ℂ) (rf8_fibre R.C t)) (hp : p.1 ∈ S) :
    ContMDiffAt 𝓘(ℝ, ℂ).tangent 𝓘(ℝ, ℂ) ∞
      (fun q : TangentBundle 𝓘(ℂ, ℂ) (rf8_fibre R.C t) =>
        (show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f q.1) q.2) p := by
  have ho : IsOpen ((Bundle.TotalSpace.proj :
      TangentBundle 𝓘(ℝ, ℂ) (rf8_fibre R.C t) → rf8_fibre R.C t) ⁻¹' S) :=
    hS.preimage (FiberBundle.continuous_proj ℂ (TangentSpace 𝓘(ℝ, ℂ)))
  have hd := hf.contMDiffOn_tangentMapWithin (m := ∞) (by simp) hS.uniqueMDiffOn
  let pr : TangentBundle 𝓘(ℝ, ℂ) (rf8_fibre R.C t) := ⟨p.1, p.2⟩
  have hm := hd.contMDiffAt (x := pr) (ho.mem_nhds hp)
  have hs := (contMDiff_snd_tangentBundle_modelSpace ℂ 𝓘(ℝ, ℂ)
    (n := ∞)).contMDiffAt.comp pr hm
  have hr := RiemannRochAna_realTangent (E := ℂ) (C := rf8_fibre R.C t)
  apply (hs.comp p (hr p)).congr_of_eventuallyEq
  filter_upwards [((hr p).continuousAt).preimage_mem_nhds (ho.mem_nhds hp)] with q hq
  change (show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f q.1) q.2 =
    (show ℂ →L[ℝ] ℂ from mfderivWithin 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f S q.1) q.2
  rw [mfderivWithin_of_mem_nhds (hS.mem_nhds hq)]

/-- Smoothness of a tangent form written in one retained coordinate. -/
theorem b66m_coordinateForm_smooth (R : rf8_SharedFamily)
    (t : b6t_polydisc mr_base) (a : b66k_Index R) (A : ℂ → ℂ)
    (hA : AnalyticOnNhd ℂ A (b66k_domain R t a))
    (p : TangentBundle 𝓘(ℂ, ℂ) (rf8_fibre R.C t))
    (hp : p.1.val ∈ (R.atlas.A a).source) :
    ContMDiffAt 𝓘(ℝ, ℂ).tangent 𝓘(ℝ, ℂ) ∞
      (fun q : TangentBundle 𝓘(ℂ, ℂ) (rf8_fibre R.C t) =>
        A (b66m_sc_slice R t a q.1) * b66m_sc_sliceD R t a q.1 q.2) p := by
  let S : Set (rf8_fibre R.C t) := {y | y.val ∈ (R.atlas.A a).source}
  have hS : IsOpen S := b66m_sc_open_source R t a
  have hs : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (b66m_sc_slice R t a) S := by
    intro y hy
    exact (b3A_contMDiffWithinAt_real
      (b66m_sc_slice_contMDiffAt R t a y hy).contMDiffWithinAt).of_le (by simp)
  have hD := b66m_realDifferential_smooth R t (b66m_sc_slice R t a) S hS hs p hp
  have hAc : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞
      (A ∘ b66m_sc_slice R t a) p.1 :=
    (b3A_contMDiffWithinAt_real
      (((hA _ (b66m_sc_slice_domain R t a p.1 hp)).contDiffAt.contMDiffAt).comp
        p.1 (b66m_sc_slice_contMDiffAt R t a p.1 hp)).contMDiffWithinAt).of_le (by simp)
  have hproj : ContMDiffAt 𝓘(ℝ, ℂ).tangent 𝓘(ℝ, ℂ) ∞
      (fun q : TangentBundle 𝓘(ℂ, ℂ) (rf8_fibre R.C t) => q.1) p :=
    RiemannRochAna_projection_smooth (E := ℂ) (C := rf8_fibre R.C t) p
  apply ((hAc.comp p hproj).mul hD).congr_of_eventuallyEq
  have hpn := (FiberBundle.continuous_proj ℂ
    (TangentSpace 𝓘(ℂ, ℂ))).continuousAt (x := p)
  filter_upwards [hpn.preimage_mem_nhds (hS.mem_nhds hp)] with q hq
  have he := (b3A_mdifferentiableAt_real
    ((b66m_sc_slice_contMDiffAt R t a q.1 hq).mdifferentiableAt (by simp))).2 q.2
  exact congrArg (fun v : ℂ => A (b66m_sc_slice R t a q.1) * v) he.symm

/-- The actual parameter local form is smooth on its retained chart. -/
theorem b66m_parameterLocalForm_smooth (R : rf8_SharedFamily)
    (t : b6t_polydisc mr_base) {U : Set (Fin 10 → ℂ)} (hU : IsOpen U) (ht : t.val ∈ U)
    (θ : b63e_relForm mr_base R.C (b6t_polydisc mr_base) (Subset.refl _) U)
    (h : Fin 10 → ℂ) (a : b66k_Index R)
    (p : TangentBundle 𝓘(ℂ, ℂ) (rf8_fibre R.C t))
    (hp : p.1.val ∈ (R.atlas.A a).source) :
    ContMDiffAt 𝓘(ℝ, ℂ).tangent 𝓘(ℝ, ℂ) ∞
      (b66m_parameterLocalForm R t θ h a) p := by
  apply b66m_coordinateForm_smooth R t a
    (fun w => fderiv ℂ (b66m_relCoef R θ a) (t.val, w) (h, 0)) _ p hp
  intro w hw
  have hfd := (b66m_relCoef_analytic R hU θ a).fderiv _
    (show (t.val, w) ∈ (R.atlas.A a).target ∩
      Prod.fst ⁻¹' (b6t_polydisc mr_base ∩ U) from ⟨hw, t.property, ht⟩)
  have hin : AnalyticAt ℂ (fun w : ℂ => ((t.val, w) : (Fin 10 → ℂ) × ℂ)) w :=
    analyticAt_const.prod analyticAt_id
  exact (ContinuousLinearMap.apply ℂ ℂ ((h, 0) : (Fin 10 → ℂ) × ℂ)).analyticAt _
    |>.comp_of_eq (hfd.comp_of_eq hin rfl) rfl

/-- The corrected derivative of an actual relative form is globally real smooth. -/
theorem b66m_correctedParameterForm_smooth (R : rf8_SharedFamily)
    (t : b6t_polydisc mr_base) {U : Set (Fin 10 → ℂ)} (hU : IsOpen U) (ht : t.val ∈ U)
    (θ : b63e_relForm mr_base R.C (b6t_polydisc mr_base) (Subset.refl _) U)
    (q : b66g_Coeff R) (hqf : q ∈ b66g_forms R t 1)
    (hq : ∀ a (p : rf8_fibre R.C t), p.val ∈ (R.atlas.A a).source → ∀ w : ℂ,
      θ.val t ⟨p, w⟩ = q a p.val.2 * b66m_sc_sliceD R t a p w)
    (h : Fin 10 → ℂ)
    (ρ : SmoothPartitionOfUnity (b66k_Index R) 𝓘(ℝ, ℂ) (rf8_fibre R.C t) univ)
    (hρ : ρ.IsSubordinate fun a => {p | p.val ∈ (R.atlas.A a).source}) :
    ContMDiff 𝓘(ℝ, ℂ).tangent 𝓘(ℝ, ℂ) ∞
      (b66m_correctedLocalForm R t ρ (b66g_contract R q (b66k_cocycle R t h))
        (b66m_parameterLocalForm R t θ h)) := by
  intro p
  let a : b66k_Index R := p.1.val
  have hp : p.1.val ∈ (R.atlas.A a).source := (R.atlas.hA a).1
  have hu := b66m_rs_contract_mem R t hqf (b66k_cocycle_mem R t h)
  let S : Set (rf8_fibre R.C t) := {y | y.val ∈ (R.atlas.A a).source}
  have hS : IsOpen S := b66m_sc_open_source R t a
  have hτ : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞
      (b66m_sc_tau R t ρ (b66g_contract R q (b66k_cocycle R t h)) a) S :=
    fun y hy => (b66m_sc_tau_smooth R t ρ hρ hu a y hy).contMDiffWithinAt
  have hD := b66m_realDifferential_smooth R t _ S hS hτ p hp
  have hβ := b66m_parameterLocalForm_smooth R t hU ht θ h a p hp
  apply (hβ.sub hD).congr_of_eventuallyEq
  have hproj := (FiberBundle.continuous_proj ℂ
    (TangentSpace 𝓘(ℂ, ℂ))).continuousAt (x := p)
  filter_upwards [hproj.preimage_mem_nhds (hS.mem_nhds hp)] with y hy
  exact (b66m_correctedParameterForm_local R t hU ht θ q hqf hq h ρ hρ
    a y.1 hy y.2)

/-- Integrating a local complex-valued differential along a smooth path gives endpoints. -/
theorem b66m_pathIntegral_differential (R : rf8_SharedFamily)
    (t : b6t_polydisc mr_base) (f : rf8_fibre R.C t → ℂ)
    (γ : ℝ → rf8_fibre R.C t)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 γ)
    (hf : ∀ s : ℝ, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 f (γ s)) :
    b3_pathIntegral ℂ (rf8_fibre R.C t) γ
      (fun p => (show ℂ →L[ℝ] ℂ from
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f p.1) p.2) = f (γ 1) - f (γ 0) := by
  have hd : ∀ s : ℝ, HasDerivAt (f ∘ γ)
      ((show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f (γ s))
        (b3_velocity ℂ (rf8_fibre R.C t) γ s)) s := by
    intro s
    have hcomp : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (f ∘ γ) s
        ((mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f (γ s)).comp
          (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) γ s)) :=
      HasMFDerivAt.comp s ((hf s).mdifferentiableAt one_ne_zero).hasMFDerivAt
        (hγ.mdifferentiableAt one_ne_zero).hasMFDerivAt
    have hh : HasFDerivAt (f ∘ γ)
        ((show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f (γ s)).comp
          (show ℝ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) γ s)) s :=
      hcomp.hasFDerivAt
    exact hh.hasDerivAt
  have hc : ContDiff ℝ 1 (f ∘ γ) := by
    apply contDiff_iff_contDiffAt.2
    intro s
    exact contMDiffAt_iff_contDiffAt.1 ((hf s).comp s (hγ s))
  have hi : IntervalIntegrable (fun s =>
      (show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f (γ s))
        (b3_velocity ℂ (rf8_fibre R.C t) γ s)) MeasureTheory.volume 0 1 := by
    have heq : (fun s =>
        (show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f (γ s))
          (b3_velocity ℂ (rf8_fibre R.C t) γ s)) = deriv (f ∘ γ) :=
      funext fun s => (hd s).deriv.symm
    rw [heq]
    exact (hc.continuous_deriv (by simp)).intervalIntegrable _ _
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s) hi

/-- Any chart coefficient representing the relative form agrees locally with its chosen coefficient. -/
theorem b66m_relCoef_unique (R : rf8_SharedFamily) {U : Set (Fin 10 → ℂ)}
    (hU : IsOpen U)
    (θ : b63e_relForm mr_base R.C (b6t_polydisc mr_base) (Subset.refl _) U)
    (a : b66k_Index R) (A : (Fin 10 → ℂ) × ℂ → ℂ)
    (hA : ∀ (u : b6t_polydisc mr_base) (p : rf8_fibre R.C u), u.val ∈ U →
      p.val ∈ (R.atlas.A a).source → ∀ w : ℂ,
        θ.val u ⟨p, w⟩ = A (R.atlas.A a p.val) * b66m_sc_sliceD R u a p w)
    (z : (Fin 10 → ℂ) × ℂ)
    (hz : z ∈ (R.atlas.A a).target ∩ Prod.fst ⁻¹' (b6t_polydisc mr_base ∩ U)) :
    A =ᶠ[𝓝 z] b66m_relCoef R θ a := by
  filter_upwards [(b66m_relCoef_open R hU a).mem_nhds hz] with y hy
  let u : b6t_polydisc mr_base := ⟨y.1, hy.2.1⟩
  let p := b66m_sc_pt R u ((R.atlas.A a).symm (u.val, y.2)).2
  have hp : p.val = (R.atlas.A a).symm y :=
    b66k_inverse_slice R u a y.2 hy.1
  have hpa : p.val ∈ (R.atlas.A a).source := by
    rw [hp]
    exact (R.atlas.A a).map_target hy.1
  have hcoord : R.atlas.A a p.val = y := by
    rw [hp, (R.atlas.A a).right_inv hy.1]
  have he := (hA u p hy.2.2 hpa 1).symm.trans
    (b66m_relCoef_spec R θ a u p hy.2.2 hpa 1)
  have hs : (u.val, b66m_sc_slice R u a p) = y := by
    change (u.val, (R.atlas.A a p.val).2) = y
    rw [← b66m_sc_slice_value R u a p hpa]
    exact hcoord
  rw [hcoord, hs] at he
  exact mul_right_cancel₀ (b66m_sliceD_one_ne R u a p hpa) he

/-- The polygon derivative uses the actual retained relative coefficients. -/
theorem b66m_retained_coefficient_derivative (R : rf8_SharedFamily)
    (t : b6t_polydisc mr_base) (U : Set (Fin 10 → ℂ)) (hU : IsOpen U) (ht : t.val ∈ U)
    (θ : b63e_relForm mr_base R.C (b6t_polydisc mr_base) (Subset.refl _) U)
    (q : b66g_Coeff R)
    (hq : ∀ a (p : rf8_fibre R.C t), p.val ∈ (R.atlas.A a).source → ∀ w : ℂ,
      θ.val t ⟨p, w⟩ = q a p.val.2 * b66m_sc_sliceD R t a p w)
    {c : ℝ → R.C} (hc : Continuous c) (hcp : Function.Periodic c 1)
    (K : b63e_Cover mr_base R.C t.val (fun τ => (t, c τ)))
    (a : ℤ → b66k_Index R) (hφ : ∀ k, K.φ k = R.atlas.A (a k)) :
    ∀ h : Fin 10 → ℂ,
        fderiv ℂ (fun u => if hu : u ∈ b6t_polydisc mr_base then
          (R.P ⟨u, hu⟩ (b63e_fibreLoopClass mr_base R.C ⟨u, hu⟩ hc hcp)).val
            (b63e_relFormAt mr_base R.C (b6t_polydisc mr_base) (Subset.refl _)
              θ ⟨u, hu⟩) else 0) t.val h =
        (∑ k ∈ Finset.range K.N, ∫ s in (0 : ℝ)..1,
          fderiv ℂ (b66m_relCoef R θ (a k)) (t.val, K.a k + (s : ℂ) * (K.bb k t.val - K.a k))
            (h, 0) * (K.bb k t.val - K.a k)) +
        ∑ k ∈ Finset.range K.N,
          b66g_contract R q (b66k_cocycle R t h) (a (k + 1)) (a k)
            (K.v (k + 1) t.val).2 := by
  obtain ⟨A, hA, hd⟩ := b66m_retained_period_derivative R t U hU ht θ q hq hc hcp K a hφ
  intro h
  rw [hd h]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  apply intervalIntegral.integral_congr
  intro r hr
  rw [uIcc_of_le zero_le_one] at hr
  have heq := b66m_relCoef_unique R hU θ (a k) (A k) ?_
    (t.val, K.a k + (r : ℂ) * (K.bb k t.val - K.a k)) ?_
  · exact congrArg (fun L : ((Fin 10 → ℂ) × ℂ) →L[ℂ] ℂ =>
      L (h, 0) * (K.bb k t.val - K.a k)) (heq.fderiv_eq (𝕜 := ℂ))
  · intro u p hu hp w
    have hp' : p.val ∈ (K.φ k).source := by rwa [hφ k]
    have he := (hA k).2 u p hu hp' w
    have hf : (fun y : rf8_fibre R.C u => (K.φ k y.val).2) =
        b66m_sc_slice R u (a k) := by
      funext y
      rw [hφ k]
      rfl
    rw [hf, hφ k] at he
    exact he
  · refine ⟨?_, t.property, ht⟩
    rw [← hφ k]
    exact K.ball_sub k (K.segment_mem K.cond_u₀ k hr)

/-- The corrected parameter form differs from a local coefficient integral by potential endpoints. -/
theorem b66m_correctedParameterForm_pathIntegral (R : rf8_SharedFamily)
    (t : b6t_polydisc mr_base) {U : Set (Fin 10 → ℂ)} (hU : IsOpen U) (ht : t.val ∈ U)
    (θ : b63e_relForm mr_base R.C (b6t_polydisc mr_base) (Subset.refl _) U)
    (q : b66g_Coeff R) (hqf : q ∈ b66g_forms R t 1)
    (hq : ∀ a (p : rf8_fibre R.C t), p.val ∈ (R.atlas.A a).source → ∀ w : ℂ,
      θ.val t ⟨p, w⟩ = q a p.val.2 * b66m_sc_sliceD R t a p w)
    (h : Fin 10 → ℂ)
    (ρ : SmoothPartitionOfUnity (b66k_Index R) 𝓘(ℝ, ℂ) (rf8_fibre R.C t) univ)
    (hρ : ρ.IsSubordinate fun a => {p | p.val ∈ (R.atlas.A a).source})
    (a : b66k_Index R) (γ : ℝ → rf8_fibre R.C t)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 γ)
    (hsrc : ∀ s : ℝ, (γ s).val ∈ (R.atlas.A a).source) :
    b3_pathIntegral ℂ (rf8_fibre R.C t) γ
      (b66m_correctedLocalForm R t ρ (b66g_contract R q (b66k_cocycle R t h))
        (b66m_parameterLocalForm R t θ h)) =
      b3_pathIntegral ℂ (rf8_fibre R.C t) γ (b66m_parameterLocalForm R t θ h a) -
        (b66m_sc_tau R t ρ (b66g_contract R q (b66k_cocycle R t h)) a (γ 1) -
          b66m_sc_tau R t ρ (b66g_contract R q (b66k_cocycle R t h)) a (γ 0)) := by
  let u := b66g_contract R q (b66k_cocycle R t h)
  let F := b66m_sc_tau R t ρ u a
  let D : TangentBundle 𝓘(ℂ, ℂ) (rf8_fibre R.C t) → ℂ := fun p =>
    (show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) F p.1) p.2
  have hu := b66m_rs_contract_mem R t hqf (b66k_cocycle_mem R t h)
  have hF : ∀ s, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ F (γ s) :=
    fun s => b66m_sc_tau_smooth R t ρ hρ hu a (γ s) (hsrc s)
  have hd := b66m_pathIntegral_differential R t F γ hγ
    (fun s => (hF s).of_le (by simp))
  have hvel := b3A_continuous_velocity γ hγ
  have hβ : Continuous (fun s => b66m_parameterLocalForm R t θ h a
      ⟨γ s, b3_velocity ℂ (rf8_fibre R.C t) γ s⟩) :=
    continuous_iff_continuousAt.2 fun s =>
      (b66m_parameterLocalForm_smooth R t hU ht θ h a _ (hsrc s)).continuousAt.comp
        hvel.continuousAt
  have hD : Continuous (fun s => D ⟨γ s, b3_velocity ℂ (rf8_fibre R.C t) γ s⟩) := by
    apply continuous_iff_continuousAt.2
    intro s
    have hFs : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ F
        {y | y.val ∈ (R.atlas.A a).source} :=
      fun y hy => (b66m_sc_tau_smooth R t ρ hρ hu a y hy).contMDiffWithinAt
    have hc : ContinuousAt D ⟨γ s, b3_velocity ℂ (rf8_fibre R.C t) γ s⟩ :=
      (b66m_realDifferential_smooth R t F _ (b66m_sc_open_source R t a)
        hFs ⟨γ s, b3_velocity ℂ (rf8_fibre R.C t) γ s⟩ (hsrc s)).continuousAt
    exact hc.comp (f := fun r =>
      (⟨γ r, b3_velocity ℂ (rf8_fibre R.C t) γ r⟩ :
        TangentBundle 𝓘(ℂ, ℂ) (rf8_fibre R.C t))) hvel.continuousAt
  change _ = _ - (F (γ 1) - F (γ 0))
  rw [← hd]
  unfold b3_pathIntegral
  rw [← intervalIntegral.integral_sub (hβ.intervalIntegrable _ _) (hD.intervalIntegrable _ _)]
  apply intervalIntegral.integral_congr
  intro s _
  exact b66m_correctedParameterForm_local R t hU ht θ q hqf hq h ρ hρ a
    (γ s) (hsrc s) _

/-- A retained-coordinate form has a holomorphic primitive near each point. -/
theorem b66m_coordinateForm_local_primitive (R : rf8_SharedFamily)
    (t : b6t_polydisc mr_base) (a : b66k_Index R) (A : ℂ → ℂ)
    (hA : AnalyticOnNhd ℂ A (b66k_domain R t a))
    (p : rf8_fibre R.C t) (hp : p.val ∈ (R.atlas.A a).source) :
    ∃ (V : Set (rf8_fibre R.C t)) (F : rf8_fibre R.C t → ℂ),
      IsOpen V ∧ p ∈ V ∧
      (∀ y ∈ V, y.val ∈ (R.atlas.A a).source ∧
        ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω F y) ∧
      ∀ y ∈ V, ∀ w : ℂ,
        (show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) F y) w =
          A (b66m_sc_slice R t a y) * b66m_sc_sliceD R t a y w := by
  let z := b66m_sc_slice R t a p
  have hdom : IsOpen (b66k_domain R t a) :=
    (R.atlas.A a).open_target.preimage (continuous_const.prodMk continuous_id)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hdom z
    (b66m_sc_slice_domain R t a p hp)
  obtain ⟨G, hG⟩ := (show DifferentiableOn ℂ A (Metric.ball z r) from
    fun w hw => (hA w (hball hw)).differentiableAt.differentiableWithinAt).isExactOn_ball
  let S : Set (rf8_fibre R.C t) := {y | y.val ∈ (R.atlas.A a).source}
  let V : Set (rf8_fibre R.C t) := S ∩ (b66m_sc_slice R t a) ⁻¹' Metric.ball z r
  have hS : IsOpen S := b66m_sc_open_source R t a
  have hV : IsOpen V := by
    rw [isOpen_iff_mem_nhds]
    intro y hy
    exact inter_mem (hS.mem_nhds hy.1)
      ((b66m_sc_slice_contMDiffAt R t a y hy.1).continuousAt.preimage_mem_nhds
        (Metric.isOpen_ball.mem_nhds hy.2))
  have hGc : ∀ w ∈ Metric.ball z r, ContDiffAt ℂ ω G w := by
    intro w hw
    have hd : DifferentiableOn ℂ G (Metric.ball z r) :=
      fun v hv => (hG v hv).differentiableAt.differentiableWithinAt
    exact (hd.analyticOnNhd Metric.isOpen_ball w hw).contDiffAt
  refine ⟨V, G ∘ b66m_sc_slice R t a, hV, ⟨hp, Metric.mem_ball_self hr⟩,
    fun y hy => ⟨hy.1, (hGc _ hy.2).contMDiffAt.comp y
      (b66m_sc_slice_contMDiffAt R t a y hy.1)⟩, ?_⟩
  intro y hy w
  have hs := (b66m_sc_slice_contMDiffAt R t a y hy.1).mdifferentiableAt (by simp)
  have hd := HasMFDerivAt.comp y (hG _ hy.2).hasFDerivAt.hasMFDerivAt hs.hasMFDerivAt
  refine ((b3A_mdifferentiableAt_real hd.mdifferentiableAt).2 w).trans ?_
  rw [hd.mfderiv]
  change b66m_sc_sliceD R t a y w • A (b66m_sc_slice R t a y) = _
  exact mul_comm _ _

/-- The actual smooth corrected parameter form has a smooth primitive near each point. -/
theorem b66m_correctedParameterForm_local_primitive (R : rf8_SharedFamily)
    (t : b6t_polydisc mr_base) {U : Set (Fin 10 → ℂ)} (hU : IsOpen U) (ht : t.val ∈ U)
    (θ : b63e_relForm mr_base R.C (b6t_polydisc mr_base) (Subset.refl _) U)
    (q : b66g_Coeff R) (hqf : q ∈ b66g_forms R t 1)
    (hq : ∀ a (p : rf8_fibre R.C t), p.val ∈ (R.atlas.A a).source → ∀ w : ℂ,
      θ.val t ⟨p, w⟩ = q a p.val.2 * b66m_sc_sliceD R t a p w)
    (h : Fin 10 → ℂ)
    (ρ : SmoothPartitionOfUnity (b66k_Index R) 𝓘(ℝ, ℂ) (rf8_fibre R.C t) univ)
    (hρ : ρ.IsSubordinate fun a => {p | p.val ∈ (R.atlas.A a).source})
    (p : rf8_fibre R.C t) :
    ∃ (V : Set (rf8_fibre R.C t)) (G : rf8_fibre R.C t → ℂ),
      IsOpen V ∧ p ∈ V ∧
      (∀ y ∈ V, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ G y) ∧
      ∀ y ∈ V, ∀ w : ℂ,
        b66m_correctedLocalForm R t ρ (b66g_contract R q (b66k_cocycle R t h))
          (b66m_parameterLocalForm R t θ h) ⟨y, w⟩ =
        (show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) G y) w := by
  let a : b66k_Index R := p.val
  have hp : p.val ∈ (R.atlas.A a).source := (R.atlas.hA a).1
  obtain ⟨V, F, hV, hpV, hF, hdF⟩ := b66m_coordinateForm_local_primitive R t a
    (fun w => fderiv ℂ (b66m_relCoef R θ a) (t.val, w) (h, 0))
    ((b66m_relCoef_derivative_overlap R hU ht θ q hq h).1 a) p hp
  let T := b66m_sc_tau R t ρ (b66g_contract R q (b66k_cocycle R t h)) a
  have hu := b66m_rs_contract_mem R t hqf (b66k_cocycle_mem R t h)
  have hT : ∀ y ∈ V, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ T y :=
    fun y hy => b66m_sc_tau_smooth R t ρ hρ hu a y (hF y hy).1
  have hFr : ∀ y ∈ V, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ F y :=
    fun y hy => (b3A_contMDiffWithinAt_real (hF y hy).2.contMDiffWithinAt).of_le (by simp)
  refine ⟨V, F - T, hV, hpV, fun y hy => (hFr y hy).sub (hT y hy), ?_⟩
  intro y hy w
  rw [b66m_correctedParameterForm_local R t hU ht θ q hqf hq h ρ hρ a y (hF y hy).1 w]
  have hd := mfderiv_sub ((hFr y hy).mdifferentiableAt (by simp))
    ((hT y hy).mdifferentiableAt (by simp))
  have he := congrArg (fun L : ℂ →L[ℝ] ℂ => L w) hd
  calc
    _ = (show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) F y) w -
        (show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) T y) w := by
      rw [hdF y hy w]
      rfl
    _ = _ := he.symm

/-- Reparametrization for a smooth tangent form homogeneous under real scalars. -/
theorem b66m_real_integral_reparam (R : rf8_SharedFamily) (t : b6t_polydisc mr_base)
    (θ : TangentBundle 𝓘(ℂ, ℂ) (rf8_fibre R.C t) → ℂ)
    (hθ : ContMDiff 𝓘(ℝ, ℂ).tangent 𝓘(ℝ, ℂ) ∞ θ)
    (hlin : ∀ (p : rf8_fibre R.C t) (c : ℝ) (v : ℂ),
      θ ⟨p, c • v⟩ = c • θ ⟨p, v⟩)
    (γ : ℝ → rf8_fibre R.C t) (hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 γ)
    (σ : ℝ → ℝ) (hσ : ContDiff ℝ 1 σ) (a b : ℝ) :
    (∫ s in a..b, b3A_integrand θ (γ ∘ σ) s) =
      ∫ s in σ a..σ b, b3A_integrand θ γ s := by
  have hd : Differentiable ℝ σ := hσ.differentiable one_ne_zero
  have hpt : ∀ s, b3A_integrand θ (γ ∘ σ) s =
      deriv σ s • b3A_integrand θ γ (σ s) := by
    intro s
    have hv := b3A_velocity_reparam γ hγ σ hd s
    show θ ⟨γ (σ s), b3A_vel (E := ℂ) (γ ∘ σ) s⟩ = _
    rw [hv]
    exact hlin _ _ _
  have hc : Continuous (b3A_integrand θ γ) :=
    hθ.continuous.comp (b3A_continuous_velocity γ hγ)
  rw [intervalIntegral.integral_congr (fun s _ => hpt s)]
  exact intervalIntegral.integral_deriv_smul_comp (fun s _ => (hd s).hasDerivAt)
    (hσ.continuous_deriv le_rfl).continuousOn hc

/-- Integration of a smooth real tangent form over a floor-glued polygon. -/
theorem b66m_real_floorLoop_pathIntegral (R : rf8_SharedFamily) (t : b6t_polydisc mr_base)
    (θ : TangentBundle 𝓘(ℂ, ℂ) (rf8_fibre R.C t) → ℂ)
    (hθ : ContMDiff 𝓘(ℝ, ℂ).tangent 𝓘(ℝ, ℂ) ∞ θ)
    (hlin : ∀ (p : rf8_fibre R.C t) (c : ℝ) (v : ℂ),
      θ ⟨p, c • v⟩ = c • θ ⟨p, v⟩) (N : ℕ) (γ : ℤ → ℝ → rf8_fibre R.C t) (z : ℤ → rf8_fibre R.C t)
    (hγ : ∀ k, b3A_IsGoodPath (E := ℂ) (γ k) (z k) (z (k + 1))) :
    b3_pathIntegral ℂ (rf8_fibre R.C t) (fun t ↦ γ ⌊(N : ℝ) * t⌋ (Int.fract ((N : ℝ) * t))) θ =
      ∑ k ∈ Finset.range N, b3_pathIntegral ℂ (rf8_fibre R.C t) (γ k) θ := by
  set L : ℝ → rf8_fibre R.C t := fun u ↦ γ ⌊u⌋ (Int.fract u)
  have hL : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 L := b3Rest_floorPath_contMDiff γ z hγ
  have hσ : ContDiff ℝ 1 (fun t : ℝ ↦ (N : ℝ) * t) := contDiff_const.mul contDiff_id
  have h1 := b66m_real_integral_reparam R t θ hθ hlin L hL (fun t : ℝ ↦ (N : ℝ) * t) hσ 0 1
  simp only [mul_zero, mul_one] at h1
  unfold b3_pathIntegral
  change ∫ t in (0 : ℝ)..1, b3A_integrand θ (L ∘ fun t ↦ (N : ℝ) * t) t = _
  rw [h1]
  have hint : ∀ k : ℕ, IntervalIntegrable (b3A_integrand θ L) MeasureTheory.volume k (k + 1) :=
    fun k ↦ (hθ.continuous.comp (b3A_continuous_velocity L hL)).intervalIntegrable _ _
  have hsum := intervalIntegral.sum_integral_adjacent_intervals
    (a := fun k : ℕ ↦ (k : ℝ)) (f := b3A_integrand θ L) (μ := MeasureTheory.volume) (n := N)
    (fun k _ ↦ by push_cast; exact hint k)
  simp only [Nat.cast_zero] at hsum
  rw [← hsum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hk : ∀ t ∈ uIcc (k : ℝ) (k + 1), b3A_integrand θ L t =
      b3A_integrand θ (γ k ∘ fun t ↦ t - k) t := by
    intro t ht
    rw [uIcc_of_le (by linarith)] at ht
    refine b3A_integrand_congr θ ?_
    rcases ht.1.lt_or_eq with h0 | h0
    · rcases ht.2.lt_or_eq with h1 | h1
      · filter_upwards [Ioo_mem_nhds h0 h1] with v hv
        have hfl : ⌊v⌋ = (k : ℤ) := by
          rw [Int.floor_eq_iff]; push_cast; exact ⟨hv.1.le, hv.2⟩
        simp only [L, Function.comp_apply, Int.fract, hfl]
        push_cast
        rfl
      · subst h1
        have he := b63e_floorPath_eventually_const γ z hγ ((k : ℤ) + 1)
        have ht : Tendsto (fun v : ℝ ↦ v - k) (𝓝 ((k : ℝ) + 1)) (𝓝 1) :=
          (continuous_id.sub continuous_const).tendsto' _ _ (by simp)
        push_cast at he
        filter_upwards [he, ht.eventually (hγ k).2.2] with v h1 h2
        exact h1.trans h2.symm
    · subst h0
      have he := b63e_floorPath_eventually_const γ z hγ (k : ℤ)
      have ht : Tendsto (fun v : ℝ ↦ v - k) (𝓝 (k : ℝ)) (𝓝 0) :=
        (continuous_id.sub continuous_const).tendsto' _ _ (by simp)
      push_cast at he
      filter_upwards [he, ht.eventually (hγ k).2.1] with v h1 h2
      exact h1.trans h2.symm
  push_cast
  rw [intervalIntegral.integral_congr hk,
    b66m_real_integral_reparam R t θ hθ hlin (γ k) (hγ k).1 (fun t ↦ t - k) (contDiff_id.sub contDiff_const)]
  simp only [sub_self, add_sub_cancel_left]
  rfl

/-- The actual corrected form is homogeneous under real tangent scalars. -/
theorem b66m_correctedParameterForm_real_smul (R : rf8_SharedFamily)
    (t : b6t_polydisc mr_base) {U : Set (Fin 10 → ℂ)} (hU : IsOpen U) (ht : t.val ∈ U)
    (θ : b63e_relForm mr_base R.C (b6t_polydisc mr_base) (Subset.refl _) U)
    (q : b66g_Coeff R) (hqf : q ∈ b66g_forms R t 1)
    (hq : ∀ a (p : rf8_fibre R.C t), p.val ∈ (R.atlas.A a).source → ∀ w : ℂ,
      θ.val t ⟨p, w⟩ = q a p.val.2 * b66m_sc_sliceD R t a p w)
    (h : Fin 10 → ℂ)
    (ρ : SmoothPartitionOfUnity (b66k_Index R) 𝓘(ℝ, ℂ) (rf8_fibre R.C t) univ)
    (hρ : ρ.IsSubordinate fun a => {p | p.val ∈ (R.atlas.A a).source})
    (p : rf8_fibre R.C t) (c : ℝ) (v : ℂ) :
    b66m_correctedLocalForm R t ρ (b66g_contract R q (b66k_cocycle R t h))
      (b66m_parameterLocalForm R t θ h) ⟨p, c • v⟩ =
      c • b66m_correctedLocalForm R t ρ (b66g_contract R q (b66k_cocycle R t h))
        (b66m_parameterLocalForm R t θ h) ⟨p, v⟩ := by
  obtain ⟨V, G, _, hp, _, hG⟩ :=
    b66m_correctedParameterForm_local_primitive R t hU ht θ q hqf hq h ρ hρ p
  rw [hG p hp (c • v), hG p hp v]
  exact (show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) G p).map_smul c v

/-- Integrate an actual parameter local form along a retained fibre segment. -/
theorem b66m_parameterLocalForm_segment_integral (R : rf8_SharedFamily)
    (t : b6t_polydisc mr_base) {U : Set (Fin 10 → ℂ)} (hU : IsOpen U) (ht : t.val ∈ U)
    (θ : b63e_relForm mr_base R.C (b6t_polydisc mr_base) (Subset.refl _) U)
    (h : Fin 10 → ℂ) {c : ℝ → R.C}
    (K : b63e_Cover mr_base R.C t.val (fun τ => (t, c τ)))
    (a : ℤ → b66k_Index R) (hφ : ∀ k, K.φ k = R.atlas.A (a k)) (k : ℤ) :
    b3_pathIntegral ℂ (rf8_fibre R.C t)
      (K.segF (b6t_polydisc mr_base) (Subset.refl _) t k)
      (b66m_parameterLocalForm R t θ h (a k)) =
    ∫ s in (0 : ℝ)..1,
      fderiv ℂ (b66m_relCoef R θ (a k))
        (t.val, K.a k + (s : ℂ) * (K.bb k t.val - K.a k)) (h, 0) *
          (K.bb k t.val - K.a k) := by
  apply b63e_slice_segment_integral mr_base R.C (b6t_polydisc mr_base)
    (Subset.refl _) t (R.hincl t) (K.mem_atlas k) (K.fp k)
    (b66m_parameterLocalForm R t θ h (a k))
    (fun z => fderiv ℂ (b66m_relCoef R θ (a k)) z (h, 0)) ?_
    (K.a k) (K.bb k t.val) (fun s hs => K.ball_sub k (K.segment_mem K.cond_u₀ k hs)) ?_
  · intro p hp w
    have hpa : p.val ∈ (R.atlas.A (a k)).source := by rwa [← hφ k]
    have hf : (fun y : rf8_fibre R.C t => (K.φ k y.val).2) =
        b66m_sc_slice R t (a k) := by
      funext y
      rw [hφ k]
      rfl
    rw [hf, hφ k, b66m_sc_slice_value R t (a k) p hpa]
    rfl
  · intro s hs
    have hp := K.ball_sub k (K.segment_mem K.cond_u₀ k hs)
    rw [hφ k] at hp
    have han := b66m_relCoef_analytic R hU θ (a k) _ ⟨hp, t.property, ht⟩
    exact han.fderiv.continuousAt.clm_apply continuousAt_const

/-- The actual corrected global form integrates to the derivative of the retained loop period. -/
theorem b66m_correctedParameterForm_polygon_period (R : rf8_SharedFamily)
    (t : b6t_polydisc mr_base) {U : Set (Fin 10 → ℂ)} (hU : IsOpen U) (ht : t.val ∈ U)
    (θ : b63e_relForm mr_base R.C (b6t_polydisc mr_base) (Subset.refl _) U)
    (q : b66g_Coeff R) (hqf : q ∈ b66g_forms R t 1)
    (hq : ∀ a (p : rf8_fibre R.C t), p.val ∈ (R.atlas.A a).source → ∀ w : ℂ,
      θ.val t ⟨p, w⟩ = q a p.val.2 * b66m_sc_sliceD R t a p w)
    (h : Fin 10 → ℂ)
    (ρ : SmoothPartitionOfUnity (b66k_Index R) 𝓘(ℝ, ℂ) (rf8_fibre R.C t) univ)
    (hρ : ρ.IsSubordinate fun a => {p | p.val ∈ (R.atlas.A a).source})
    {c : ℝ → R.C} (hc : Continuous c) (hcp : Function.Periodic c 1)
    (K : b63e_Cover mr_base R.C t.val (fun τ => (t, c τ)))
    (a : ℤ → b66k_Index R) (hφ : ∀ k, K.φ k = R.atlas.A (a k))
    (ha : ∀ k, a (k + K.N) = a k) :
    fderiv ℂ (fun u => if hu : u ∈ b6t_polydisc mr_base then
      (R.P ⟨u, hu⟩ (b63e_fibreLoopClass mr_base R.C ⟨u, hu⟩ hc hcp)).val
        (b63e_relFormAt mr_base R.C (b6t_polydisc mr_base) (Subset.refl _)
          θ ⟨u, hu⟩) else 0) t.val h =
    b3_pathIntegral ℂ (rf8_fibre R.C t)
      (K.loopF (b6t_polydisc mr_base) (Subset.refl _) t (R.hincl t) K.cond_u₀).1
      (b66m_correctedLocalForm R t ρ (b66g_contract R q (b66k_cocycle R t h))
        (b66m_parameterLocalForm R t θ h)) := by
  let γ := K.segF (b6t_polydisc mr_base) (Subset.refl _) t
  let B := b66m_correctedLocalForm R t ρ (b66g_contract R q (b66k_cocycle R t h))
    (b66m_parameterLocalForm R t θ h)
  have hg := K.segF_good (b6t_polydisc mr_base) (Subset.refl _) t (R.hincl t) K.cond_u₀
  have hp : ∀ k, (b66m_sc_pt R t (K.v k t.val).2).val = K.v k t.val := by
    intro k
    apply Prod.ext
    · rw [K.v_u₀]
      rfl
    · rfl
  have hsrc : ∀ k s, (γ k s).val ∈ (R.atlas.A (a k)).source := by
    intro k s
    change (K.segF (b6t_polydisc mr_base) (Subset.refl _) t k s).val ∈ _
    rw [K.segF_val _ _ _ K.cond_u₀, ← hφ k]
    exact (K.φ k).map_target (K.ball_sub k (K.w_mem K.cond_u₀ k s))
  have hzero : ∀ k, γ k 0 = b66m_sc_pt R t (K.v k t.val).2 := by
    intro k
    apply Subtype.ext
    change (K.segF (b6t_polydisc mr_base) (Subset.refl _) t k 0).val = _
    rw [K.segF_val _ _ _ K.cond_u₀, K.seg_zero k (by norm_num)]
    exact (hp k).symm
  have hone : ∀ k, γ k 1 = b66m_sc_pt R t (K.v (k + 1) t.val).2 := by
    intro k
    apply Subtype.ext
    change (K.segF (b6t_polydisc mr_base) (Subset.refl _) t k 1).val = _
    rw [K.segF_val _ _ _ K.cond_u₀, K.seg_one K.cond_u₀ k (by norm_num)]
    exact (hp (k + 1)).symm
  have hs : ∀ k : ℤ, b3_pathIntegral ℂ (rf8_fibre R.C t) (γ k) B =
      (∫ s in (0 : ℝ)..1, fderiv ℂ (b66m_relCoef R θ (a k))
        (t.val, K.a k + (s : ℂ) * (K.bb k t.val - K.a k)) (h, 0) *
          (K.bb k t.val - K.a k)) -
      (b66m_sc_tau R t ρ (b66g_contract R q (b66k_cocycle R t h)) (a k)
        (b66m_sc_pt R t (K.v (k + 1) t.val).2) -
      b66m_sc_tau R t ρ (b66g_contract R q (b66k_cocycle R t h)) (a k)
        (b66m_sc_pt R t (K.v k t.val).2)) := by
    intro k
    have he := b66m_correctedParameterForm_pathIntegral R t hU ht θ q hqf hq h ρ hρ
      (a k) (γ k) (hg k).1 (hsrc k)
    rw [hone, hzero] at he
    change b3_pathIntegral ℂ (rf8_fibre R.C t) (γ k) B = _ at he
    rw [b66m_parameterLocalForm_segment_integral R t hU ht θ h K a hφ k] at he
    exact he
  rw [b66m_retained_coefficient_derivative R t U hU ht θ q hq hc hcp K a hφ h]
  symm
  change b3_pathIntegral ℂ (rf8_fibre R.C t)
    (fun s => γ ⌊(K.N : ℝ) * s⌋ (Int.fract ((K.N : ℝ) * s))) B = _
  rw [b66m_real_floorLoop_pathIntegral R t B
    (b66m_correctedParameterForm_smooth R t hU ht θ q hqf hq h ρ hρ)
    (b66m_correctedParameterForm_real_smul R t hU ht θ q hqf hq h ρ hρ)
    K.N γ (fun k => γ k 0) hg]
  simp_rw [hs]
  rw [Finset.sum_sub_distrib, b66m_polygon_potential_endpoints R t ρ hρ _
    (b66m_rs_contract_mem R t hqf (b66k_cocycle_mem R t h)) K a hφ ha]
  ring

/-- The corrected form represents the derivative of the original fixed-cycle period function. -/
theorem b66m_correctedParameterForm_flat_period (R : rf8_SharedFamily) (s : b6t_polydisc mr_base)
    (t : b6t_polydisc mr_base) {U : Set (Fin 10 → ℂ)} (hU : IsOpen U) (ht : t.val ∈ U)
    (θ : b63e_relForm mr_base R.C (b6t_polydisc mr_base) (Subset.refl _) U)
    (q : b66g_Coeff R) (hqf : q ∈ b66g_forms R t 1)
    (hq : ∀ a (p : rf8_fibre R.C t), p.val ∈ (R.atlas.A a).source → ∀ w : ℂ,
      θ.val t ⟨p, w⟩ = q a p.val.2 * b66m_sc_sliceD R t a p w)
    (h : Fin 10 → ℂ)
    (ρ : SmoothPartitionOfUnity (b66k_Index R) 𝓘(ℝ, ℂ) (rf8_fibre R.C t) univ)
    (hρ : ρ.IsSubordinate fun a => {p | p.val ∈ (R.atlas.A a).source})
    {c : ℝ → R.C} (hc : Continuous c) (hcp : Function.Periodic c 1)
    (K : b63e_Cover mr_base R.C t.val (fun τ => (t, c τ)))
    (a : ℤ → b66k_Index R) (hφ : ∀ k, K.φ k = R.atlas.A (a k))
    (ha : ∀ k, a (k + K.N) = a k) :
    fderiv ℂ (b63e_periodFunction mr_base R.C (b6t_polydisc mr_base) (Subset.refl _)
      R.P θ s (b63e_fibreLoopClass mr_base R.C s hc hcp)) t.val h =
    b3_pathIntegral ℂ (rf8_fibre R.C t)
      (K.loopF (b6t_polydisc mr_base) (Subset.refl _) t (R.hincl t) K.cond_u₀).1
      (b66m_correctedLocalForm R t ρ (b66g_contract R q (b66k_cocycle R t h))
        (b66m_parameterLocalForm R t θ h)) := by
  rw [b66m_flat_loop_period R s θ hc hcp]
  exact b66m_correctedParameterForm_polygon_period R t hU ht θ q hqf hq h ρ hρ
    hc hcp K a hφ ha

end HodgeLean.Foundations.Program
