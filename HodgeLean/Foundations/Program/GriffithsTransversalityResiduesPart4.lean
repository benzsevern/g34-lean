module

public import HodgeLean.Foundations.Program.GriffithsTransversalityDefs
public import HodgeLean.Ported.TauCeti.TauCeti.Analysis.Contour.Residue.LogDeriv
public import HodgeLean.Foundations.Program.GriffithsTransversalityResiduesPart3

@[expose] public section

noncomputable section
open Set Filter Topology Manifold
open scoped TensorProduct ContDiff
namespace HodgeLean.Foundations.Program
attribute [local instance] Classical.propDecidable
attribute [local instance] rf8_SharedFamily.topC rf8_SharedFamily.chartC
  rf8_SharedFamily.manC rf8_SharedFamily.t2C rf8_SharedFamily.compactC
  rf8_SharedFamily.connectedC rf8_SharedFamily.actionC rf8_SharedFamily.totalChart
  rf8_SharedFamily.totalMan rf8_SharedFamily.fibreChart rf8_SharedFamily.fibreMan
  rf8_SharedFamily.fibreT2 rf8_SharedFamily.fibreCompact rf8_SharedFamily.fibreConnected
  rf8_SharedFamily.fibreFaithful

section B66gScalarDualityAll
attribute [local instance] b3Forms_isManifold_real

section B66gMLDual
variable {C : Type} [TopologicalSpace C] [ChartedSpace ℂ C] [IsManifold 𝓘(ℂ, ℂ) ω C]

theorem b66g_mittagLeffler_dual [T2Space C] [CompactSpace C] [ConnectedSpace C]
    (γ : TangentBundle 𝓘(ℂ, ℂ) C → ℂ) (hγ : γ ∈ b4c_Smooth01 ℂ C) (x₀ : C) :
    ∃ F P : C → ℂ, ∃ N : ℕ, ∃ c : Fin N → ℂ,
      ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ F ∧
      (∀ y, y ≠ x₀ → ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ P y) ∧
      (∀ y, y ≠ x₀ → ∀ v : ℂ, b4c_dbar ℂ C (F + P) ⟨y, v⟩ = γ ⟨y, v⟩) ∧
      (∀ᶠ y in 𝓝 x₀, ∀ v : ℂ, b4c_dbar ℂ C F ⟨y, v⟩ = γ ⟨y, v⟩) ∧
      (P =ᶠ[𝓝 x₀] fun y => ∑ n, c n /
        RiemannRochAna_coordinate (Module.finrank_self ℂ) x₀ y ^ ((n : ℕ) + 1)) ∧
      ((∀ θ : b3_HolForm ℂ C, ∑ n, c n * TauCeti.Contour.residue (fun τ =>
          HurwitzPrymRR_loc (Module.finrank_self ℂ) θ x₀ τ / τ ^ ((n : ℕ) + 1)) 0 = 0) →
        ∃ G : C → ℂ, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ G ∧
          ∀ q, b4c_dbar ℂ C (F + G) q = γ q) := by
  have hE : Module.finrank ℂ ℂ = 1 := Module.finrank_self ℂ
  obtain ⟨m, hm⟩ := b66g_principalClass_top (C := C) x₀
  set D : C →₀ ℤ := Finsupp.single x₀ (m : ℤ)
  let g : b4c_Smooth01 ℂ C := ⟨γ, hγ⟩
  have hg : (Submodule.mkQ _ g : b4c_Dolbeault01 ℂ C) ∈
      LinearMap.range (RiemannRochAna_principalClassLinear hE D) := by
    rw [hm]
    trivial
  obtain ⟨c', hc'⟩ := hg
  have hdiff : g - RiemannRochAna_principalObstructionLinear hE D c' ∈
      (Submodule.span ℂ (b4c_dbar ℂ C '' (b4c_SmoothFun ℂ C : Set (C → ℂ)))).comap
        (b4c_Smooth01 ℂ C).subtype := by
    rw [← Submodule.Quotient.eq]
    exact hc'.symm
  have hmem : γ - (RiemannRochAna_principalObstructionLinear hE D c').1 ∈
      b4c_dbar ℂ C '' (b4c_SmoothFun ℂ C : Set (C → ℂ)) := by
    rw [← b4c_dbar_image_eq hE]
    exact hdiff
  obtain ⟨F, hF, hFd⟩ := hmem
  have hsupp : ∀ i : D.support, i.1 = x₀ := by
    intro i
    have := Finsupp.support_single_subset i.2
    simpa using this
  refine ⟨F, RiemannRochAna_principalScalar hE D c', ?_⟩
  have hoff : ∀ y, y ≠ x₀ → y ∉ D.support := fun y hy hyD => hy (hsupp ⟨y, hyD⟩)
  have hP : ∀ y, y ≠ x₀ → ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞
      (RiemannRochAna_principalScalar hE D c') y := fun y hy =>
    RiemannRochAna_principalScalar_smooth_off_support hE D c' y (hoff y hy)
  have hdF : ∀ q, b4c_dbar ℂ C F q = γ q - (RiemannRochAna_principalObstructionLinear hE D c').1 q :=
    fun q => congrFun hFd q
  have hnear : ∀ᶠ y in 𝓝 x₀, ∀ v : ℂ,
      (RiemannRochAna_principalObstructionLinear hE D c').1 ⟨y, v⟩ = 0 := by
    have hall : ∀ᶠ y in 𝓝 x₀, ∀ (i : D.support) (n : Fin (Int.toNat (D i.1))) (v : ℂ),
        RiemannRochAna_principalObstructionPow hE i.1
          (RiemannRochAna_divisorCutoff hE D i) n ⟨y, v⟩ = 0 := by
      rw [Filter.eventually_all]
      intro i
      rw [Filter.eventually_all]
      intro n
      have h := RiemannRochAna_principalObstructionPow_zero_germ hE i.1
        (RiemannRochAna_divisorCutoff hE D i) n (RiemannRochAna_divisorCutoff_spec hE D i).2.1
      have hx : (i : C) = x₀ := hsupp i
      exact hx ▸ h
    filter_upwards [hall] with y hy v
    rw [RiemannRochAna_principalObstructionLinear_apply]
    simp only [hy, mul_zero, Finset.sum_const_zero]
  by_cases hx : x₀ ∈ D.support
  · let i : D.support := ⟨x₀, hx⟩
    refine ⟨Int.toNat (D x₀), c' i, hF, hP, fun y hy v => ?_, ?_, ?_⟩
    · have hFm : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) F y := (hF y).mdifferentiableAt (by simp)
      have hPm := (hP y hy).mdifferentiableAt (by simp)
      rw [RiemannRochAna_dbar_add_at _ _ y hFm hPm v, hdF,
        RiemannRochAna_principalScalar_dbar hE D c' y (hoff y hy) v]
      ring
    · filter_upwards [hnear] with y hy v
      rw [hdF, hy v, sub_zero]
    · refine ⟨RiemannRochAna_principalScalar_germ hE D c' i, fun hθ => ?_⟩
      have hker : c' ∈ LinearMap.ker (RiemannRochAna_principalResidueLinear hE D) := by
        rw [LinearMap.mem_ker]
        apply LinearMap.ext
        intro θ
        change RiemannRochAna_principalResiduePairing hE D c' θ = 0
        unfold RiemannRochAna_principalResiduePairing
        rw [Finset.sum_eq_single i (fun j _ hji => absurd (Subtype.ext ((hsupp j).trans
          (hsupp i).symm)) hji) (fun h => absurd (Finset.mem_univ i) h)]
        exact hθ θ
      have hD : ∀ y, 0 ≤ D y := by
        intro y
        simp only [D, Finsupp.single_apply]
        split_ifs <;> positivity
      rw [← RiemannRochAna_principalClass_kernel_eq_residueKernel_effective hE D hD x₀,
        LinearMap.mem_ker] at hker
      have hob : RiemannRochAna_principalObstructionLinear hE D c' ∈
          (Submodule.span ℂ (b4c_dbar ℂ C '' (b4c_SmoothFun ℂ C : Set (C → ℂ)))).comap
            (b4c_Smooth01 ℂ C).subtype :=
        (Submodule.Quotient.mk_eq_zero _).mp hker
      have hmem2 : (RiemannRochAna_principalObstructionLinear hE D c').1 ∈
          b4c_dbar ℂ C '' (b4c_SmoothFun ℂ C : Set (C → ℂ)) := by
        rw [← b4c_dbar_image_eq hE]
        exact hob
      obtain ⟨G, hG, hGd⟩ := hmem2
      refine ⟨G, hG, fun q => ?_⟩
      obtain ⟨y, v⟩ := q
      rw [RiemannRochAna_dbar_add_at _ _ y ((hF y).mdifferentiableAt (by simp))
        ((hG y).mdifferentiableAt (by simp)) v, hdF, congrFun hGd]
      ring
  · have hzero : RiemannRochAna_principalScalar hE D c' = 0 := by
      funext y
      apply Finset.sum_eq_zero
      intro i _
      exact absurd (hsupp i ▸ i.2) hx
    refine ⟨0, Fin.elim0, hF, hP, fun y hy v => ?_, ?_, ?_⟩
    · rw [hzero, add_zero, hdF]
      have := RiemannRochAna_principalScalar_dbar hE D c' y (hoff y hy) v
      rw [hzero] at this
      rw [← this]
      have h0 := RiemannRochAna_dbar_const_germ (E := ℂ) (C := C) (u := (0 : C → ℂ)) (x := y)
        (a := 0) (Filter.EventuallyEq.refl _ _) v
      rw [h0, sub_zero]
    · filter_upwards [hnear] with y hy v
      rw [hdF, hy v, sub_zero]
    · refine ⟨by rw [hzero]; exact Filter.Eventually.of_forall fun y => by simp, fun _ => ?_⟩
      refine ⟨0, contMDiff_const, fun q => ?_⟩
      obtain ⟨y, v⟩ := q
      rw [add_zero, hdF]
      have h0 : (RiemannRochAna_principalObstructionLinear hE D c').1 ⟨y, v⟩ = 0 := by
        rw [RiemannRochAna_principalObstructionLinear_apply]
        apply Finset.sum_eq_zero
        intro i _
        exact absurd (hsupp i ▸ i.2) hx
      rw [h0, sub_zero]

end B66gMLDual

section B66gScalarDuality

theorem b66g_cform_coef (R : rf8_SharedFamily) (t : b6t_polydisc mr_base) (η : b66g_Coeff R) :
    b66g_cform R t (b66g_coef R t η) = b66g_toForm R t η := by
  funext P
  obtain ⟨p, v⟩ := P
  change η p.val ((R.atlas.A p.val).symm (t.val, b66g_slice R t p.val p)).2 *
    b66g_sliceD R t p.val p v = η p.val p.val.2 * b66g_sliceD R t p.val p v
  rw [b66g_inv_slice R t p.val p (R.atlas.hA p.val).1]

theorem b66g_coef_law (R : rf8_SharedFamily) (t : b6t_polydisc mr_base) {η : b66g_Coeff R}
    (hη : η ∈ b66g_forms R t 1) :
    ∀ a b x, x ∉ (∅ : Finset R.C) → (t, x) ∈ (R.atlas.A a).source →
      (t, x) ∈ (R.atlas.A b).source →
      b66g_coef R t η a (R.atlas.A a (t, x)).2 =
        b66k_vertical R t a b x * b66g_coef R t η b (R.atlas.A b (t, x)).2 := by
  intro a b x _ ha hb
  simp only [b66g_coef]
  rw [(b66g_chart_slice R t a x ha).2, (b66g_chart_slice R t b x hb).2,
    (b66g_forms_spec R t 1 hη).2.1 a b x ha hb, pow_one]

theorem b66g_tauF_holo (R : rf8_SharedFamily) (t : b6t_polydisc mr_base)
    (ρ : SmoothPartitionOfUnity (b66k_Index R) 𝓘(ℝ, ℂ) (rf8_fibre R.C t) univ)
    (hρ : ρ.IsSubordinate fun c => {y | y.val ∈ (R.atlas.A c).source})
    {s : b66k_Cochain R} (hs : s ∈ b66g_scalarCycles R t) (y₀ : rf8_fibre R.C t)
    (F : rf8_fibre R.C t → ℂ) (hF : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ F)
    (hFnear : ∀ᶠ y in 𝓝 y₀, ∀ v : ℂ,
      b4c_dbar ℂ (rf8_fibre R.C t) F ⟨y, v⟩ = b66g_gamma R t ρ s ⟨y, v⟩)
    (a : b66k_Index R) (hya : y₀.val ∈ (R.atlas.A a).source) :
    ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (b66g_tau R t ρ s a - F) y₀ := by
  apply RiemannRochAna_analyticAt_of_dbar_germ (Module.finrank_self ℂ) _ y₀
  filter_upwards [(b66g_open_source R t a).mem_nhds hya, hFnear,
    b66g_gamma_local R t ρ hρ hs a y₀ hya] with y' h1 h2 h3
  have hτ := b66g_tau_smooth R t ρ hρ hs a y' h1
  refine ⟨hτ.sub (hF y'), fun v => ?_⟩
  rw [RiemannRochAna_dbar_sub_at _ _ y' (hτ.mdifferentiableAt (by simp))
    ((hF y').mdifferentiableAt (by simp)) v, h2 v, h3 v, sub_self]

theorem b66g_residue_at_pole (R : rf8_SharedFamily) (t : b6t_polydisc mr_base)
    (ρ : SmoothPartitionOfUnity (b66k_Index R) 𝓘(ℝ, ℂ) (rf8_fibre R.C t) univ)
    (hρ : ρ.IsSubordinate fun c => {y | y.val ∈ (R.atlas.A c).source})
    {s : b66k_Cochain R} (hs : s ∈ b66g_scalarCycles R t) (y₀ : rf8_fibre R.C t)
    (F P : rf8_fibre R.C t → ℂ) (N : ℕ) (c : Fin N → ℂ)
    (hF : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ F)
    (hP : ∀ y, y ≠ y₀ → ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ P y)
    (hFP : ∀ y, y ≠ y₀ → ∀ v : ℂ,
      b4c_dbar ℂ (rf8_fibre R.C t) (F + P) ⟨y, v⟩ = b66g_gamma R t ρ s ⟨y, v⟩)
    (hFnear : ∀ᶠ y in 𝓝 y₀, ∀ v : ℂ,
      b4c_dbar ℂ (rf8_fibre R.C t) F ⟨y, v⟩ = b66g_gamma R t ρ s ⟨y, v⟩)
    (hPg : P =ᶠ[𝓝 y₀] fun y => ∑ n, c n /
        RiemannRochAna_coordinate (Module.finrank_self ℂ) y₀ y ^ ((n : ℕ) + 1))
    {η : b66g_Coeff R} (hη : η ∈ b66g_forms R t 1) :
    TauCeti.Contour.residue (fun z =>
      (b66g_tau R t ρ s y₀.val - (F + P)) (b66g_pt R t ((R.atlas.A y₀.val).symm (t.val, z)).2) *
        b66g_coef R t η y₀.val z) (R.atlas.A y₀.val y₀.val).2 =
      -∑ n, c n * TauCeti.Contour.residue (fun τ =>
        HurwitzPrymRR_loc (Module.finrank_self ℂ) (b66g_toForm R t η) y₀ τ / τ ^ ((n : ℕ) + 1)) 0 := by
  have hE : Module.finrank ℂ ℂ = 1 := Module.finrank_self ℂ
  set a := y₀.val
  have ha : y₀.val ∈ (R.atlas.A a).source := (R.atlas.hA a).1
  obtain ⟨hΦ, hΦd, hΦ0⟩ := b66g_chartPhi R t y₀
  set e := extChartAt 𝓘(ℂ, ℂ) y₀
  set c₀ := b4cov_lineEquiv (Module.finrank_self ℂ) 1
  set Φ := fun τ => (b66g_slice R t a ∘ e.symm) (e y₀ + τ * c₀)
  have hsm := b66g_split_of_ml R t ρ hρ hs y₀ F P N c hF hP hFP hFnear hPg
  have hdom := b66g_slice_domain R t a y₀ ha
  have hm := hsm.1 a _ hdom
  have hQ := (b66g_forms_spec R t 1 hη).1 a _ hdom
  have hf : MeromorphicAt (fun z => (b66g_tau R t ρ s a - (F + P))
      (b66g_pt R t ((R.atlas.A a).symm (t.val, z)).2) * b66g_coef R t η a z) (Φ 0) := by
    rw [hΦ0]
    exact hm.mul hQ.meromorphicAt
  rw [← hΦ0, ← b66g_residue_comp hΦ hΦd hf]
  set L := HurwitzPrymRR_loc hE (b66g_toForm R t η) y₀
  have hL : AnalyticAt ℂ L 0 :=
    RiemannRochAna_hol_loc_analytic hE ⟨b66g_toForm R t η, b66g_toForm_mem R t hη⟩ y₀
  have hLeq : L =ᶠ[𝓝[≠] 0] fun τ => b66g_coef R t η a (Φ τ) * deriv Φ τ := by
    have h := b66g_cform_loc R t ∅ (b66g_coef R t η) (b66g_coef_law R t hη) y₀
    rwa [b66g_cform_coef] at h
  have hx₀e : y₀ ∈ e.source := mem_extChartAt_source y₀
  have hex : e y₀ ∈ e.target := e.map_source hx₀e
  have hsc : Tendsto (fun τ : ℂ => e y₀ + τ * c₀) (𝓝 0) (𝓝 (e y₀)) := by
    have : Continuous (fun τ : ℂ => e y₀ + τ * c₀) := by fun_prop
    simpa using this.tendsto 0
  have hsymc : Tendsto (fun τ : ℂ => e.symm (e y₀ + τ * c₀)) (𝓝 0) (𝓝 y₀) := by
    have := (continuousAt_extChartAt_symm'' hex).tendsto.comp hsc
    rwa [e.left_inv hx₀e] at this
  have hAτ : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (b66g_tau R t ρ s a - F) y₀ :=
    b66g_tauF_holo R t ρ hρ hs y₀ F hF hFnear a ha
  have hA : AnalyticAt ℂ (fun τ => (b66g_tau R t ρ s a - F) (e.symm (e y₀ + τ * c₀))) 0 := by
    have hsym : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω e.symm (e y₀) :=
      (contMDiffOn_extChartAt_symm y₀ (e y₀) hex).contMDiffAt (extChartAt_target_mem_nhds' hex)
    have h1 : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (b66g_tau R t ρ s a - F) (e.symm (e y₀)) := by
      rw [e.left_inv hx₀e]
      exact hAτ
    have h2 := (h1.comp (e y₀) hsym)
    have h3 : AnalyticAt ℂ ((b66g_tau R t ρ s a - F) ∘ e.symm) (e y₀) :=
      (contMDiffAt_iff_contDiffAt.mp h2).analyticAt
    have hsa : AnalyticAt ℂ (fun σ : ℂ => e y₀ + σ * c₀) 0 := by fun_prop
    have h4 : AnalyticAt ℂ ((b66g_tau R t ρ s a - F) ∘ e.symm) ((fun σ : ℂ => e y₀ + σ * c₀) 0) := by
      simpa using h3
    exact AnalyticAt.comp (f := fun σ : ℂ => e y₀ + σ * c₀) h4 hsa
  have hcl : ∀ᶠ τ in 𝓝 (0 : ℂ), e y₀ + τ * c₀ ∈ e.target ∧
      e.symm (e y₀ + τ * c₀) ∈ {y : rf8_fibre R.C t | y.val ∈ (R.atlas.A a).source} ∧
      P (e.symm (e y₀ + τ * c₀)) = ∑ n, c n / RiemannRochAna_coordinate hE y₀
        (e.symm (e y₀ + τ * c₀)) ^ ((n : ℕ) + 1) :=
    (hsc.eventually (extChartAt_target_mem_nhds' hex)).and
      ((hsymc.eventually ((b66g_open_source R t a).mem_nhds ha)).and (hsymc.eventually hPg))
  have hclaim : (fun τ => (b66g_tau R t ρ s a - (F + P))
      (b66g_pt R t ((R.atlas.A a).symm (t.val, Φ τ)).2) * b66g_coef R t η a (Φ τ) * deriv Φ τ)
      =ᶠ[𝓝[≠] 0] fun τ => (b66g_tau R t ρ s a - F) (e.symm (e y₀ + τ * c₀)) * L τ -
        ∑ n, c n * (L τ / τ ^ ((n : ℕ) + 1)) := by
    filter_upwards [hLeq, nhdsWithin_le_nhds hcl] with τ h1 ⟨h2, h3, h4⟩
    have hpt : b66g_pt R t ((R.atlas.A a).symm (t.val, Φ τ)).2 = e.symm (e y₀ + τ * c₀) := by
      simp only [Φ, Function.comp_apply]
      rw [b66g_inv_slice R t a _ h3]
      exact b66g_fibre_mk R t _
    have hco : RiemannRochAna_coordinate hE y₀ (e.symm (e y₀ + τ * c₀)) = τ := by
      unfold RiemannRochAna_coordinate
      rw [e.right_inv h2, add_sub_cancel_left, ← b66g_lineEquiv_apply τ]
      exact LinearEquiv.symm_apply_apply _ τ
    rw [hpt, h1]
    simp only [Pi.sub_apply, Pi.add_apply, h4, hco]
    set K := b66g_coef R t η a (Φ τ) * deriv Φ τ
    have hsum : ∑ x, c x * (K / τ ^ ((x : ℕ) + 1)) = (∑ x, c x / τ ^ ((x : ℕ) + 1)) * K := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun x _ => by ring
    rw [mul_assoc, hsum]
    ring
  rw [TauCeti.Contour.residue_congr_nhdsNE hclaim]
  have hm1 : MeromorphicAt (fun τ => (b66g_tau R t ρ s a - F) (e.symm (e y₀ + τ * c₀)) * L τ) 0 :=
    (hA.mul hL).meromorphicAt
  have hmk : ∀ n ∈ (Finset.univ : Finset (Fin N)),
      MeromorphicAt (fun τ => c n * (L τ / τ ^ ((n : ℕ) + 1))) 0 := fun n _ =>
    (MeromorphicAt.const _ 0).mul (hL.meromorphicAt.div (analyticAt_id.meromorphicAt.pow _))
  have hm2 : MeromorphicAt (fun τ => ∑ n, c n * (L τ / τ ^ ((n : ℕ) + 1))) 0 :=
    MeromorphicAt.fun_sum hmk
  rw [show (fun τ => (b66g_tau R t ρ s a - F) (e.symm (e y₀ + τ * c₀)) * L τ -
      ∑ n, c n * (L τ / τ ^ ((n : ℕ) + 1))) =
      (fun τ => (b66g_tau R t ρ s a - F) (e.symm (e y₀ + τ * c₀)) * L τ) -
      (fun τ => ∑ n, c n * (L τ / τ ^ ((n : ℕ) + 1))) from rfl,
    TauCeti.Contour.residue_sub hm1 hm2,
    TauCeti.Contour.residue_eq_zero_of_analyticAt (f := fun τ =>
      (b66g_tau R t ρ s a - F) (e.symm (e y₀ + τ * c₀)) * L τ) (hA.mul hL), zero_sub,
    show (fun τ => ∑ n, c n * (L τ / τ ^ ((n : ℕ) + 1))) =
      ∑ n, (fun τ => c n * (L τ / τ ^ ((n : ℕ) + 1))) by
        funext τ
        rw [Finset.sum_apply],
    TauCeti.Contour.residue_sum _ hmk]
  congr 1
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [TauCeti.Contour.residue_const_mul]

theorem b66g_scalar_split_unique (R : rf8_SharedFamily) (t : b6t_polydisc mr_base)
    (s : b66k_Cochain R) (S S' : Finset R.C) (h h' : b66k_Index R → ℂ → ℂ)
    (hmero : ∀ a z, z ∈ b66k_domain R t a → MeromorphicAt (h a) z)
    (hreg : ∀ a z, z ∈ b66k_domain R t a →
      ((R.atlas.A a).symm (t.val, z)).2 ∉ S → AnalyticAt ℂ (h a) z)
    (hv : ∀ a b x, x ∉ S → (t, x) ∈ (R.atlas.A a).source →
      (t, x) ∈ (R.atlas.A b).source →
      s a b x = h a (R.atlas.A a (t, x)).2 - h b (R.atlas.A b (t, x)).2)
    (hmero' : ∀ a z, z ∈ b66k_domain R t a → MeromorphicAt (h' a) z)
    (hreg' : ∀ a z, z ∈ b66k_domain R t a →
      ((R.atlas.A a).symm (t.val, z)).2 ∉ S' → AnalyticAt ℂ (h' a) z)
    (hv' : ∀ a b x, x ∉ S' → (t, x) ∈ (R.atlas.A a).source →
      (t, x) ∈ (R.atlas.A b).source →
      s a b x = h' a (R.atlas.A a (t, x)).2 - h' b (R.atlas.A b (t, x)).2)
    {η : b66g_Coeff R} (hη : η ∈ b66g_forms R t 1) :
    b66g_residueSum R t S h η = b66g_residueSum R t S' h' η := by
  obtain ⟨hqa, hql, _⟩ := b66g_forms_spec R t 1 hη
  set T := S ∪ S'
  rw [← b66g_residueSum_extend R t S T h hreg hη Finset.subset_union_left,
    ← b66g_residueSum_extend R t S' T h' hreg' hη Finset.subset_union_right,
    ← sub_eq_zero, b66g_residueSum_sub R t T h h' hmero hmero' hη]
  apply b66g_cform_residue_sum R t T
    (fun a z => (h a z - h' a z) * η a ((R.atlas.A a).symm (t.val, z)).2)
  · intro a z hz
    exact ((hmero a z hz).sub (hmero' a z hz)).mul (hqa a z hz).meromorphicAt
  · intro a z hz hT
    have h1 : ((R.atlas.A a).symm (t.val, z)).2 ∉ S := fun h => hT (Finset.mem_union_left _ h)
    have h2 : ((R.atlas.A a).symm (t.val, z)).2 ∉ S' := fun h => hT (Finset.mem_union_right _ h)
    exact ((hreg a z hz h1).sub (hreg' a z hz h2)).mul (hqa a z hz)
  · intro a b x hx ha hb
    have e1 := hv a b x (fun h => hx (Finset.mem_union_left _ h)) ha hb
    have e2 := hv' a b x (fun h => hx (Finset.mem_union_right _ h)) ha hb
    rw [(b66g_chart_slice R t a x ha).2, (b66g_chart_slice R t b x hb).2, hql a b x ha hb, pow_one]
    linear_combination (b66k_vertical R t a b x * η b x) * (e2 - e1)

theorem b66g_scalar_dual (R : rf8_SharedFamily) (t : b6t_polydisc mr_base)
    {s : b66k_Cochain R} (hs : s ∈ b66g_scalarCycles R t) (S : Finset R.C)
    (h : b66k_Index R → ℂ → ℂ)
    (hmero : ∀ a z, z ∈ b66k_domain R t a → MeromorphicAt (h a) z)
    (hreg : ∀ a z, z ∈ b66k_domain R t a →
      ((R.atlas.A a).symm (t.val, z)).2 ∉ S → AnalyticAt ℂ (h a) z)
    (hv : ∀ a b x, x ∉ S → (t, x) ∈ (R.atlas.A a).source →
      (t, x) ∈ (R.atlas.A b).source →
      s a b x = h a (R.atlas.A a (t, x)).2 - h b (R.atlas.A b (t, x)).2)
    (hpair : ∀ η, η ∈ b66g_forms R t 1 → b66g_residueSum R t S h η = 0) :
    ∃ h' : b66k_Index R → ℂ → ℂ, (∀ a, AnalyticOnNhd ℂ (h' a) (b66k_domain R t a)) ∧
      ∀ a b x, (t, x) ∈ (R.atlas.A a).source → (t, x) ∈ (R.atlas.A b).source →
        s a b x = h' a (R.atlas.A a (t, x)).2 - h' b (R.atlas.A b (t, x)).2 := by
  have hE : Module.finrank ℂ ℂ = 1 := Module.finrank_self ℂ
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate (I := 𝓘(ℝ, ℂ))
    (M := rf8_fibre R.C t) isClosed_univ
    (fun c => {y : rf8_fibre R.C t | y.val ∈ (R.atlas.A c).source})
    (fun c => b66g_open_source R t c)
    (fun y _ => mem_iUnion.mpr ⟨y.val, (R.atlas.hA y.val).1⟩)
  obtain ⟨y'⟩ : Nonempty (rf8_fibre R.C t) := inferInstance
  set x₀ := y'.val.2
  set y₀ := b66g_pt R t x₀
  obtain ⟨F, P, N, c, hF, hP, hFP, hFnear, hPg, hdual⟩ :=
    b66g_mittagLeffler_dual (b66g_gamma R t ρ s) (b66g_gamma_mem R t ρ hρ hs) y₀
  obtain ⟨hm, han, hsp⟩ := b66g_split_of_ml R t ρ hρ hs y₀ F P N c hF hP hFP hFnear hPg
  have hθ : ∀ θ : b3_HolForm ℂ (rf8_fibre R.C t), ∑ n, c n * TauCeti.Contour.residue (fun τ =>
      HurwitzPrymRR_loc hE θ y₀ τ / τ ^ ((n : ℕ) + 1)) 0 = 0 := by
    intro θ
    set η := b66g_ofForm R t θ.1
    have hη : η ∈ b66g_forms R t 1 := b66g_ofForm_mem R t θ.2
    have hθη : b66g_toForm R t η = θ.1 := b66g_toForm_ofForm R t θ.2.2
    have h1 := hpair η hη
    rw [b66g_scalar_split_unique R t s S {x₀} h _ hmero hreg hv (hm)
      (fun a z hz hS => han a z hz (fun h => hS (Finset.mem_singleton.mpr h))) (fun a b x _ ha hb => hsp a b x ha hb) hη] at h1
    have h2 := b66g_residue_at_pole R t ρ hρ hs y₀ F P N c hF hP hFP hFnear hPg hη
    rw [hθη] at h2
    have h3 : b66g_residueSum R t {x₀} (fun a w =>
        (b66g_tau R t ρ s a - (F + P)) (b66g_pt R t ((R.atlas.A a).symm (t.val, w)).2)) η =
        TauCeti.Contour.residue (fun z =>
          (b66g_tau R t ρ s y₀.val - (F + P)) (b66g_pt R t ((R.atlas.A y₀.val).symm (t.val, z)).2) *
          b66g_coef R t η y₀.val z) (R.atlas.A y₀.val y₀.val).2 := Finset.sum_singleton _ _
    rw [h3, h2, neg_eq_zero] at h1
    exact h1
  obtain ⟨G, hG, hFG⟩ := hdual hθ
  set H : b66k_Index R → rf8_fibre R.C t → ℂ := fun a => b66g_tau R t ρ s a - (F + G)
  have hH : ∀ a y, y.val ∈ (R.atlas.A a).source → ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (H a) y := by
    intro a y hy
    apply RiemannRochAna_analyticAt_of_dbar_germ hE _ y
    filter_upwards [(b66g_open_source R t a).mem_nhds hy] with y' h1
    have hτ := b66g_tau_smooth R t ρ hρ hs a y' h1
    have hFG' : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (F + G) y' := (hF y').add (hG y')
    refine ⟨hτ.sub hFG', fun v => ?_⟩
    rw [RiemannRochAna_dbar_sub_at _ _ y' (hτ.mdifferentiableAt (by simp))
      (hFG'.mdifferentiableAt (by simp)) v, hFG,
      ← (b66g_gamma_local R t ρ hρ hs a y' h1).self_of_nhds v, sub_self]
  refine ⟨fun a w => H a (b66g_pt R t ((R.atlas.A a).symm (t.val, w)).2), fun a z hz => ?_,
    fun a b x ha hb => ?_⟩
  · apply b66g_coord_analytic R t (H a) a z hz
    apply hH a
    change (t, ((R.atlas.A a).symm (t.val, z)).2) ∈ (R.atlas.A a).source
    rw [b66k_inverse_slice R t a z hz]
    exact (R.atlas.A a).map_target hz
  · simp only
    rw [(b66g_chart_slice R t a x ha).2, (b66g_chart_slice R t b x hb).2]
    have := b66g_tau_sub R t ρ hρ hs a b (b66g_pt R t x) ha hb
    simp only [H, Pi.sub_apply, Pi.add_apply]
    change _ = s a b x at this
    linear_combination -this

end B66gScalarDuality
end B66gScalarDualityAll

section B66gNormalForms

/-- Pointwise removal of removable singularities. -/
def b66g_nf (f : ℂ → ℂ) : ℂ → ℂ := fun z => toMeromorphicNFAt f z z

theorem b66g_nf_eq {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z) : b66g_nf f z = f z := by
  unfold b66g_nf
  rw [toMeromorphicNFAt_eq_self.mpr hf.meromorphicNFAt]

theorem b66g_nf_analytic {f : ℂ → ℂ} {z₀ : ℂ} (hf : MeromorphicAt f z₀)
    (hnn : 0 ≤ meromorphicOrderAt f z₀) : AnalyticAt ℂ (b66g_nf f) z₀ := by
  have hg := hf.meromorphicOrderAt_nonneg_iff_analyticAt_toMeromorphicNFAt.mp hnn
  apply hg.congr
  have hev : ∀ᶠ z in 𝓝[≠] z₀, AnalyticAt ℂ f z := hf.eventually_analyticAt
  filter_upwards [eventually_nhdsWithin_iff.mp hev] with z hz
  by_cases hzz : z = z₀
  · subst hzz
    rfl
  · rw [b66g_nf_eq (hz hzz)]
    exact (hf.eqOn_compl_singleton_toMeromorphicNFAt hzz).symm

theorem b66g_nf_eventually {f : ℂ → ℂ} {z₀ : ℂ} (hf : MeromorphicAt f z₀) :
    ∀ᶠ z in 𝓝[≠] z₀, b66g_nf f z = f z := by
  filter_upwards [hf.eventually_analyticAt] with z hz
  exact b66g_nf_eq hz

theorem b66g_eq_of_nhdsNE {f g : ℂ → ℂ} {z : ℂ} (hf : ContinuousAt f z) (hg : ContinuousAt g z)
    (h : f =ᶠ[𝓝[≠] z] g) : f z = g z :=
  tendsto_nhds_unique (hf.tendsto.mono_left nhdsWithin_le_nhds)
    ((hg.tendsto.mono_left nhdsWithin_le_nhds).congr' h.symm)

theorem b66g_xa_inj (R : rf8_SharedFamily) (t : b6t_polydisc mr_base)
    (a : b66k_Index R) (z : ℂ) (hz : z ∈ b66k_domain R t a) :
    ∀ᶠ w in 𝓝 z, ((R.atlas.A a).symm (t.val, w)).2 = ((R.atlas.A a).symm (t.val, z)).2 → w = z := by
  have hopen : IsOpen (b66k_domain R t a) :=
    (R.atlas.A a).open_target.preimage (continuous_const.prodMk continuous_id)
  filter_upwards [hopen.mem_nhds hz] with w hw hwx
  have h1 := (b66g_inv_point R t a w hw).2
  have h2 := (b66g_inv_point R t a z hz).2
  rw [hwx, h2] at h1
  exact (congrArg Prod.snd h1).symm

theorem b66g_xa_continuous (R : rf8_SharedFamily) (t : b6t_polydisc mr_base)
    (a : b66k_Index R) (z : ℂ) (hz : z ∈ b66k_domain R t a) :
    ContinuousAt (fun w => ((R.atlas.A a).symm (t.val, w)).2) z :=
  continuous_snd.continuousAt.comp (((R.atlas.A a).continuousAt_symm hz).comp
    (continuous_const.prodMk continuous_id).continuousAt)

theorem b66g_avoid (R : rf8_SharedFamily) (t : b6t_polydisc mr_base)
    (a : b66k_Index R) (z : ℂ) (hz : z ∈ b66k_domain R t a) (S : Finset R.C) :
    ∀ᶠ w in 𝓝[≠] z, ((R.atlas.A a).symm (t.val, w)).2 ∉ S := by
  set x := ((R.atlas.A a).symm (t.val, z)).2
  have hcl : IsClosed (↑(S.erase x) : Set R.C) := (S.erase x).finite_toSet.isClosed
  have h1 : ∀ᶠ w in 𝓝 z, ((R.atlas.A a).symm (t.val, w)).2 ∉ (↑(S.erase x) : Set R.C) :=
    (b66g_xa_continuous R t a z hz).eventually
      (hcl.isOpen_compl.mem_nhds (by
        intro h
        exact (Finset.mem_erase.mp (Finset.mem_coe.mp h)).1 rfl))
  filter_upwards [nhdsWithin_le_nhds h1, nhdsWithin_le_nhds (b66g_xa_inj R t a z hz),
    self_mem_nhdsWithin] with w hw1 hw2 hw3 hS
  by_cases hwx : ((R.atlas.A a).symm (t.val, w)).2 = x
  · exact hw3 (hw2 hwx)
  · exact hw1 (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hwx, hS⟩))

theorem b66g_trans_tendsto (R : rf8_SharedFamily) (t : b6t_polydisc mr_base)
    (a b : b66k_Index R) (z : ℂ) (hz : z ∈ b66k_refinementDomain R t 1 a b) :
    Tendsto (fun w => b66k_transition R a b (t.val, w)) (𝓝[≠] z)
      (𝓝[≠] (b66k_transition R a b (t.val, z))) := by
  obtain ⟨_, _, hTa, _⟩ := b66g_transition_mem R t a b z hz
  apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
  · exact hTa.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  · have hxb : (t, ((R.atlas.A a).symm (t.val, z)).2) ∈ (R.atlas.A b).source := by
      have := hz.2
      rwa [one_smul] at this
    filter_upwards [nhdsWithin_le_nhds (b66g_overlap_eventually R t a b z hz),
      nhdsWithin_le_nhds (b66g_xa_inj R t a z hz.1), self_mem_nhdsWithin]
      with w ⟨hmem, _, h2⟩ hi hwz hT
    apply hwz
    apply hi
    rw [← h2, b66g_trans_point R t a b z hz.1] at hT
    have hpar1 := b66g_chart_slice R t b _ hmem.2
    have hpar2 := b66g_chart_slice R t b _ hxb
    have := (R.atlas.A b).injOn hmem.2 hxb (by rw [hpar1.1, hpar2.1, hT])
    exact (Prod.ext_iff.mp this).2

theorem b66g_forms_ext (R : rf8_SharedFamily) (t : b6t_polydisc mr_base) {m : ℕ}
    {q q' : b66g_Coeff R} (hq : q ∈ b66g_forms R t m) (hq' : q' ∈ b66g_forms R t m)
    (h : ∀ a z, z ∈ b66k_domain R t a → b66g_coef R t q a =ᶠ[𝓝[≠] z] b66g_coef R t q' a) :
    q = q' := by
  funext a x
  by_cases hx : (t, x) ∈ (R.atlas.A a).source
  · have hdom : (R.atlas.A a (t, x)).2 ∈ b66k_domain R t a := by
      change (t.val, (R.atlas.A a (t, x)).2) ∈ (R.atlas.A a).target
      rw [← (b66g_chart_slice R t a x hx).1]
      exact (R.atlas.A a).map_source hx
    have e := b66g_eq_of_nhdsNE ((b66g_forms_spec R t m hq).1 a _ hdom).continuousAt
      ((b66g_forms_spec R t m hq').1 a _ hdom).continuousAt (h a _ hdom)
    change q a ((R.atlas.A a).symm (t.val, (R.atlas.A a (t, x)).2)).2 =
      q' a ((R.atlas.A a).symm (t.val, (R.atlas.A a (t, x)).2)).2 at e
    rwa [(b66g_chart_slice R t a x hx).2] at e
  · rw [(b66g_forms_spec R t m hq).2.2 a x hx, (b66g_forms_spec R t m hq').2.2 a x hx]

theorem b66g_normalize_form (R : rf8_SharedFamily) (t : b6t_polydisc mr_base) (m : ℕ)
    (S : Finset R.C) (C : b66k_Index R → ℂ → ℂ)
    (hmero : ∀ a z, z ∈ b66k_domain R t a → MeromorphicAt (C a) z)
    (hnn : ∀ a z, z ∈ b66k_domain R t a → 0 ≤ meromorphicOrderAt (C a) z)
    (hlaw : ∀ a b x, x ∉ S → (t, x) ∈ (R.atlas.A a).source →
      (t, x) ∈ (R.atlas.A b).source →
      C a (R.atlas.A a (t, x)).2 = b66k_vertical R t a b x ^ m * C b (R.atlas.A b (t, x)).2) :
    ∃ q ∈ b66g_forms R t m, ∀ a z, z ∈ b66k_domain R t a → b66g_coef R t q a z = b66g_nf (C a) z := by
  set q : b66g_Coeff R := fun a x =>
    if (t, x) ∈ (R.atlas.A a).source then b66g_nf (C a) (R.atlas.A a (t, x)).2 else 0
  have hcoef : ∀ a z, z ∈ b66k_domain R t a → b66g_coef R t q a z = b66g_nf (C a) z := by
    intro a z hz
    have hp := b66g_inv_point R t a z hz
    simp only [b66g_coef, q, ite_eq_left hp.1, hp.2]
  have hopen : ∀ a, IsOpen (b66k_domain R t a) := fun a =>
    (R.atlas.A a).open_target.preimage (continuous_const.prodMk continuous_id)
  refine ⟨q, Submodule.subset_span ⟨fun a z hz => ?_, fun a b x ha hb => ?_, fun a x hx => ?_⟩,
    hcoef⟩
  · apply (b66g_nf_analytic (hmero a z hz) (hnn a z hz)).congr
    filter_upwards [(hopen a).mem_nhds hz] with w hw
    exact (hcoef a w hw).symm
  · set z := (R.atlas.A a (t, x)).2
    have hz : z ∈ b66k_refinementDomain R t 1 a b :=
      b66g_refinement_point R t 1 a b x ha (by rwa [one_smul])
    obtain ⟨_, hTd, hTa, hDa⟩ := b66g_transition_mem R t a b z hz
    have hxz : ((R.atlas.A a).symm (t.val, z)).2 = x := (b66g_chart_slice R t a x ha).2
    have hTz : b66k_transition R a b (t.val, z) = (R.atlas.A b (t, x)).2 := by
      rw [b66g_trans_point R t a b z hz.1, hxz]
    have hDz : fderiv ℂ (b66k_transition R a b) (t.val, z) (0, 1) = b66k_vertical R t a b x := by
      rw [← b66g_vertical_eq_D R t a b z hz.1, hxz]
    have hFa := b66g_nf_analytic (hmero a z hz.1) (hnn a z hz.1)
    have hnb := b66g_nf_analytic (hmero b _ hTd) (hnn b _ hTd)
    have hFb : AnalyticAt ℂ (fun w => fderiv ℂ (b66k_transition R a b) (t.val, w) (0, 1) ^ m *
        b66g_nf (C b) (b66k_transition R a b (t.val, w))) z :=
      (hDa.pow m).mul (AnalyticAt.comp (f := fun w => b66k_transition R a b (t.val, w)) hnb hTa)
    have he := b66g_eq_of_nhdsNE hFa.continuousAt hFb.continuousAt (by
      filter_upwards [b66g_nf_eventually (hmero a z hz.1),
        (b66g_trans_tendsto R t a b z hz).eventually (b66g_nf_eventually (hmero b _ hTd)),
        b66g_avoid R t a z hz.1 S,
        nhdsWithin_le_nhds (b66g_overlap_eventually R t a b z hz)] with w h1 h2 h3 ⟨hmem, h4, h5⟩
      rw [h1, h2]
      have hl := hlaw a b _ h3 hmem.1 hmem.2
      rw [h4, h5] at hl
      rw [hl]
      unfold b66k_vertical
      rw [h4])
    simp only [q, ite_eq_left ha, ite_eq_left hb]
    rw [he, hDz, hTz]
  · simp only [q, ite_eq_right hx]

end B66gNormalForms
section B66gRiemannRochBridge

theorem b66g_chartPhiA (R : rf8_SharedFamily) (t : b6t_polydisc mr_base)
    (y : rf8_fibre R.C t) (a : b66k_Index R) (hya : y.val ∈ (R.atlas.A a).source) :
    AnalyticAt ℂ (fun τ => (b66g_slice R t a ∘ (extChartAt 𝓘(ℂ, ℂ) y).symm)
      (extChartAt 𝓘(ℂ, ℂ) y y + τ * b4cov_lineEquiv (Module.finrank_self ℂ) 1)) 0 ∧
    deriv (fun τ => (b66g_slice R t a ∘ (extChartAt 𝓘(ℂ, ℂ) y).symm)
      (extChartAt 𝓘(ℂ, ℂ) y y + τ * b4cov_lineEquiv (Module.finrank_self ℂ) 1)) 0 ≠ 0 ∧
    (fun τ => (b66g_slice R t a ∘ (extChartAt 𝓘(ℂ, ℂ) y).symm)
      (extChartAt 𝓘(ℂ, ℂ) y y + τ * b4cov_lineEquiv (Module.finrank_self ℂ) 1)) 0 =
      (R.atlas.A a y.val).2 := by
  set e := extChartAt 𝓘(ℂ, ℂ) y
  set c₀ := b4cov_lineEquiv (Module.finrank_self ℂ) 1
  set hh := b66g_slice R t a ∘ e.symm
  have hc₀ : c₀ ≠ 0 := by
    intro h0
    have := (b4cov_lineEquiv (Module.finrank_self ℂ)).injective (h0.trans (map_zero _).symm)
    exact one_ne_zero this
  obtain ⟨hhan, hhd, _⟩ := b66g_slice_chart R t a y y (mem_extChartAt_source y) hya
  have hs : HasDerivAt (fun σ : ℂ => e y + σ * c₀) c₀ 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).mul_const c₀).const_add (e y)
  have hsa : AnalyticAt ℂ (fun σ : ℂ => e y + σ * c₀) 0 := by fun_prop
  have hh0 : (fun σ : ℂ => e y + σ * c₀) 0 = e y := by simp
  have hhan' : AnalyticAt ℂ hh ((fun σ : ℂ => e y + σ * c₀) 0) := by
    rw [hh0]
    exact hhan
  refine ⟨AnalyticAt.comp (f := fun σ : ℂ => e y + σ * c₀) hhan' hsa, ?_, ?_⟩
  · change deriv (hh ∘ fun σ : ℂ => e y + σ * c₀) 0 ≠ 0
    rw [(hhan'.differentiableAt.hasDerivAt.comp 0 hs).deriv]
    simp only [zero_mul, add_zero]
    exact mul_ne_zero hhd hc₀
  · simp only [hh, zero_mul, add_zero, Function.comp_apply,
      e.left_inv (mem_extChartAt_source y)]
    rfl

theorem b66g_centred_retained (R : rf8_SharedFamily) (t : b6t_polydisc mr_base)
    (H : rf8_fibre R.C t → ℂ) (y : rf8_fibre R.C t) (a : b66k_Index R)
    (hya : y.val ∈ (R.atlas.A a).source) :
    (fun τ => H ((extChartAt 𝓘(ℂ, ℂ) y).symm (extChartAt 𝓘(ℂ, ℂ) y y +
        b4cov_lineEquiv (Module.finrank_self ℂ) τ))) =ᶠ[𝓝 0]
      (fun w => H (b66g_pt R t ((R.atlas.A a).symm (t.val, w)).2)) ∘
        (fun τ => (b66g_slice R t a ∘ (extChartAt 𝓘(ℂ, ℂ) y).symm)
          (extChartAt 𝓘(ℂ, ℂ) y y + τ * b4cov_lineEquiv (Module.finrank_self ℂ) 1)) := by
  set e := extChartAt 𝓘(ℂ, ℂ) y
  set c₀ := b4cov_lineEquiv (Module.finrank_self ℂ) 1
  have hx₀e : y ∈ e.source := mem_extChartAt_source y
  have hex : e y ∈ e.target := e.map_source hx₀e
  have hsc : Tendsto (fun τ : ℂ => e y + τ * c₀) (𝓝 0) (𝓝 (e y)) := by
    have : Continuous (fun τ : ℂ => e y + τ * c₀) := by fun_prop
    simpa using this.tendsto 0
  have hsymc : Tendsto (fun τ : ℂ => e.symm (e y + τ * c₀)) (𝓝 0) (𝓝 y) := by
    have := (continuousAt_extChartAt_symm'' hex).tendsto.comp hsc
    rwa [e.left_inv hx₀e] at this
  filter_upwards [hsymc.eventually ((b66g_open_source R t a).mem_nhds hya)] with τ hτ
  simp only [Function.comp_apply]
  rw [b66g_lineEquiv_apply τ, b66g_inv_slice R t a _ hτ]
  exact congrArg H (b66g_fibre_mk R t _).symm

theorem b66g_scalar_mero_order (R : rf8_SharedFamily) (t : b6t_polydisc mr_base)
    (H : rf8_fibre R.C t → ℂ) (y : rf8_fibre R.C t)
    (hmer : MeromorphicAt (fun τ => H ((extChartAt 𝓘(ℂ, ℂ) y).symm (extChartAt 𝓘(ℂ, ℂ) y y +
        b4cov_lineEquiv (Module.finrank_self ℂ) τ))) 0)
    (a : b66k_Index R) (hya : y.val ∈ (R.atlas.A a).source) :
    MeromorphicAt (fun w => H (b66g_pt R t ((R.atlas.A a).symm (t.val, w)).2))
        (R.atlas.A a y.val).2 ∧
      meromorphicOrderAt (fun w => H (b66g_pt R t ((R.atlas.A a).symm (t.val, w)).2))
        (R.atlas.A a y.val).2 =
      meromorphicOrderAt (fun τ => H ((extChartAt 𝓘(ℂ, ℂ) y).symm (extChartAt 𝓘(ℂ, ℂ) y y +
        b4cov_lineEquiv (Module.finrank_self ℂ) τ))) 0 := by
  obtain ⟨hΦ, hΦd, hΦ0⟩ := b66g_chartPhiA R t y a hya
  have he := b66g_centred_retained R t H y a hya
  rw [← hΦ0]
  refine ⟨(meromorphicAt_comp_iff_of_deriv_ne_zero hΦ hΦd).mp
    (hmer.congr (he.filter_mono nhdsWithin_le_nhds)), ?_⟩
  rw [meromorphicOrderAt_congr (he.filter_mono nhdsWithin_le_nhds),
    meromorphicOrderAt_comp_of_deriv_ne_zero hΦ hΦd]

theorem b66g_coef_order_chart (R : rf8_SharedFamily) (t : b6t_polydisc mr_base) {m : ℕ}
    {q : b66g_Coeff R} (hq : q ∈ b66g_forms R t m) (a : b66k_Index R) (z : ℂ)
    (hz : z ∈ b66k_domain R t a) :
    meromorphicOrderAt (b66g_coef R t q a) z =
      meromorphicOrderAt (b66g_coef R t q (t, ((R.atlas.A a).symm (t.val, z)).2))
        (R.atlas.A (t, ((R.atlas.A a).symm (t.val, z)).2)
          (t, ((R.atlas.A a).symm (t.val, z)).2)).2 := by
  set x := ((R.atlas.A a).symm (t.val, z)).2
  set c : b66k_Index R := (t, x)
  have hc : (t, x) ∈ (R.atlas.A c).source := (R.atlas.hA c).1
  have hxa := (b66g_inv_point R t a z hz).1
  have hz' : z ∈ b66k_refinementDomain R t 1 a c := ⟨hz, by rw [one_smul]; exact hc⟩
  obtain ⟨hTm, hTd, hTa, hDa⟩ := b66g_transition_mem R t a c z hz'
  have hopen : IsOpen (b66k_domain R t a) :=
    (R.atlas.A a).open_target.preimage (continuous_const.prodMk continuous_id)
  have hev : b66g_coef R t q a =ᶠ[𝓝 z] fun w =>
      fderiv ℂ (b66k_transition R a c) (t.val, w) (0, 1) ^ m *
        b66g_coef R t q c (b66k_transition R a c (t.val, w)) := by
    filter_upwards [b66g_overlap_eventually R t a c z hz', hopen.mem_nhds hz] with w ⟨hmem, _, _⟩ hw
    simp only [b66g_coef]
    rw [(b66g_trans_inv R t a c w hw hmem.2).2, ← b66g_vertical_eq_D R t a c w hw]
    exact (b66g_forms_spec R t m hq).2.1 a c _ hmem.1 hmem.2
  have hD0 : fderiv ℂ (b66k_transition R a c) (t.val, z) (0, 1) ≠ 0 := by
    rw [← b66g_vertical_eq_D R t a c z hz]
    exact b66g_vertical_ne R t a c x hxa hc
  have hTd' : deriv (fun w => b66k_transition R a c (t.val, w)) z ≠ 0 := by
    rw [(b66g_transition_hasDerivAt R t a c z hTm).deriv]
    exact hD0
  have hDm : AnalyticAt ℂ (fun w => fderiv ℂ (b66k_transition R a c) (t.val, w) (0, 1) ^ m) z :=
    hDa.pow m
  rw [meromorphicOrderAt_congr (hev.filter_mono nhdsWithin_le_nhds),
    show (fun w => fderiv ℂ (b66k_transition R a c) (t.val, w) (0, 1) ^ m *
        b66g_coef R t q c (b66k_transition R a c (t.val, w))) =
      (fun w => fderiv ℂ (b66k_transition R a c) (t.val, w) (0, 1) ^ m) *
        (b66g_coef R t q c ∘ fun w => b66k_transition R a c (t.val, w)) from rfl,
    meromorphicOrderAt_mul_of_ne_zero hDm (pow_ne_zero m hD0),
    meromorphicOrderAt_comp_of_deriv_ne_zero hTa hTd', b66g_trans_point R t a c z hz]

theorem b66g_divForm_apply (R : rf8_SharedFamily) (t : b6t_polydisc mr_base)
    (w : TangentBundle 𝓘(ℂ, ℂ) (rf8_fibre R.C t) → ℂ)
    (hfin : (Function.support (b4c_ordForm (hE := Module.finrank_self ℂ) w)).Finite)
    (y : rf8_fibre R.C t) :
    b4c_divForm (hE := Module.finrank_self ℂ) w y = b4c_ordForm (hE := Module.finrank_self ℂ) w y := by
  unfold b4c_divForm
  simp only [hfin, ↓reduceDIte]
  rfl

/-- Quadratic coefficients `f · q₀²` of a Riemann–Roch section. -/
def b66g_rrCoef (R : rf8_SharedFamily) (t : b6t_polydisc mr_base) (q₀ : b66g_Coeff R)
    (D : rf8_fibre R.C t →₀ ℤ) (g : b4c_L (E := ℂ) D) (a : b66k_Index R) (z : ℂ) : ℂ :=
  RiemannRochAna_L_scalarLinear D g (b66g_pt R t ((R.atlas.A a).symm (t.val, z)).2) *
    b66g_coef R t q₀ a z ^ 2

theorem b66g_ordForm_toForm (R : rf8_SharedFamily) (t : b6t_polydisc mr_base)
    {q₀ : b66g_Coeff R} (hq₀ : q₀ ∈ b66g_forms R t 1) (y : rf8_fibre R.C t) :
    b4c_ordForm (hE := Module.finrank_self ℂ) (b66g_toForm R t q₀) y = b66g_ord R t q₀ y := by
  change (meromorphicOrderAt (HurwitzPrymRR_loc (Module.finrank_self ℂ)
    (b66g_toForm R t q₀) y) 0).untop₀ = _
  rw [← b66g_cform_coef, b66g_cform_order R t ∅ _ (b66g_coef_law R t hq₀) y]
  rfl

theorem b66g_toForm_mero (R : rf8_SharedFamily) (t : b6t_polydisc mr_base)
    {q₀ : b66g_Coeff R} (hq₀ : q₀ ∈ b66g_forms R t 1) :
    b4c_IsMeroForm (Module.finrank_self ℂ) (b66g_toForm R t q₀) := by
  rw [← b66g_cform_coef]
  exact b66g_cform_mero R t ∅ _ (fun a z hz => ((b66g_forms_spec R t 1 hq₀).1 a z hz).meromorphicAt)
    (b66g_coef_law R t hq₀)

theorem b66g_rrCoef_spec (R : rf8_SharedFamily) (t : b6t_polydisc mr_base)
    {q₀ : b66g_Coeff R} (hq₀ : q₀ ∈ b66g_forms R t 1) (hq₀0 : q₀ ≠ 0)
    (D : rf8_fibre R.C t →₀ ℤ) (hD : ∀ y, D y = 2 * b66g_ord R t q₀ y)
    (g : b4c_L (E := ℂ) D) (a : b66k_Index R) (z : ℂ) (hz : z ∈ b66k_domain R t a) :
    MeromorphicAt (b66g_rrCoef R t q₀ D g a) z ∧
      0 ≤ meromorphicOrderAt (b66g_rrCoef R t q₀ D g a) z := by
  have hE : Module.finrank ℂ ℂ = 1 := Module.finrank_self ℂ
  have hp := b66g_inv_point R t a z hz
  have hya : (b66g_pt R t ((R.atlas.A a).symm (t.val, z)).2).val ∈ (R.atlas.A a).source := hp.1
  have hyz : (R.atlas.A a (b66g_pt R t ((R.atlas.A a).symm (t.val, z)).2).val).2 = z := by
    change (R.atlas.A a (t, ((R.atlas.A a).symm (t.val, z)).2)).2 = z
    rw [hp.2]
  set y := b66g_pt R t ((R.atlas.A a).symm (t.val, z)).2
  obtain ⟨hm, hord⟩ := b66g_scalar_mero_order R t (RiemannRochAna_L_scalarLinear D g) y
    (RiemannRochAna_L_scalar_meromorphic hE D g y) a hya
  have hbound := RiemannRochAna_L_scalar_order_bound hE D g y
  rw [hyz] at hm hord
  have hQ := (b66g_forms_spec R t 1 hq₀).1 a z hz
  have hQord : meromorphicOrderAt (b66g_coef R t q₀ a) z = (b66g_ord R t q₀ y : WithTop ℤ) := by
    rw [b66g_coef_order_chart R t hq₀ a z hz]
    exact b66g_ord_eq R t hq₀ hq₀0 y
  have hprod : b66g_rrCoef R t q₀ D g a = (fun w => RiemannRochAna_L_scalarLinear D g
      (b66g_pt R t ((R.atlas.A a).symm (t.val, w)).2)) * b66g_coef R t q₀ a ^ 2 := by
    funext w
    simp only [b66g_rrCoef, Pi.mul_apply, Pi.pow_apply]
  have hQm : MeromorphicAt (b66g_coef R t q₀ a) z := hQ.meromorphicAt
  rw [hprod]
  refine ⟨hm.mul (hQm.pow 2), ?_⟩
  rw [meromorphicOrderAt_mul hm (hQm.pow 2), meromorphicOrderAt_pow hQm, hQord, hord]
  rw [hD y] at hbound
  rcases eq_or_ne (meromorphicOrderAt (fun τ => RiemannRochAna_L_scalarLinear D g
      ((extChartAt 𝓘(ℂ, ℂ) y).symm (extChartAt 𝓘(ℂ, ℂ) y y +
        b4cov_lineEquiv (Module.finrank_self ℂ) τ))) 0) ⊤ with htop | htop
  · rw [htop, WithTop.top_add]
    exact le_top
  · obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp htop
    rw [← hn] at hbound ⊢
    have h1 : -(2 * b66g_ord R t q₀ y) ≤ n := by exact_mod_cast hbound
    have h2 : ((2 : ℕ) : WithTop ℤ) * (b66g_ord R t q₀ y : WithTop ℤ) =
        ((2 * b66g_ord R t q₀ y : ℤ) : WithTop ℤ) := by norm_cast
    rw [h2, ← WithTop.coe_add]
    exact_mod_cast (by omega : (0 : ℤ) ≤ n + 2 * b66g_ord R t q₀ y)

theorem b66g_rrCoef_law (R : rf8_SharedFamily) (t : b6t_polydisc mr_base)
    {q₀ : b66g_Coeff R} (hq₀ : q₀ ∈ b66g_forms R t 1)
    (D : rf8_fibre R.C t →₀ ℤ) (g : b4c_L (E := ℂ) D) :
    ∀ a b x, x ∉ (∅ : Finset R.C) → (t, x) ∈ (R.atlas.A a).source →
      (t, x) ∈ (R.atlas.A b).source →
      b66g_rrCoef R t q₀ D g a (R.atlas.A a (t, x)).2 =
        b66k_vertical R t a b x ^ 2 * b66g_rrCoef R t q₀ D g b (R.atlas.A b (t, x)).2 := by
  intro a b x _ ha hb
  simp only [b66g_rrCoef, b66g_coef]
  rw [(b66g_chart_slice R t a x ha).2, (b66g_chart_slice R t b x hb).2,
    (b66g_forms_spec R t 1 hq₀).2.1 a b x ha hb, pow_one]
  ring

theorem b66g_zero_off_finite (R : rf8_SharedFamily) (t : b6t_polydisc mr_base)
    (H : rf8_fibre R.C t → ℂ) (h : ∀ y, ∀ᶠ y' in 𝓝[≠] y, H y' = 0) :
    ∃ F : Finset (rf8_fibre R.C t), ∀ y, y ∉ F → H y = 0 := by
  have h' : ∀ y, ∃ W ∈ 𝓝 y, ∀ y' ∈ W, y' ≠ y → H y' = 0 := by
    intro y
    have := eventually_nhdsWithin_iff.mp (h y)
    exact ⟨_, this, fun y' hy' hne => hy' hne⟩
  choose W hW hz using h'
  obtain ⟨T, hT⟩ := isCompact_univ.elim_nhds_subcover W (fun y _ => hW y)
  refine ⟨T, fun y hy => ?_⟩
  obtain ⟨y₁, hy₁, hyW⟩ := mem_iUnion₂.mp (hT.2 (mem_univ y))
  exact hz y₁ y hyW (fun h => hy (h ▸ hy₁))

theorem b66g_rr_map (R : rf8_SharedFamily) (t : b6t_polydisc mr_base)
    {q₀ : b66g_Coeff R} (hq₀ : q₀ ∈ b66g_forms R t 1) (hq₀0 : q₀ ≠ 0)
    (D : rf8_fibre R.C t →₀ ℤ) (hD : ∀ y, D y = 2 * b66g_ord R t q₀ y) :
    ∃ Ψ : b4c_L (E := ℂ) D →ₗ[ℂ] b66g_forms R t 2, Function.Injective Ψ := by
  have hE : Module.finrank ℂ ℂ = 1 := Module.finrank_self ℂ
  have hn : ∀ g : b4c_L (E := ℂ) D, ∃ q ∈ b66g_forms R t 2, ∀ a z, z ∈ b66k_domain R t a →
      b66g_coef R t q a z = b66g_nf (b66g_rrCoef R t q₀ D g a) z := fun g =>
    b66g_normalize_form R t 2 ∅ _ (fun a z hz => (b66g_rrCoef_spec R t hq₀ hq₀0 D hD g a z hz).1)
      (fun a z hz => (b66g_rrCoef_spec R t hq₀ hq₀0 D hD g a z hz).2) (b66g_rrCoef_law R t hq₀ D g)
  choose Q hQm hQc using hn
  have hopen : ∀ a, IsOpen (b66k_domain R t a) := fun a =>
    (R.atlas.A a).open_target.preimage (continuous_const.prodMk continuous_id)
  have hloc : ∀ g a z, z ∈ b66k_domain R t a →
      b66g_coef R t (Q g) a =ᶠ[𝓝[≠] z] b66g_rrCoef R t q₀ D g a := by
    intro g a z hz
    filter_upwards [nhdsWithin_le_nhds ((hopen a).mem_nhds hz),
      b66g_nf_eventually (b66g_rrCoef_spec R t hq₀ hq₀0 D hD g a z hz).1] with w hw h2
    rw [hQc g a w hw, h2]
  refine ⟨⟨⟨fun g => ⟨Q g, hQm g⟩, fun g g' => ?_⟩, fun c g => ?_⟩, fun g g' hgg => ?_⟩
  · apply Subtype.ext
    apply b66g_forms_ext R t (hQm (g + g')) (add_mem (hQm g) (hQm g'))
    intro a z hz
    filter_upwards [hloc (g + g') a z hz, hloc g a z hz, hloc g' a z hz] with w h1 h2 h3
    change _ = b66g_coef R t (Q g) a w + b66g_coef R t (Q g') a w
    rw [h1, h2, h3]
    simp only [b66g_rrCoef, map_add, Pi.add_apply]
    ring
  · apply Subtype.ext
    apply b66g_forms_ext R t (hQm (c • g)) (Submodule.smul_mem _ c (hQm g))
    intro a z hz
    filter_upwards [hloc (c • g) a z hz, hloc g a z hz] with w h1 h2
    change _ = c * b66g_coef R t (Q g) a w
    rw [h1, h2]
    simp only [b66g_rrCoef, map_smul, Pi.smul_apply, smul_eq_mul]
    ring
  · have hQeq : Q g = Q g' := congrArg Subtype.val hgg
    set H := RiemannRochAna_L_scalarLinear D (g - g')
    have hval : ∀ a z, z ∈ b66k_domain R t a →
        ∀ᶠ w in 𝓝[≠] z, H (b66g_pt R t ((R.atlas.A a).symm (t.val, w)).2) = 0 := by
      intro a z hz
      have hQ := (b66g_forms_spec R t 1 hq₀).1 a z hz
      have hne : ∀ᶠ w in 𝓝[≠] z, b66g_coef R t q₀ a w ≠ 0 := by
        rcases hQ.eventually_eq_zero_or_eventually_ne_zero with h0 | h0
        · exfalso
          have htop : meromorphicOrderAt (b66g_coef R t q₀ a) z = ⊤ :=
            meromorphicOrderAt_eq_top_iff.mpr (h0.filter_mono nhdsWithin_le_nhds)
          rw [b66g_coef_order_chart R t hq₀ a z hz] at htop
          exact b66g_coef_order_ne_top R t hq₀ hq₀0 _ htop
        · exact h0
      filter_upwards [hloc g a z hz, hloc g' a z hz, hne] with w h1 h2 h3
      have h4 : b66g_coef R t (Q g) a w = b66g_coef R t (Q g') a w := by rw [hQeq]
      rw [h1, h2] at h4
      simp only [b66g_rrCoef] at h4
      have h5 : (RiemannRochAna_L_scalarLinear D g (b66g_pt R t ((R.atlas.A a).symm (t.val, w)).2) -
          RiemannRochAna_L_scalarLinear D g' (b66g_pt R t ((R.atlas.A a).symm (t.val, w)).2)) *
          b66g_coef R t q₀ a w ^ 2 = 0 := by rw [sub_mul, h4, sub_self]
      have h6 := (mul_eq_zero.mp h5).resolve_right (pow_ne_zero 2 h3)
      simp only [H, map_sub]
      exact sub_eq_zero.mpr (sub_eq_zero.mp h6)
    have hglob : ∀ y, ∀ᶠ y' in 𝓝[≠] y, H y' = 0 := by
      intro y
      set a := y.val
      have ha : y.val ∈ (R.atlas.A a).source := (R.atlas.hA a).1
      have hz := b66g_slice_domain R t a y ha
      have hcont := (b66g_slice_contMDiffAt R t a y ha).continuousAt
      have htend : Tendsto (b66g_slice R t a) (𝓝[≠] y) (𝓝[≠] (b66g_slice R t a y)) := by
        apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
        · exact hcont.tendsto.mono_left nhdsWithin_le_nhds
        · filter_upwards [nhdsWithin_le_nhds ((b66g_open_source R t a).mem_nhds ha),
            self_mem_nhdsWithin] with y' hy' hne heq
          apply hne
          apply Subtype.ext
          apply (R.atlas.A a).injOn hy' ha
          rw [b66g_slice_value R t a y' hy', b66g_slice_value R t a y ha]
          exact congrArg (fun z => (t.val, z)) heq
      filter_upwards [htend.eventually (hval a _ hz),
        nhdsWithin_le_nhds ((b66g_open_source R t a).mem_nhds ha)] with y' h1 h2
      rw [b66g_inv_slice R t a y' h2] at h1
      have hpt : b66g_pt R t y'.val.2 = y' := b66g_fibre_mk R t y'
      rwa [hpt] at h1
    obtain ⟨F, hF⟩ := b66g_zero_off_finite R t H hglob
    have hsub : D.support ⊆ F ∪ D.support := Finset.subset_union_right
    have hinj := RiemannRochAna_L_restrictOffFinset_injective hE D (F ∪ D.support) hsub
    have hzero : RiemannRochAna_L_restrictOffFinset D (F ∪ D.support) hsub (g - g') = 0 := by
      funext x
      obtain ⟨x, hx⟩ := x
      have hxF : x ∉ F := fun h => hx (Finset.mem_union_left _ h)
      have hxD : x ∉ D.support := fun h => hx (Finset.mem_union_right _ h)
      have := hF x hxF
      simp only [H, RiemannRochAna_L_scalarLinear, LinearMap.coe_mk, AddHom.coe_mk] at this
      change (g - g').1 ⟨x, hxD⟩ = 0
      simpa [hxD] using this
    have := hinj (hzero.trans (map_zero _).symm)
    exact sub_eq_zero.mp this

theorem b66g_forms_two_finrank (R : rf8_SharedFamily) (t : b6t_polydisc mr_base) :
    3 * (Module.finrank ℂ (b3_HolForm ℂ (rf8_fibre R.C t)) : ℤ) - 3 ≤
      Module.finrank ℂ (b66g_forms R t 2) := by
  have hE : Module.finrank ℂ ℂ = 1 := Module.finrank_self ℂ
  obtain ⟨q₀, hq₀, hq₀0⟩ := b66g_form_exists R t
  let w : b4c_MeroForm ℂ (rf8_fibre R.C t) hE := ⟨b66g_toForm R t q₀, b66g_toForm_mero R t hq₀⟩
  have hfin := b4c_meroForm_orderSupport_finite hE w
  set D := b4c_divForm (hE := hE) (b66g_toForm R t q₀) + b4c_divForm (hE := hE) (b66g_toForm R t q₀)
  have hD : ∀ y, D y = 2 * b66g_ord R t q₀ y := by
    intro y
    simp only [D, Finsupp.add_apply]
    rw [b66g_divForm_apply R t _ hfin y, b66g_ordForm_toForm R t hq₀ y]
    ring
  obtain ⟨Ψ, hΨ⟩ := b66g_rr_map R t hq₀ hq₀0 D hD
  have : FiniteDimensional ℂ (b66g_forms R t 2) := b66g_forms_two_finite R t
  have hle := LinearMap.finrank_le_finrank_of_injective hΨ
  obtain ⟨y⟩ : Nonempty (rf8_fibre R.C t) := inferInstance
  have hgw : meromorphicOrderAt (HurwitzPrymRR_loc hE w y) 0 ≠ ⊤ := by
    change meromorphicOrderAt (HurwitzPrymRR_loc hE (b66g_toForm R t q₀) y) 0 ≠ ⊤
    rw [← b66g_cform_coef, b66g_cform_order R t ∅ _ (b66g_coef_law R t hq₀) y,
      b66g_ord_eq R t hq₀ hq₀0 y]
    exact WithTop.coe_ne_top
  have hw : (w : TangentBundle 𝓘(ℂ, ℂ) (rf8_fibre R.C t) → ℂ) ≠ 0 := by
    intro h
    apply hgw
    rw [h]
    exact meromorphicOrderAt_eq_top_iff.mpr (Filter.Eventually.of_forall fun _ => rfl)
  have hrr := b4c_riemannRoch hE D w hw ⟨y, hgw⟩
  have hcan := b4c_deg_canonical hE w hw ⟨y, hgw⟩
  have hdeg : b4c_deg D = 2 * b4c_deg (b4c_divForm (hE := hE) (b66g_toForm R t q₀)) := by
    unfold b4c_deg
    simp only [D]
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
    ring
  change b4c_deg (b4c_divForm (hE := hE) (b66g_toForm R t q₀)) = _ at hcan
  rw [hdeg, hcan] at hrr
  have h0 : (0 : ℤ) ≤ Module.finrank ℂ
      (b4c_L (E := ℂ) (b4c_divForm (hE := hE) (w : TangentBundle 𝓘(ℂ, ℂ) (rf8_fibre R.C t) → ℂ) - D)) :=
    Nat.cast_nonneg _
  have hle' : (Module.finrank ℂ (b4c_L (E := ℂ) D) : ℤ) ≤ Module.finrank ℂ (b66g_forms R t 2) := by
    exact_mod_cast hle
  linarith

end B66gRiemannRochBridge

end HodgeLean.Foundations.Program
