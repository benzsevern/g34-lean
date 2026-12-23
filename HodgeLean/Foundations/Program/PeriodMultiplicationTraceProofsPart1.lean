module

public import HodgeLean.Foundations.Program.PeriodMultiplicationResidueProofs

@[expose] public section

noncomputable section
open Set Filter Topology Manifold
open scoped TensorProduct
namespace HodgeLean.Foundations.Program
attribute [local instance] Classical.propDecidable
attribute [local instance] rf8_SharedFamily.topC rf8_SharedFamily.chartC
  rf8_SharedFamily.manC rf8_SharedFamily.t2C rf8_SharedFamily.compactC
  rf8_SharedFamily.connectedC rf8_SharedFamily.actionC rf8_SharedFamily.totalChart
  rf8_SharedFamily.totalMan rf8_SharedFamily.fibreChart rf8_SharedFamily.fibreMan
  rf8_SharedFamily.fibreT2 rf8_SharedFamily.fibreCompact rf8_SharedFamily.fibreConnected
  rf8_SharedFamily.fibreFaithful

attribute [local instance] b3Forms_isManifold_real

theorem b66m_local_residue_trace {g : ℂ → ℂ} (hg : MeromorphicAt g 0) :
    ∃ r : ℝ, 0 < r ∧ ∀ a b : ℝ, 0 < a → a < b → b < r →
      TauCeti.Contour.residue g 0 =
        -(2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
          (∫ z : ℂ,
            (Complex.I * fderiv ℝ (fun y : ℂ => (b4c_residue_profile a b ‖y‖ : ℂ)) z 1 -
              fderiv ℝ (fun y : ℂ => (b4c_residue_profile a b ‖y‖ : ℂ)) z Complex.I) *
                g z) := by
  obtain ⟨r, hr, hlocal⟩ := b4c_residue_local_cutoff hg
  refine ⟨r, hr, ?_⟩
  intro a b ha hab hbr
  rw [hlocal a b ha hab hbr]
  have hpi : 2 * (Real.pi : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num)
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  field_simp

theorem b66m_residue_trace_at {g : ℂ → ℂ} {c : ℂ} (hg : MeromorphicAt g c) :
    ∃ r : ℝ, 0 < r ∧ ∀ a b : ℝ, 0 < a → a < b → b < r →
      TauCeti.Contour.residue g c =
        -(2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
          (∫ z : ℂ,
            (Complex.I * fderiv ℝ (fun y : ℂ => (b4c_residue_profile a b ‖y‖ : ℂ)) z 1 -
              fderiv ℝ (fun y : ℂ => (b4c_residue_profile a b ‖y‖ : ℂ)) z Complex.I) *
                g (z + c)) := by
  have hg0 : MeromorphicAt g ((0 : ℂ) + c) := by simpa using hg
  have hshift : MeromorphicAt (fun z => g (z + c)) 0 :=
    hg0.comp_analyticAt (g := fun z => z + c) (by fun_prop)
  obtain ⟨r, hr, hlocal⟩ := b66m_local_residue_trace hshift
  have heq := b66m_rs_residue_comp (D := fun z : ℂ => z + c) (f := g)
    (z₀ := 0) (by fun_prop) (by simp) hg0
  simp only [deriv_add_const, deriv_id'', mul_one, zero_add] at heq
  exact ⟨r, hr, fun a b ha hab hbr => heq.symm.trans (hlocal a b ha hab hbr)⟩

def b66m_tracePotential (R : rf8_SharedFamily) (t : b6t_polydisc mr_base)
    (ρ : SmoothPartitionOfUnity (b66k_Index R) 𝓘(ℝ, ℂ) (rf8_fibre R.C t) univ)
    (u : b66k_Cochain R) (v : b66k_Index R → ℂ → ℂ) : rf8_fibre R.C t → ℂ :=
  fun y => b66m_sc_tau R t ρ u y.val y - v y.val (b66m_sc_slice R t y.val y)

theorem b66m_tracePotential_local (R : rf8_SharedFamily) (t : b6t_polydisc mr_base)
    (ρ : SmoothPartitionOfUnity (b66k_Index R) 𝓘(ℝ, ℂ) (rf8_fibre R.C t) univ)
    (hρ : ρ.IsSubordinate fun c => {y | y.val ∈ (R.atlas.A c).source})
    (u : b66k_Cochain R) (hu : u ∈ b66g_scalarCycles R t)
    (S : Finset R.C) (v : b66k_Index R → ℂ → ℂ)
    (hv : ∀ a b x, x ∉ S → (t, x) ∈ (R.atlas.A a).source →
      (t, x) ∈ (R.atlas.A b).source → u a b x = b66g_scalarBoundary R t v a b x)
    (a : b66k_Index R) (y : rf8_fibre R.C t)
    (hy : y.val.2 ∉ S) (ha : y.val ∈ (R.atlas.A a).source) :
    b66m_tracePotential R t ρ u v y =
      b66m_sc_tau R t ρ u a y - v a (b66m_sc_slice R t a y) := by
  have hb := (R.atlas.hA y.val).1
  have hba : (t, y.val.2) ∈ (R.atlas.A y.val).source ∩ (R.atlas.A a).source := by
    rw [← b66m_sc_fibre_val R t y]
    exact ⟨hb, ha⟩
  have ht := b66m_sc_tau_sub R t ρ hρ hu y.val a y hb ha
  rw [hv y.val a y.val.2 hy hba.1 hba.2, b66g_scalarBoundary,
    ite_eq_left hba, ← b66m_sc_fibre_val R t y] at ht
  dsimp only [b66m_tracePotential, b66m_sc_slice]
  linear_combination ht

theorem b66m_tracePotential_germ (R : rf8_SharedFamily) (t : b6t_polydisc mr_base)
    (ρ : SmoothPartitionOfUnity (b66k_Index R) 𝓘(ℝ, ℂ) (rf8_fibre R.C t) univ)
    (hρ : ρ.IsSubordinate fun c => {y | y.val ∈ (R.atlas.A c).source})
    (u : b66k_Cochain R) (hu : u ∈ b66g_scalarCycles R t)
    (S : Finset R.C) (v : b66k_Index R → ℂ → ℂ)
    (hv : ∀ a b x, x ∉ S → (t, x) ∈ (R.atlas.A a).source →
      (t, x) ∈ (R.atlas.A b).source → u a b x = b66g_scalarBoundary R t v a b x)
    (a : b66k_Index R) (y : rf8_fibre R.C t)
    (hy : y.val.2 ∉ S) (ha : y.val ∈ (R.atlas.A a).source) :
    b66m_tracePotential R t ρ u v =ᶠ[𝓝 y]
      b66m_sc_tau R t ρ u a - fun z => v a (b66m_sc_slice R t a z) := by
  have hopen : IsOpen {z : rf8_fibre R.C t | z.val.2 ∉ S} :=
    S.finite_toSet.isClosed.isOpen_compl.preimage (continuous_snd.comp continuous_subtype_val)
  filter_upwards [hopen.mem_nhds hy, (b66m_sc_open_source R t a).mem_nhds ha]
    with z hz hza
  exact b66m_tracePotential_local R t ρ hρ u hu S v hv a z hz hza

open scoped ContDiff in
theorem b66m_splitting_holomorphic_off_poles (R : rf8_SharedFamily)
    (t : b6t_polydisc mr_base) (S : Finset R.C) (v : b66k_Index R → ℂ → ℂ)
    (hr : ∀ a z, z ∈ b66k_domain R t a →
      ((R.atlas.A a).symm (t.val, z)).2 ∉ S → AnalyticAt ℂ (v a) z)
    (a : b66k_Index R) (y : rf8_fibre R.C t)
    (hy : y.val.2 ∉ S) (ha : y.val ∈ (R.atlas.A a).source) :
    ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω
      (fun z : rf8_fibre R.C t => v a (b66m_sc_slice R t a z)) y := by
  have hv := hr a (b66m_sc_slice R t a y) (b66m_sc_slice_domain R t a y ha)
    (by rwa [b66m_sc_inv_slice R t a y ha])
  exact hv.contDiffAt.contMDiffAt.comp y (b66m_sc_slice_contMDiffAt R t a y ha)

open scoped ContDiff in
theorem b66m_tracePotential_smooth (R : rf8_SharedFamily) (t : b6t_polydisc mr_base)
    (ρ : SmoothPartitionOfUnity (b66k_Index R) 𝓘(ℝ, ℂ) (rf8_fibre R.C t) univ)
    (hρ : ρ.IsSubordinate fun c => {y | y.val ∈ (R.atlas.A c).source})
    (u : b66k_Cochain R) (hu : u ∈ b66g_scalarCycles R t)
    (S : Finset R.C) (v : b66k_Index R → ℂ → ℂ)
    (hr : ∀ a z, z ∈ b66k_domain R t a →
      ((R.atlas.A a).symm (t.val, z)).2 ∉ S → AnalyticAt ℂ (v a) z)
    (hv : ∀ a b x, x ∉ S → (t, x) ∈ (R.atlas.A a).source →
      (t, x) ∈ (R.atlas.A b).source → u a b x = b66g_scalarBoundary R t v a b x)
    (y : rf8_fibre R.C t) (hy : y.val.2 ∉ S) :
    ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (b66m_tracePotential R t ρ u v) y := by
  have ha := (R.atlas.hA y.val).1
  have ht := b66m_sc_tau_smooth R t ρ hρ hu y.val y ha
  have hV := b66m_splitting_holomorphic_off_poles R t S v hr y.val y hy ha
  apply (ht.sub ((b3A_contMDiffWithinAt_real hV).of_le (by simp))).congr_of_eventuallyEq
  exact b66m_tracePotential_germ R t ρ hρ u hu S v hv y.val y hy ha

theorem b66m_tracePotential_dbar (R : rf8_SharedFamily) (t : b6t_polydisc mr_base)
    (ρ : SmoothPartitionOfUnity (b66k_Index R) 𝓘(ℝ, ℂ) (rf8_fibre R.C t) univ)
    (hρ : ρ.IsSubordinate fun c => {y | y.val ∈ (R.atlas.A c).source})
    (u : b66k_Cochain R) (hu : u ∈ b66g_scalarCycles R t)
    (S : Finset R.C) (v : b66k_Index R → ℂ → ℂ)
    (hr : ∀ a z, z ∈ b66k_domain R t a →
      ((R.atlas.A a).symm (t.val, z)).2 ∉ S → AnalyticAt ℂ (v a) z)
    (hv : ∀ a b x, x ∉ S → (t, x) ∈ (R.atlas.A a).source →
      (t, x) ∈ (R.atlas.A b).source → u a b x = b66g_scalarBoundary R t v a b x)
    (y : rf8_fibre R.C t) (hy : y.val.2 ∉ S) (w : ℂ) :
    b4c_dbar ℂ (rf8_fibre R.C t) (b66m_tracePotential R t ρ u v) ⟨y, w⟩ =
      b66m_sc_gamma R t ρ u ⟨y, w⟩ := by
  have ha := (R.atlas.hA y.val).1
  have ht := b66m_sc_tau_smooth R t ρ hρ hu y.val y ha
  have hV := b66m_splitting_holomorphic_off_poles R t S v hr y.val y hy ha
  rw [RiemannRochAna_dbar_congr
    (b66m_tracePotential_germ R t ρ hρ u hu S v hv y.val y hy ha) w,
    RiemannRochAna_dbar_sub_at _ _ y (ht.mdifferentiableAt (by simp))
      ((b3A_contMDiffWithinAt_real hV).mdifferentiableWithinAt (by simp)
        |>.mdifferentiableAt Filter.univ_mem) w,
    RiemannRochAna_dbar_holomorphic_at _ y (hV.mdifferentiableAt (by simp)) w, sub_zero]
  rfl

open scoped ContDiff in
theorem b66m_tracePotential_cutoff_smooth (R : rf8_SharedFamily) (t : b6t_polydisc mr_base)
    (ρ : SmoothPartitionOfUnity (b66k_Index R) 𝓘(ℝ, ℂ) (rf8_fibre R.C t) univ)
    (hρ : ρ.IsSubordinate fun c => {y | y.val ∈ (R.atlas.A c).source})
    (u : b66k_Cochain R) (hu : u ∈ b66g_scalarCycles R t)
    (S : Finset R.C) (v : b66k_Index R → ℂ → ℂ)
    (hr : ∀ a z, z ∈ b66k_domain R t a →
      ((R.atlas.A a).symm (t.val, z)).2 ∉ S → AnalyticAt ℂ (v a) z)
    (hv : ∀ a b x, x ∉ S → (t, x) ∈ (R.atlas.A a).source →
      (t, x) ∈ (R.atlas.A b).source → u a b x = b66g_scalarBoundary R t v a b x)
    (χ : rf8_fibre R.C t → ℝ) (hχ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ χ)
    (hz : ∀ y : rf8_fibre R.C t, y.val.2 ∈ S → χ =ᶠ[𝓝 y] 0) :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞
      (fun y => (χ y : ℂ) * b66m_tracePotential R t ρ u v y) := by
  intro y
  by_cases hy : y.val.2 ∈ S
  · apply (contMDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
    filter_upwards [hz y hy] with z hz'
    simp only [Pi.zero_apply] at hz'
    simp [hz']
  · exact (Complex.ofRealCLM.contMDiff.comp hχ).contMDiffAt.mul
      (b66m_tracePotential_smooth R t ρ hρ u hu S v hr hv y hy)

theorem b66m_dbar_integral_zero (R : rf8_SharedFamily) (t : b6t_polydisc mr_base)
    (u : b4c_SmoothFun ℂ (rf8_fibre R.C t))
    (θ : b3_HolForm ℂ (rf8_fibre R.C t)) :
    b3Forms_integral (b3Rest_b (Module.finrank_self ℂ))
      (b3Forms_wedgeForm
        (RiemannRochAna_re01
          (⟨b4c_dbar ℂ (rf8_fibre R.C t) u, b4c_dbar_mem_aux u⟩ :
            b4c_Smooth01 ℂ (rf8_fibre R.C t)))
        (b3Forms_reForm θ)) = 0 := by
  letI : Fact (Module.finrank ℂ ℂ = 1) := ⟨Module.finrank_self ℂ⟩
  let β : b4c_Smooth01 ℂ (rf8_fibre R.C t) :=
    ⟨b4c_dbar ℂ (rf8_fibre R.C t) u, b4c_dbar_mem_aux u⟩
  let a := b3Rest_SF.mk (RiemannRochAna_re01 β) (RiemannRochAna_re01_smooth β)
  let h := b3Rest_SF.mk (b3Forms_star (b3Forms_reForm θ)) (b3Forms_isSmooth_reForm θ).star
  have heq : (h : b3Rest_L2 ℂ (rf8_fibre R.C t)) =
      RiemannRochAna_holRealL2 ((-Complex.I) • θ) := by
    apply congrArg (fun x : b3Rest_SF ℂ (rf8_fibre R.C t) =>
      (x : b3Rest_L2 ℂ (rf8_fibre R.C t)))
    apply b3Rest_SF.ext
    exact (b3Forms_star_reForm θ).trans (b3Forms_imForm_eq θ)
  have hh : (h : b3Rest_L2 ℂ (rf8_fibre R.C t)) ∈
      (b3Rest_Ex ℂ (rf8_fibre R.C t) ⊔ b3Rest_Co ℂ (rf8_fibre R.C t))ᗮ := by
    rw [heq, ← Submodule.inf_orthogonal]
    exact RiemannRochAna_range_le_harmonic ⟨(-Complex.I) • θ, rfl⟩
  have ha : (a : b3Rest_L2 ℂ (rf8_fibre R.C t)) ∈
      b3Rest_Ex ℂ (rf8_fibre R.C t) ⊔ b3Rest_Co ℂ (rf8_fibre R.C t) :=
    RiemannRochAna_re01_dbar_mem u
  have hz : inner ℝ a h = 0 := by
    have ht := ((Submodule.mem_orthogonal' _ _).mp hh) _ ha
    rw [real_inner_comm, UniformSpace.Completion.inner_coe] at ht
    exact ht
  have ht := b3Rest_inner_star_eq a (b3Forms_isSmooth_reForm θ)
  change inner ℝ a h = -_ at ht
  rw [hz] at ht
  change b3Forms_integral (b3Rest_b (Module.finrank_self ℂ))
    (b3Forms_wedgeForm a.form (b3Forms_reForm θ)) = 0
  linarith

def b66m_dolbeaultIntegral (R : rf8_SharedFamily) (t : b6t_polydisc mr_base)
    (β : b4c_Smooth01 ℂ (rf8_fibre R.C t)) (θ : b3_HolForm ℂ (rf8_fibre R.C t)) : ℂ :=
  2 * ((b3Forms_integral (b3Rest_b (Module.finrank_self ℂ))
      (b3Forms_wedgeForm (RiemannRochAna_re01 β) (b3Forms_reForm θ)) : ℝ) -
    Complex.I * (b3Forms_integral (b3Rest_b (Module.finrank_self ℂ))
      (b3Forms_wedgeForm (RiemannRochAna_re01 β) (b3Forms_reForm (Complex.I • θ))) : ℝ))

theorem b66m_dolbeaultIntegral_dbar (R : rf8_SharedFamily) (t : b6t_polydisc mr_base)
    (u : b4c_SmoothFun ℂ (rf8_fibre R.C t)) (θ : b3_HolForm ℂ (rf8_fibre R.C t)) :
    b66m_dolbeaultIntegral R t
      ⟨b4c_dbar ℂ (rf8_fibre R.C t) u, b4c_dbar_mem_aux u⟩ θ = 0 := by
  rw [b66m_dolbeaultIntegral, b66m_dbar_integral_zero R t u θ,
    b66m_dbar_integral_zero R t u (Complex.I • θ)]
  simp

theorem b66m_dolbeaultIntegral_conj (R : rf8_SharedFamily) (t : b6t_polydisc mr_base)
    (φ θ : b3_HolForm ℂ (rf8_fibre R.C t)) :
    b66m_dolbeaultIntegral R t (RiemannRochAna_conjHol φ) θ =
      2 * ((b3Rest2_W (Module.finrank_self ℂ) φ θ : ℝ) -
        Complex.I * (b3Rest2_W (Module.finrank_self ℂ) φ (Complex.I • θ) : ℝ)) := by
  have heq : RiemannRochAna_re01 (RiemannRochAna_conjHol φ) = b3Forms_reForm φ := by
    ext x v
    rfl
  rw [b66m_dolbeaultIntegral, heq, b3Rest2_W_apply, b3Rest2_W_apply]

theorem b66m_dolbeaultIntegral_lattice (R : rf8_SharedFamily) (t : b6t_polydisc mr_base)
    (l : b3_periodLattice ℂ (rf8_fibre R.C t)) (θ : b3_HolForm ℂ (rf8_fibre R.C t)) :
    b66m_dolbeaultIntegral R t
      (RiemannRochAna_conjHol (b3Rest2_θ (Module.finrank_self ℂ) l)) θ =
        -2 * l.val θ := by
  rw [b66m_dolbeaultIntegral_conj, b3Rest2_lattice_apply (Module.finrank_self ℂ) l θ,
    b3Rest2_W_skew (Module.finrank_self ℂ) θ,
    b3Rest2_W_skew (Module.finrank_self ℂ) (Complex.I • θ)]
  push_cast
  ring

theorem b66m_re01_wedge_eq_inner (R : rf8_SharedFamily) (t : b6t_polydisc mr_base)
    (β : b4c_Smooth01 ℂ (rf8_fibre R.C t)) (θ : b3_HolForm ℂ (rf8_fibre R.C t)) :
    letI : Fact (Module.finrank ℂ ℂ = 1) := ⟨Module.finrank_self ℂ⟩
    b3Forms_integral (b3Rest_b (Module.finrank_self ℂ))
      (b3Forms_wedgeForm (RiemannRochAna_re01 β) (b3Forms_reForm θ)) =
      -inner ℝ (RiemannRochAna_re01L2 β)
        (RiemannRochAna_holRealL2 ((-Complex.I) • θ)) := by
  letI : Fact (Module.finrank ℂ ℂ = 1) := ⟨Module.finrank_self ℂ⟩
  let a := b3Rest_SF.mk (RiemannRochAna_re01 β) (RiemannRochAna_re01_smooth β)
  let h := b3Rest_SF.mk (b3Forms_star (b3Forms_reForm θ)) (b3Forms_isSmooth_reForm θ).star
  have heq : (h : b3Rest_L2 ℂ (rf8_fibre R.C t)) =
      RiemannRochAna_holRealL2 ((-Complex.I) • θ) := by
    apply congrArg (fun x : b3Rest_SF ℂ (rf8_fibre R.C t) =>
      (x : b3Rest_L2 ℂ (rf8_fibre R.C t)))
    apply b3Rest_SF.ext
    exact (b3Forms_star_reForm θ).trans (b3Forms_imForm_eq θ)
  have ht : inner ℝ (RiemannRochAna_re01L2 β)
      (RiemannRochAna_holRealL2 ((-Complex.I) • θ)) =
      -b3Forms_integral (b3Rest_b (Module.finrank_self ℂ))
        (b3Forms_wedgeForm (RiemannRochAna_re01 β) (b3Forms_reForm θ)) := by
    rw [← heq]
    change inner ℝ (a : b3Rest_L2 ℂ (rf8_fibre R.C t))
      (h : b3Rest_L2 ℂ (rf8_fibre R.C t)) = _
    rw [UniformSpace.Completion.inner_coe]
    exact b3Rest_inner_star_eq a (b3Forms_isSmooth_reForm θ)
  linarith

theorem b66m_dolbeaultIntegral_add_left (R : rf8_SharedFamily) (t : b6t_polydisc mr_base)
    (β γ : b4c_Smooth01 ℂ (rf8_fibre R.C t)) (θ : b3_HolForm ℂ (rf8_fibre R.C t)) :
    b66m_dolbeaultIntegral R t (β + γ) θ =
      b66m_dolbeaultIntegral R t β θ + b66m_dolbeaultIntegral R t γ θ := by
  simp only [b66m_dolbeaultIntegral, b66m_re01_wedge_eq_inner, map_add,
    inner_add_left, Complex.ofReal_add, Complex.ofReal_neg]
  ring

theorem b66m_dolbeaultIntegral_add_right (R : rf8_SharedFamily) (t : b6t_polydisc mr_base)
    (β : b4c_Smooth01 ℂ (rf8_fibre R.C t)) (θ φ : b3_HolForm ℂ (rf8_fibre R.C t)) :
    b66m_dolbeaultIntegral R t β (θ + φ) =
      b66m_dolbeaultIntegral R t β θ + b66m_dolbeaultIntegral R t β φ := by
  simp only [b66m_dolbeaultIntegral, b66m_re01_wedge_eq_inner, smul_add, map_add,
    inner_add_right, Complex.ofReal_add, Complex.ofReal_neg]
  ring

theorem b66m_dolbeaultIntegral_hodge (R : rf8_SharedFamily) (t : b6t_polydisc mr_base)
    (β : b4c_Smooth01 ℂ (rf8_fibre R.C t)) :
    ∃ (φ : b3_HolForm ℂ (rf8_fibre R.C t)) (u : b4c_SmoothFun ℂ (rf8_fibre R.C t)),
      β = RiemannRochAna_conjHol φ +
        (⟨b4c_dbar ℂ (rf8_fibre R.C t) u, b4c_dbar_mem_aux u⟩ :
          b4c_Smooth01 ℂ (rf8_fibre R.C t)) ∧
      ∀ θ : b3_HolForm ℂ (rf8_fibre R.C t),
        b66m_dolbeaultIntegral R t β θ =
          2 * ((b3Rest2_W (Module.finrank_self ℂ) φ θ : ℝ) -
            Complex.I * (b3Rest2_W (Module.finrank_self ℂ) φ (Complex.I • θ) : ℝ)) := by
  letI : Fact (Module.finrank ℂ ℂ = 1) := ⟨Module.finrank_self ℂ⟩
  obtain ⟨φ, u, hβ⟩ := RiemannRochAna_dolbeault_decomposition β
  have heq : β = RiemannRochAna_conjHol φ +
      (⟨b4c_dbar ℂ (rf8_fibre R.C t) u, b4c_dbar_mem_aux u⟩ :
        b4c_Smooth01 ℂ (rf8_fibre R.C t)) := Subtype.ext hβ
  refine ⟨φ, u, heq, fun θ => ?_⟩
  rw [heq, b66m_dolbeaultIntegral_add_left, b66m_dolbeaultIntegral_dbar,
    add_zero, b66m_dolbeaultIntegral_conj]

theorem b66m_dolbeaultIntegral_detects_class (R : rf8_SharedFamily)
    (t : b6t_polydisc mr_base) (β : b4c_Smooth01 ℂ (rf8_fibre R.C t))
    (hz : ∀ θ : b3_HolForm ℂ (rf8_fibre R.C t), b66m_dolbeaultIntegral R t β θ = 0) :
    (Submodule.Quotient.mk β : b4c_Dolbeault01 ℂ (rf8_fibre R.C t)) = 0 := by
  obtain ⟨φ, u, heq, hint⟩ := b66m_dolbeaultIntegral_hodge R t β
  have hφ : φ = 0 := by
    apply (b3Rest2_W_nondegenerate (Module.finrank_self ℂ)).1
    intro θ
    have h := congrArg Complex.re ((hint θ).symm.trans (hz θ))
    have hr : 2 * b3Rest2_W (Module.finrank_self ℂ) φ θ = 0 := by
      simpa using h
    linarith
  rw [hφ, map_zero, zero_add] at heq
  rw [heq]
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  change b4c_dbar ℂ (rf8_fibre R.C t) u ∈
    Submodule.span ℂ (b4c_dbar ℂ (rf8_fibre R.C t) ''
      (b4c_SmoothFun ℂ (rf8_fibre R.C t) : Set (rf8_fibre R.C t → ℂ)))
  exact Submodule.subset_span ⟨u, u.property, rfl⟩

theorem b66m_dolbeaultIntegral_class_invariant (R : rf8_SharedFamily)
    (t : b6t_polydisc mr_base) (β γ : b4c_Smooth01 ℂ (rf8_fibre R.C t))
    (hc : (Submodule.Quotient.mk β : b4c_Dolbeault01 ℂ (rf8_fibre R.C t)) =
      Submodule.Quotient.mk γ) (θ : b3_HolForm ℂ (rf8_fibre R.C t)) :
    b66m_dolbeaultIntegral R t β θ = b66m_dolbeaultIntegral R t γ θ := by
  let P := (Submodule.span ℂ (b4c_dbar ℂ (rf8_fibre R.C t) ''
    (b4c_SmoothFun ℂ (rf8_fibre R.C t) : Set (rf8_fibre R.C t → ℂ)))).comap
      (b4c_Smooth01 ℂ (rf8_fibre R.C t)).subtype
  have hz : P.mkQ (β - γ) = 0 := by
    rw [map_sub]
    exact sub_eq_zero.mpr hc
  have hm := (Submodule.Quotient.mk_eq_zero _).mp hz
  change β.val - γ.val ∈ Submodule.span ℂ (b4c_dbar ℂ (rf8_fibre R.C t) ''
    (b4c_SmoothFun ℂ (rf8_fibre R.C t) : Set (rf8_fibre R.C t → ℂ))) at hm
  rw [← SetLike.mem_coe, b4c_dbar_image_eq_aux (Module.finrank_self ℂ)] at hm
  obtain ⟨u, hu, hdu⟩ := hm
  have heq : β = γ +
      (⟨b4c_dbar ℂ (rf8_fibre R.C t) u, b4c_dbar_mem_aux ⟨u, hu⟩⟩ :
        b4c_Smooth01 ℂ (rf8_fibre R.C t)) := by
    apply Subtype.ext
    change β.val = γ.val + b4c_dbar ℂ (rf8_fibre R.C t) u
    rw [hdu]
    abel
  rw [heq, b66m_dolbeaultIntegral_add_left,
    b66m_dolbeaultIntegral_dbar R t ⟨u, hu⟩ θ, add_zero]

def b66m_dolbeaultTrace (R : rf8_SharedFamily) (t : b6t_polydisc mr_base)
    (c : b4c_Dolbeault01 ℂ (rf8_fibre R.C t))
    (θ : b3_HolForm ℂ (rf8_fibre R.C t)) : ℂ :=
  let P := (Submodule.span ℂ (b4c_dbar ℂ (rf8_fibre R.C t) ''
    (b4c_SmoothFun ℂ (rf8_fibre R.C t) : Set (rf8_fibre R.C t → ℂ)))).comap
      (b4c_Smooth01 ℂ (rf8_fibre R.C t)).subtype
  b66m_dolbeaultIntegral R t (Classical.choose (P.mkQ_surjective c)) θ

theorem b66m_dolbeaultTrace_mk (R : rf8_SharedFamily) (t : b6t_polydisc mr_base)
    (β : b4c_Smooth01 ℂ (rf8_fibre R.C t)) (θ : b3_HolForm ℂ (rf8_fibre R.C t)) :
    b66m_dolbeaultTrace R t (Submodule.Quotient.mk β) θ =
      b66m_dolbeaultIntegral R t β θ := by
  let P := (Submodule.span ℂ (b4c_dbar ℂ (rf8_fibre R.C t) ''
    (b4c_SmoothFun ℂ (rf8_fibre R.C t) : Set (rf8_fibre R.C t → ℂ)))).comap
      (b4c_Smooth01 ℂ (rf8_fibre R.C t)).subtype
  change b66m_dolbeaultIntegral R t (Classical.choose (P.mkQ_surjective (P.mkQ β))) θ = _
  apply b66m_dolbeaultIntegral_class_invariant
  exact Classical.choose_spec (P.mkQ_surjective (P.mkQ β))

open scoped ContDiff in
theorem b66m_planar_stokes {F : ℂ → ℂ} (hF : ContDiff ℝ ∞ F)
    (hc : HasCompactSupport F) :
    (∫ z : ℂ, Complex.I * fderiv ℝ F z 1 - fderiv ℝ F z Complex.I) = 0 := by
  have h := RiemannRochAna_integral_dbar_parts
    (u := fun _ : ℂ => (1 : ℂ)) contDiff_const hF hc
  simp only [one_mul, b3Rest_dbar, fderiv_const_apply, ContinuousLinearMap.zero_apply,
    mul_zero, add_zero, zero_mul, MeasureTheory.integral_zero, neg_zero] at h
  have heq : (fun z : ℂ => Complex.I * fderiv ℝ F z 1 - fderiv ℝ F z Complex.I) =
      fun z => Complex.I * (fderiv ℝ F z 1 + Complex.I * fderiv ℝ F z Complex.I) := by
    funext z
    rw [mul_add, ← mul_assoc, Complex.I_mul_I]
    ring
  rw [heq, MeasureTheory.integral_const_mul, h, mul_zero]

theorem b66m_planar_trace_product {F G : ℂ → ℂ} {c : ℂ}
    (hF : DifferentiableAt ℝ F c) (hG : AnalyticAt ℂ G c) :
    Complex.I * fderiv ℝ (fun z => F z * G z) c 1 -
        fderiv ℝ (fun z => F z * G z) c Complex.I =
      (Complex.I * fderiv ℝ F c 1 - fderiv ℝ F c Complex.I) * G c := by
  have hGc := hG.differentiableAt
  have hGr := hGc.restrictScalars ℝ
  have hCR : fderiv ℝ G c Complex.I = Complex.I * fderiv ℝ G c 1 := by
    rw [hGc.fderiv_restrictScalars ℝ]
    change fderiv ℂ G c Complex.I = Complex.I * fderiv ℂ G c 1
    simpa only [smul_eq_mul, mul_one] using (fderiv ℂ G c).map_smul Complex.I (1 : ℂ)
  rw [fderiv_fun_mul hF hGr]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  rw [hCR]
  ring

theorem b66m_dolbeaultTrace_detects_zero (R : rf8_SharedFamily)
    (t : b6t_polydisc mr_base) (c : b4c_Dolbeault01 ℂ (rf8_fibre R.C t))
    (hz : ∀ θ : b3_HolForm ℂ (rf8_fibre R.C t), b66m_dolbeaultTrace R t c θ = 0) :
    c = 0 := by
  let P := (Submodule.span ℂ (b4c_dbar ℂ (rf8_fibre R.C t) ''
    (b4c_SmoothFun ℂ (rf8_fibre R.C t) : Set (rf8_fibre R.C t → ℂ)))).comap
      (b4c_Smooth01 ℂ (rf8_fibre R.C t)).subtype
  obtain ⟨β, rfl⟩ := P.mkQ_surjective c
  apply b66m_dolbeaultIntegral_detects_class R t β
  intro θ
  rw [← b66m_dolbeaultTrace_mk]
  exact hz θ

def b66m_cechTrace (R : rf8_SharedFamily) (t : b6t_polydisc mr_base)
    (ρ : SmoothPartitionOfUnity (b66k_Index R) 𝓘(ℝ, ℂ) (rf8_fibre R.C t) univ)
    (hρ : ρ.IsSubordinate fun c => {y | y.val ∈ (R.atlas.A c).source})
    (c : b66g_H1O R t) (θ : b3_HolForm ℂ (rf8_fibre R.C t)) : ℂ :=
  b66m_dolbeaultTrace R t (Classical.choose (b66m_sc_comparison_equiv R t ρ hρ) c) θ

theorem b66m_cechTrace_cycle (R : rf8_SharedFamily) (t : b6t_polydisc mr_base)
    (ρ : SmoothPartitionOfUnity (b66k_Index R) 𝓘(ℝ, ℂ) (rf8_fibre R.C t) univ)
    (hρ : ρ.IsSubordinate fun c => {y | y.val ∈ (R.atlas.A c).source})
    (u : b66g_scalarCycles R t) (θ : b3_HolForm ℂ (rf8_fibre R.C t)) :
    b66m_cechTrace R t ρ hρ (b66m_sc_cechProjection R t u) θ =
      b66m_dolbeaultIntegral R t
        ⟨b66m_sc_gamma R t ρ u.val, b66m_sc_gamma_mem R t ρ hρ u.property⟩ θ := by
  unfold b66m_cechTrace
  rw [Classical.choose_spec (b66m_sc_comparison_equiv R t ρ hρ) u]
  exact b66m_dolbeaultTrace_mk R t _ θ

theorem b66m_cechTrace_detects_zero (R : rf8_SharedFamily) (t : b6t_polydisc mr_base)
    (ρ : SmoothPartitionOfUnity (b66k_Index R) 𝓘(ℝ, ℂ) (rf8_fibre R.C t) univ)
    (hρ : ρ.IsSubordinate fun c => {y | y.val ∈ (R.atlas.A c).source})
    (c : b66g_H1O R t)
    (hz : ∀ θ : b3_HolForm ℂ (rf8_fibre R.C t), b66m_cechTrace R t ρ hρ c θ = 0) :
    c = 0 := by
  let E := Classical.choose (b66m_sc_comparison_equiv R t ρ hρ)
  apply E.injective
  rw [map_zero]
  exact b66m_dolbeaultTrace_detects_zero R t (E c) hz

def b66m_planarTraceDensity (F : ℂ → ℂ) (z : ℂ) : ℂ :=
  Complex.I * fderiv ℝ F z 1 - fderiv ℝ F z Complex.I

theorem b66m_planarTraceDensity_constant_germ {F : ℂ → ℂ} {c a : ℂ}
    (hF : F =ᶠ[𝓝 c] fun _ => a) : b66m_planarTraceDensity F =ᶠ[𝓝 c] 0 := by
  filter_upwards [hF.eventually_nhds] with z hz
  unfold b66m_planarTraceDensity
  have heq : F =ᶠ[𝓝 z] fun _ => a := hz
  rw [heq.fderiv_eq]
  simp

open scoped ContDiff in
theorem b66m_cutoff_correction_smooth {χ ψ G : ℂ → ℂ}
    (hχ : ContDiff ℝ ∞ χ) (hψ : ContDiff ℝ ∞ ψ)
    (hcχ : HasCompactSupport χ) (hcψ : HasCompactSupport ψ)
    (hχ0 : χ =ᶠ[𝓝 0] 1) (hψ0 : ψ =ᶠ[𝓝 0] 1)
    (hG : ∀ z ∈ tsupport χ ∪ tsupport ψ, z ≠ 0 → AnalyticAt ℂ G z) :
    ContDiff ℝ ∞ (fun z => (χ z - ψ z) * G z) ∧
      HasCompactSupport (fun z => (χ z - ψ z) * G z) := by
  refine ⟨?_, (hcχ.sub hcψ).mul_right⟩
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z = 0
  · subst z
    apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
    filter_upwards [hχ0, hψ0] with z h1 h2
    simp only [Pi.one_apply] at h1 h2
    simp [h1, h2]
  by_cases hs : z ∈ tsupport χ ∪ tsupport ψ
  · exact (hχ.contDiffAt.sub hψ.contDiffAt).mul
      ((hG z hs hz).contDiffAt.restrict_scalars ℝ)
  · have h1 := notMem_tsupport_iff_eventuallyEq.mp (fun h => hs (Or.inl h))
    have h2 := notMem_tsupport_iff_eventuallyEq.mp (fun h => hs (Or.inr h))
    apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
    filter_upwards [h1, h2] with w hw1 hw2
    simp only [Pi.zero_apply] at hw1 hw2
    simp [hw1, hw2]

open scoped ContDiff in
theorem b66m_cutoff_correction_derivative {χ ψ G : ℂ → ℂ}
    (hχ : ContDiff ℝ ∞ χ) (hψ : ContDiff ℝ ∞ ψ)
    (hχ0 : χ =ᶠ[𝓝 0] 1) (hψ0 : ψ =ᶠ[𝓝 0] 1)
    (hG : ∀ z ∈ tsupport χ ∪ tsupport ψ, z ≠ 0 → AnalyticAt ℂ G z) (z : ℂ) :
    b66m_planarTraceDensity (fun w => (χ w - ψ w) * G w) z =
      b66m_planarTraceDensity χ z * G z - b66m_planarTraceDensity ψ z * G z := by
  have hsame (a : ℂ) (h1 : χ =ᶠ[𝓝 z] fun _ => a)
      (h2 : ψ =ᶠ[𝓝 z] fun _ => a) :
      b66m_planarTraceDensity (fun w => (χ w - ψ w) * G w) z =
        b66m_planarTraceDensity χ z * G z - b66m_planarTraceDensity ψ z * G z := by
    have hF : (fun w => (χ w - ψ w) * G w) =ᶠ[𝓝 z] fun _ => 0 := by
      filter_upwards [h1, h2] with w hw1 hw2
      simp [hw1, hw2]
    rw [(b66m_planarTraceDensity_constant_germ hF).self_of_nhds,
      (b66m_planarTraceDensity_constant_germ h1).self_of_nhds,
      (b66m_planarTraceDensity_constant_germ h2).self_of_nhds]
    simp
  by_cases hz : z = 0
  · subst z
    exact hsame 1 hχ0 hψ0
  by_cases hs : z ∈ tsupport χ ∪ tsupport ψ
  · have hc := hχ.differentiable (by simp) z
    have hp := hψ.differentiable (by simp) z
    unfold b66m_planarTraceDensity
    rw [b66m_planar_trace_product (F := fun w => χ w - ψ w) (hc.sub hp) (hG z hs hz), fderiv_fun_sub hc hp]
    simp only [ContinuousLinearMap.sub_apply]
    ring
  · exact hsame 0
      (notMem_tsupport_iff_eventuallyEq.mp (fun h => hs (Or.inl h)))
      (notMem_tsupport_iff_eventuallyEq.mp (fun h => hs (Or.inr h)))

open scoped ContDiff in
theorem b66m_cutoff_trace_independent {χ ψ G : ℂ → ℂ}
    (hχ : ContDiff ℝ ∞ χ) (hψ : ContDiff ℝ ∞ ψ)
    (hcχ : HasCompactSupport χ) (hcψ : HasCompactSupport ψ)
    (hχ0 : χ =ᶠ[𝓝 0] 1) (hψ0 : ψ =ᶠ[𝓝 0] 1)
    (hG : ∀ z ∈ tsupport χ ∪ tsupport ψ, z ≠ 0 → AnalyticAt ℂ G z)
    (hiχ : MeasureTheory.Integrable (fun z => b66m_planarTraceDensity χ z * G z))
    (hiψ : MeasureTheory.Integrable (fun z => b66m_planarTraceDensity ψ z * G z)) :
    (∫ z : ℂ, b66m_planarTraceDensity χ z * G z) =
      ∫ z : ℂ, b66m_planarTraceDensity ψ z * G z := by
  obtain ⟨hF, hcF⟩ := b66m_cutoff_correction_smooth hχ hψ hcχ hcψ hχ0 hψ0 hG
  have hz := b66m_planar_stokes hF hcF
  change (∫ z : ℂ, b66m_planarTraceDensity (fun w => (χ w - ψ w) * G w) z) = 0 at hz
  simp_rw [b66m_cutoff_correction_derivative hχ hψ hχ0 hψ0 hG] at hz
  rw [MeasureTheory.integral_sub hiχ hiψ] at hz
  exact sub_eq_zero.mp hz

open scoped ContDiff in
theorem b66m_planarTraceDensity_smooth {χ : ℂ → ℂ} (hχ : ContDiff ℝ ∞ χ) :
    ContDiff ℝ ∞ (b66m_planarTraceDensity χ) := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ χ) := hχ.fderiv_right (by simp)
  exact (contDiff_const.mul (hd.clm_apply contDiff_const)).sub
    (hd.clm_apply contDiff_const)

theorem b66m_planarTraceDensity_compact {χ : ℂ → ℂ} (hc : HasCompactSupport χ) :
    HasCompactSupport (b66m_planarTraceDensity χ) := by
  exact ((hc.fderiv_apply (𝕜 := ℝ) 1).mul_left).sub
    (hc.fderiv_apply (𝕜 := ℝ) Complex.I)

open scoped ContDiff in
theorem b66m_cutoff_density_integrable {χ G : ℂ → ℂ} (hχ : ContDiff ℝ ∞ χ)
    (hc : HasCompactSupport χ) (hχ0 : χ =ᶠ[𝓝 0] 1)
    (hG : ∀ z ∈ tsupport χ, z ≠ 0 → AnalyticAt ℂ G z) :
    MeasureTheory.Integrable (fun z => b66m_planarTraceDensity χ z * G z) := by
  have hs : ContDiff ℝ ∞ (fun z => b66m_planarTraceDensity χ z * G z) := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z = 0
    · subst z
      apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
      filter_upwards [b66m_planarTraceDensity_constant_germ hχ0] with z hzero
      simp only [Pi.zero_apply] at hzero
      simp [hzero]
    by_cases hm : z ∈ tsupport χ
    · exact (b66m_planarTraceDensity_smooth hχ).contDiffAt.mul
        ((hG z hm hz).contDiffAt.restrict_scalars ℝ)
    · apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
      filter_upwards [b66m_planarTraceDensity_constant_germ
        (notMem_tsupport_iff_eventuallyEq.mp hm)] with w hw
      simp only [Pi.zero_apply] at hw
      simp [hw]
  exact hs.continuous.integrable_of_hasCompactSupport
    (b66m_planarTraceDensity_compact hc).mul_right

open scoped ContDiff in
theorem b66m_residue_trace_cutoff {G χ : ℂ → ℂ} (hmero : MeromorphicAt G 0)
    (hχ : ContDiff ℝ ∞ χ) (hcχ : HasCompactSupport χ) (hχ0 : χ =ᶠ[𝓝 0] 1)
    (hGχ : ∀ z ∈ tsupport χ, z ≠ 0 → AnalyticAt ℂ G z)
    (hiχ : MeasureTheory.Integrable (fun z => b66m_planarTraceDensity χ z * G z)) :
    TauCeti.Contour.residue G 0 = -(2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
      ∫ z : ℂ, b66m_planarTraceDensity χ z * G z := by
  have hA : ∀ᶠ z in 𝓝 (0 : ℂ), z ≠ 0 → AnalyticAt ℂ G z := by
    simpa only [eventually_nhdsWithin_iff, mem_compl_singleton_iff] using
      hmero.eventually_analyticAt
  obtain ⟨ε, hε, hA⟩ := Metric.eventually_nhds_iff.mp hA
  obtain ⟨r, hr, hlocal⟩ := b66m_local_residue_trace hmero
  let b := min r ε / 2
  let a := b / 2
  have hb : 0 < b := by dsimp [b]; positivity
  have ha : 0 < a := by dsimp [a]; positivity
  have hab : a < b := by dsimp [a]; linarith
  have hbr : b < r := by
    dsimp [b]
    have := min_le_left r ε
    linarith [lt_min hr hε]
  have hbε : b < ε := by
    dsimp [b]
    have := min_le_right r ε
    linarith [lt_min hr hε]
  let ψ : ℂ → ℂ := fun z => (b4c_residue_profile a b ‖z‖ : ℂ)
  have hψ : ContDiff ℝ ∞ ψ :=
    Complex.ofRealCLM.contDiff.comp (b4c_residue_profile_radial_smooth ha hab)
  have hcψ : HasCompactSupport ψ :=
    (b4c_residue_profile_radial_compact hab).comp_left Complex.ofReal_zero
  have hψ0 : ψ =ᶠ[𝓝 0] 1 := by
    filter_upwards [b4c_residue_profile_radial_one ha hab] with z hz
    change (b4c_residue_profile a b ‖z‖ : ℂ) = 1
    rw [hz, Complex.ofReal_one]
  have hsψ : tsupport ψ ⊆ Metric.closedBall 0 b :=
    (tsupport_comp_subset Complex.ofReal_zero _).trans
      (b4c_residue_profile_radial_support hab)
  have hgψ : ∀ z ∈ tsupport ψ, z ≠ 0 → AnalyticAt ℂ G z := by
    intro z hz hzne
    apply hA
    · have hn := hsψ hz
      rw [Metric.mem_closedBall, dist_zero_right] at hn
      simpa only [dist_zero_right] using hn.trans_lt hbε
    · exact hzne
  have hiψ : MeasureTheory.Integrable (fun z => b66m_planarTraceDensity ψ z * G z) := by
    have hi := b4c_residue_density_integrable ha hab (G := G) (fun z hz =>
      hA (by simpa only [dist_zero_right] using hz.2.trans_lt hbε)
        (norm_pos_iff.mp (ha.trans_le hz.1)))
    convert hi using 1
    funext z
    rw [show b66m_planarTraceDensity ψ z =
      ((deriv (b4c_residue_profile a b) ‖z‖ : ℝ) : ℂ) *
        (z * Complex.I / ‖z‖) from b4c_residue_profile_density ha hab z]
  have heq := b66m_cutoff_trace_independent hχ hψ hcχ hcψ hχ0 hψ0
    (fun z hz hzne => hz.elim (fun h => hGχ z h hzne) (fun h => hgψ z h hzne)) hiχ hiψ
  rw [heq]
  exact hlocal a b ha hab hbr

open scoped ContDiff in
theorem b66m_residue_trace_smooth_cutoff {G χ : ℂ → ℂ} (hmero : MeromorphicAt G 0)
    (hχ : ContDiff ℝ ∞ χ) (hcχ : HasCompactSupport χ) (hχ0 : χ =ᶠ[𝓝 0] 1)
    (hGχ : ∀ z ∈ tsupport χ, z ≠ 0 → AnalyticAt ℂ G z) :
    TauCeti.Contour.residue G 0 = -(2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
      ∫ z : ℂ, b66m_planarTraceDensity χ z * G z := by
  exact b66m_residue_trace_cutoff hmero hχ hcχ hχ0 hGχ
    (b66m_cutoff_density_integrable hχ hcχ hχ0 hGχ)

theorem b66m_re01_wedge_basis (R : rf8_SharedFamily) (t : b6t_polydisc mr_base)
    (β : b4c_Smooth01 ℂ (rf8_fibre R.C t)) (θ : b3_HolForm ℂ (rf8_fibre R.C t))
    (x : rf8_fibre R.C t) (e : ℂ) :
    b3Forms_wedgeForm (RiemannRochAna_re01 β) (b3Forms_reForm θ) x
      ![e, Complex.I • e] = -(β.val ⟨x, e⟩ * θ.val ⟨x, e⟩).im := by
  have hβ := RiemannRochAna_re01_I β x e
  change (β.val ⟨x, Complex.I • e⟩).re = (β.val ⟨x, e⟩).im at hβ
  have hθ : θ.val ⟨x, Complex.I • e⟩ = Complex.I * θ.val ⟨x, e⟩ := by
    simpa only [b3Forms_holCLM_apply, smul_eq_mul] using
      (b3Forms_holCLM θ x).map_smul Complex.I e
  rw [b3Forms_wedgeForm, b3Forms_wedge_apply]
  change (β.val ⟨x, e⟩).re * (θ.val ⟨x, Complex.I • e⟩).re -
    (β.val ⟨x, Complex.I • e⟩).re * (θ.val ⟨x, e⟩).re = _
  rw [hβ, hθ]
  simp only [Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul,
    zero_sub, Complex.mul_im]
  ring

theorem b66m_re01_wedge_local (R : rf8_SharedFamily) (t : b6t_polydisc mr_base)
    (β : b4c_Smooth01 ℂ (rf8_fibre R.C t)) (θ : b3_HolForm ℂ (rf8_fibre R.C t))
    (q : rf8_fibre R.C t) (r : ℝ)
    (hr : ∀ z : ℂ, ‖z‖ < r → b3Rest_ζ (Module.finrank_self ℂ) q z ∈ (chartAt ℂ q).target)
    (hs : tsupport (RiemannRochAna_re01 β) ⊆ b3Rest_reg (Module.finrank_self ℂ) q r) :
    b3Forms_integral (b3Rest_b (Module.finrank_self ℂ))
      (b3Forms_wedgeForm (RiemannRochAna_re01 β) (b3Forms_reForm θ)) =
      ∫ z : ℂ in Metric.ball 0 r,
        (b3Rest_coef (Module.finrank_self ℂ) (b3Forms_reForm θ) q z *
          starRingEnd ℂ (b3Rest_coef (Module.finrank_self ℂ)
            (b3Forms_star (RiemannRochAna_re01 β)) q z)).re := by
  letI : Fact (Module.finrank ℂ ℂ = 1) := ⟨Module.finrank_self ℂ⟩
  have hβ := RiemannRochAna_re01_smooth β
  have hs' : tsupport (b3Forms_star (RiemannRochAna_re01 β)) ⊆
      b3Rest_reg (Module.finrank_self ℂ) q r := by
    apply Subset.trans (b := tsupport (RiemannRochAna_re01 β)) _ hs
    apply closure_mono
    intro p hp hzero
    apply hp
    simp only [b3Forms_star, hzero, b3Rest_starPt_zero]
  have hc := b3Forms_pairing_comm (b3Rest_b (Module.finrank_self ℂ))
    (RiemannRochAna_re01 β) (b3Forms_reForm θ)
  change b3Forms_integral _ (b3Forms_wedgeForm (b3Forms_reForm θ) (RiemannRochAna_re01 β)) =
    -b3Forms_integral _ (b3Forms_wedgeForm (RiemannRochAna_re01 β) (b3Forms_reForm θ)) at hc
  have ht := b3Rest_inner_star_eq
    (b3Rest_SF.mk (b3Forms_reForm θ) (b3Forms_isSmooth_reForm θ)) hβ
  change b3Rest_inner (Module.finrank_self ℂ) (b3Forms_reForm θ)
    (b3Forms_star (RiemannRochAna_re01 β)) = -_ at ht
  simp only [b3Rest_SF.form_mk] at ht
  rw [hc, neg_neg] at ht
  rw [← ht]
  exact b3Rest_inner_eq_disc (Module.finrank_self ℂ) (b3Forms_isSmooth_reForm θ)
    hβ.star q hr hs'

theorem b66m_dolbeaultIntegral_local (R : rf8_SharedFamily) (t : b6t_polydisc mr_base)
    (β : b4c_Smooth01 ℂ (rf8_fibre R.C t)) (θ : b3_HolForm ℂ (rf8_fibre R.C t))
    (q : rf8_fibre R.C t) (r : ℝ)
    (hr : ∀ z : ℂ, ‖z‖ < r → b3Rest_ζ (Module.finrank_self ℂ) q z ∈ (chartAt ℂ q).target)
    (hs : tsupport (RiemannRochAna_re01 β) ⊆ b3Rest_reg (Module.finrank_self ℂ) q r) :
    b66m_dolbeaultIntegral R t β θ =
      2 * ((∫ z : ℂ in Metric.ball 0 r,
        (b3Rest_coef (Module.finrank_self ℂ) (b3Forms_reForm θ) q z *
          starRingEnd ℂ (b3Rest_coef (Module.finrank_self ℂ)
            (b3Forms_star (RiemannRochAna_re01 β)) q z)).re : ℝ) -
        Complex.I * (∫ z : ℂ in Metric.ball 0 r,
          (b3Rest_coef (Module.finrank_self ℂ) (b3Forms_reForm (Complex.I • θ)) q z *
            starRingEnd ℂ (b3Rest_coef (Module.finrank_self ℂ)
              (b3Forms_star (RiemannRochAna_re01 β)) q z)).re : ℝ)) := by
  rw [b66m_dolbeaultIntegral, b66m_re01_wedge_local R t β θ q r hr hs,
    b66m_re01_wedge_local R t β (Complex.I • θ) q r hr hs]

open scoped ContDiff in
theorem b66m_cutoff_tau_smooth (R : rf8_SharedFamily) (t : b6t_polydisc mr_base)
    (ρ : SmoothPartitionOfUnity (b66k_Index R) 𝓘(ℝ, ℂ) (rf8_fibre R.C t) univ)
    (hρ : ρ.IsSubordinate fun c => {y | y.val ∈ (R.atlas.A c).source})
    (u : b66k_Cochain R) (hu : u ∈ b66g_scalarCycles R t) (a : b66k_Index R)
    (χ : rf8_fibre R.C t → ℝ) (hχ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ χ)
    (hs : tsupport χ ⊆ {y | y.val ∈ (R.atlas.A a).source}) :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞
      (fun y => (χ y : ℂ) * b66m_sc_tau R t ρ u a y) := by
  intro y
  by_cases hy : y ∈ tsupport χ
  · exact (Complex.ofRealCLM.contMDiff.comp hχ).contMDiffAt.mul
      (b66m_sc_tau_smooth R t ρ hρ hu a y (hs hy))
  · apply (contMDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hy] with z hz
    simp only [Pi.zero_apply] at hz
    simp [hz]

def b66m_traceRegularization (R : rf8_SharedFamily) (t : b6t_polydisc mr_base)
    (ρ : SmoothPartitionOfUnity (b66k_Index R) 𝓘(ℝ, ℂ) (rf8_fibre R.C t) univ)
    (u : b66k_Cochain R) (v : b66k_Index R → ℂ → ℂ) (S : Finset R.C)
    (χ : S → rf8_fibre R.C t → ℝ) : rf8_fibre R.C t → ℂ :=
  fun y => ((1 - ∑ i, χ i y : ℝ) : ℂ) * b66m_tracePotential R t ρ u v y +
    ∑ i : S, (χ i y : ℂ) * b66m_sc_tau R t ρ u (t, i.val) y

open scoped ContDiff in
theorem b66m_traceRegularization_smooth (R : rf8_SharedFamily) (t : b6t_polydisc mr_base)
    (ρ : SmoothPartitionOfUnity (b66k_Index R) 𝓘(ℝ, ℂ) (rf8_fibre R.C t) univ)
    (hρ : ρ.IsSubordinate fun c => {y | y.val ∈ (R.atlas.A c).source})
    (u : b66k_Cochain R) (hu : u ∈ b66g_scalarCycles R t)
    (S : Finset R.C) (v : b66k_Index R → ℂ → ℂ)
    (hr : ∀ a z, z ∈ b66k_domain R t a →
      ((R.atlas.A a).symm (t.val, z)).2 ∉ S → AnalyticAt ℂ (v a) z)
    (hv : ∀ a b x, x ∉ S → (t, x) ∈ (R.atlas.A a).source →
      (t, x) ∈ (R.atlas.A b).source → u a b x = b66g_scalarBoundary R t v a b x)
    (χ : S → rf8_fibre R.C t → ℝ)
    (hχ : ∀ i, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ (χ i))
    (hs : ∀ i, tsupport (χ i) ⊆ {y | y.val ∈ (R.atlas.A (t, i.val)).source})
    (hz : ∀ y : rf8_fibre R.C t, y.val.2 ∈ S →
      (fun z => 1 - ∑ i, χ i z) =ᶠ[𝓝 y] 0) :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (b66m_traceRegularization R t ρ u v S χ) := by
  have hcut : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ (fun y => 1 - ∑ i, χ i y) :=
    contMDiff_const.sub (ContMDiff.sum fun i _ => hχ i)
  exact (b66m_tracePotential_cutoff_smooth R t ρ hρ u hu S v hr hv _ hcut hz).add
    (ContMDiff.sum fun i _ => b66m_cutoff_tau_smooth R t ρ hρ u hu (t, i.val)
      (χ i) (hχ i) (hs i))

open scoped ContDiff in
theorem b66m_pole_cutoffs (R : rf8_SharedFamily) (t : b6t_polydisc mr_base) (S : Finset R.C) :
    ∃ χ : S → rf8_fibre R.C t → ℝ, ∀ i,
      ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ (χ i) ∧
      χ i =ᶠ[𝓝 (b66m_sc_pt R t i.val)] 1 ∧
      tsupport (χ i) ⊆ {y | y.val ∈ (R.atlas.A (t, i.val)).source} ∧
      ∀ j : S, j ≠ i → b66m_sc_pt R t j.val ∉ tsupport (χ i) := by
  have h (i : S) : ∃ χ : rf8_fibre R.C t → ℝ,
      ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ χ ∧
      χ =ᶠ[𝓝 (b66m_sc_pt R t i.val)] 1 ∧
      tsupport χ ⊆ {y | y.val ∈ (R.atlas.A (t, i.val)).source} ∧
      ∀ j : S, j ≠ i → b66m_sc_pt R t j.val ∉ tsupport χ := by
    let T : Finset (rf8_fibre R.C t) :=
      (Finset.univ.erase i).image (fun j : S => b66m_sc_pt R t j.val)
    have hi : b66m_sc_pt R t i.val ∉ T := by
      simp only [T, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true,
        not_exists, not_and]
      intro j hji heq
      exact hji (Subtype.ext ((b66m_sc_pt R t).injective heq))
    have hU : {y : rf8_fibre R.C t |
        y.val ∈ (R.atlas.A (t, i.val)).source} ∩ (T : Set (rf8_fibre R.C t))ᶜ ∈
        𝓝 (b66m_sc_pt R t i.val) := by
      apply inter_mem
      · exact (b66m_sc_open_source R t (t, i.val)).mem_nhds (R.atlas.hA _).1
      · exact T.finite_toSet.isClosed.isOpen_compl.mem_nhds hi
    obtain ⟨χ, hχ, hχ1, hs⟩ := RiemannRochAna_cutoff (Module.finrank_self ℂ) _ hU
    refine ⟨χ, hχ, hχ1, fun y hy => (hs hy).1, ?_⟩
    intro j hji hmem
    have hj : b66m_sc_pt R t j.val ∈ T := by
      apply Finset.mem_image.mpr
      exact ⟨j, Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩, rfl⟩
    exact (hs hmem).2 hj
  choose χ hχ using h
  exact ⟨χ, hχ⟩

theorem b66m_pole_cutoff_complement (R : rf8_SharedFamily) (t : b6t_polydisc mr_base)
    (S : Finset R.C) (χ : S → rf8_fibre R.C t → ℝ)
    (h1 : ∀ i, χ i =ᶠ[𝓝 (b66m_sc_pt R t i.val)] 1)
    (hsep : ∀ i j : S, j ≠ i → b66m_sc_pt R t j.val ∉ tsupport (χ i)) :
    ∀ y : rf8_fibre R.C t, y.val.2 ∈ S →
      (fun z => 1 - ∑ i, χ i z) =ᶠ[𝓝 y] 0 := by
  intro y hy
  let i : S := ⟨y.val.2, hy⟩
  have hp : b66m_sc_pt R t i.val = y := b66m_sc_fibre_mk R t y
  have hterm (j : S) : ∀ᶠ z in 𝓝 y, χ j z = if j = i then 1 else 0 := by
    by_cases hj : j = i
    · subst j
      have h := h1 i
      rw [hp] at h
      filter_upwards [h] with z hz
      simpa only [Pi.one_apply, ite_true] using hz
    · have h0 : χ j =ᶠ[𝓝 y] 0 := by
        rw [← hp]
        exact notMem_tsupport_iff_eventuallyEq.mp (hsep j i (Ne.symm hj))
      filter_upwards [h0] with z hz
      simpa only [if_neg hj, Pi.zero_apply] using hz
  filter_upwards [Filter.eventually_all.mpr hterm] with z hz
  simp only [hz]
  simp

open scoped ContDiff in
theorem b66m_traceRegularization_exists (R : rf8_SharedFamily) (t : b6t_polydisc mr_base)
    (ρ : SmoothPartitionOfUnity (b66k_Index R) 𝓘(ℝ, ℂ) (rf8_fibre R.C t) univ)
    (hρ : ρ.IsSubordinate fun c => {y | y.val ∈ (R.atlas.A c).source})
    (u : b66k_Cochain R) (hu : u ∈ b66g_scalarCycles R t)
    (S : Finset R.C) (v : b66k_Index R → ℂ → ℂ)
    (hr : ∀ a z, z ∈ b66k_domain R t a →
      ((R.atlas.A a).symm (t.val, z)).2 ∉ S → AnalyticAt ℂ (v a) z)
    (hv : ∀ a b x, x ∉ S → (t, x) ∈ (R.atlas.A a).source →
      (t, x) ∈ (R.atlas.A b).source → u a b x = b66g_scalarBoundary R t v a b x)
    : ∃ χ : S → rf8_fibre R.C t → ℝ,
      (∀ i, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ (χ i) ∧
        χ i =ᶠ[𝓝 (b66m_sc_pt R t i.val)] 1 ∧
        tsupport (χ i) ⊆ {y | y.val ∈ (R.atlas.A (t, i.val)).source} ∧
        ∀ j : S, j ≠ i → b66m_sc_pt R t j.val ∉ tsupport (χ i)) ∧
      ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (b66m_traceRegularization R t ρ u v S χ) := by
  obtain ⟨χ, hχ⟩ := b66m_pole_cutoffs R t S
  refine ⟨χ, hχ, ?_⟩
  exact b66m_traceRegularization_smooth R t ρ hρ u hu S v hr hv χ
    (fun i => (hχ i).1) (fun i => (hχ i).2.2.1)
    (b66m_pole_cutoff_complement R t S χ (fun i => (hχ i).2.1)
      (fun i => (hχ i).2.2.2))

theorem b66m_traceRegularization_value (R : rf8_SharedFamily) (t : b6t_polydisc mr_base)
    (ρ : SmoothPartitionOfUnity (b66k_Index R) 𝓘(ℝ, ℂ) (rf8_fibre R.C t) univ)
    (hρ : ρ.IsSubordinate fun c => {y | y.val ∈ (R.atlas.A c).source})
    (u : b66k_Cochain R) (hu : u ∈ b66g_scalarCycles R t)
    (S : Finset R.C) (v : b66k_Index R → ℂ → ℂ)
    (hv : ∀ a b x, x ∉ S → (t, x) ∈ (R.atlas.A a).source →
      (t, x) ∈ (R.atlas.A b).source → u a b x = b66g_scalarBoundary R t v a b x)
    (χ : S → rf8_fibre R.C t → ℝ)
    (hs : ∀ i, tsupport (χ i) ⊆ {y | y.val ∈ (R.atlas.A (t, i.val)).source})
    (y : rf8_fibre R.C t) (hy : y.val.2 ∉ S) :
    b66m_traceRegularization R t ρ u v S χ y = b66m_tracePotential R t ρ u v y +
      ∑ i : S, (χ i y : ℂ) * v (t, i.val) (b66m_sc_slice R t (t, i.val) y) := by
  have hterm (i : S) : (χ i y : ℂ) * b66m_sc_tau R t ρ u (t, i.val) y =
      (χ i y : ℂ) * b66m_tracePotential R t ρ u v y +
        (χ i y : ℂ) * v (t, i.val) (b66m_sc_slice R t (t, i.val) y) := by
    by_cases hz : χ i y = 0
    · simp [hz]
    · have hys := hs i (subset_tsupport _ (Function.mem_support.mpr hz))
      rw [b66m_tracePotential_local R t ρ hρ u hu S v hv (t, i.val) y hy hys]
      ring
  unfold b66m_traceRegularization
  push_cast
  simp only [hterm, Finset.sum_add_distrib, ← Finset.sum_mul]
  ring

end HodgeLean.Foundations.Program
