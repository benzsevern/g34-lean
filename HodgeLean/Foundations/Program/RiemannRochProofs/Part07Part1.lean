module

public import HodgeLean.Foundations.Program.RiemannRochProofs.Part06

@[expose] public section
set_option maxHeartbeats 400000
noncomputable section
open Manifold Set Filter Topology
open TauCeti.Contour
open MeasureTheory
open scoped ContDiff
namespace HodgeLean.Foundations.Program
attribute [local instance] b4cov_sphChartedSpace b4cov_sph_isManifold
local instance (p : Prop) : Decidable p := Classical.propDecidable p
variable {E C : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace C] [ChartedSpace E C] [IsManifold 𝓘(ℂ, E) ω C]

/-- RiemannRochAna: vanishing of a smooth Dolbeault class is equivalent to existence of a smooth potential. -/
theorem RiemannRochAna_class_eq_zero_iff (hE : Module.finrank ℂ E = 1)
    (β : b4c_Smooth01 E C) :
    (Submodule.Quotient.mk β : b4c_Dolbeault01 E C) = 0 ↔
      ∃ u : b4c_SmoothFun E C, b4c_dbar E C u = β.1 := by
  rw [Submodule.Quotient.mk_eq_zero]
  change β.1 ∈ Submodule.span ℂ
    (b4c_dbar E C '' (b4c_SmoothFun E C : Set (C → ℂ))) ↔ _
  rw [← SetLike.mem_coe, b4c_dbar_image_eq_aux hE]
  constructor
  · rintro ⟨u, hu, he⟩
    exact ⟨⟨u, hu⟩, he⟩
  · rintro ⟨u, hu⟩
    exact ⟨u, u.property, hu⟩

/-- RiemannRochAna: in genus zero every smooth Dolbeault form has a smooth potential. -/
theorem RiemannRochAna_dbar_surjective_of_genus_zero [T2Space C] [CompactSpace C]
    [ConnectedSpace C] (hE : Module.finrank ℂ E = 1)
    (hg : Module.finrank ℂ (b3_HolForm E C) = 0) (β : b4c_Smooth01 E C) :
    ∃ u : b4c_SmoothFun E C, b4c_dbar E C u = β.1 := by
  obtain ⟨hf, hd⟩ := b4c_dolbeault_finite_aux (C := C) hE
  letI := hf
  have hz : Module.finrank ℂ (b4c_Dolbeault01 E C) = 0 := hd.trans hg
  haveI : Subsingleton (b4c_Dolbeault01 E C) :=
    (Module.finrank_eq_zero_iff_of_free ℂ _).mp hz
  exact (RiemannRochAna_class_eq_zero_iff hE β).mp (Subsingleton.elim _ _)

/-- RiemannRochAna: any genus-plus-one smooth Dolbeault forms have a nontrivial linear combination with a smooth potential. -/
theorem RiemannRochAna_obstruction_dependence [T2Space C] [CompactSpace C]
    [ConnectedSpace C] (hE : Module.finrank ℂ E = 1)
    (β : Fin (Module.finrank ℂ (b3_HolForm E C) + 1) → b4c_Smooth01 E C) :
    ∃ c : Fin (Module.finrank ℂ (b3_HolForm E C) + 1) → ℂ,
      (∃ j, c j ≠ 0) ∧ ∃ u : b4c_SmoothFun E C,
        b4c_dbar E C u = (∑ j, c j • β j).1 := by
  obtain ⟨hf, hd⟩ := b4c_dolbeault_finite_aux (C := C) hE
  letI := hf
  let P := (Submodule.span ℂ (b4c_dbar E C '' (b4c_SmoothFun E C : Set (C → ℂ)))).comap
    (b4c_Smooth01 E C).subtype
  have hdep : ¬ LinearIndependent ℂ (fun j ↦ P.mkQ (β j)) := by
    intro hi
    have hh := hi.fintype_card_le_finrank
    simp only [Fintype.card_fin] at hh
    change Module.finrank ℂ (b3_HolForm E C) + 1 ≤ Module.finrank ℂ (b4c_Dolbeault01 E C) at hh
    omega
  obtain ⟨c, hc, j, hj⟩ := Fintype.not_linearIndependent_iff.mp hdep
  refine ⟨c, ⟨j, hj⟩, (RiemannRochAna_class_eq_zero_iff hE _).mp ?_⟩
  change P.mkQ (∑ j, c j • β j) = 0
  simpa only [map_sum, map_smul] using hc

#print axioms RiemannRochAna_class_eq_zero_iff
#print axioms RiemannRochAna_dbar_surjective_of_genus_zero
#print axioms RiemannRochAna_obstruction_dependence

/-- RiemannRochAna: the reciprocal affine coordinate defines a holomorphic sphere-valued map at its pole. -/
theorem RiemannRochAna_inverse_coe_holomorphic :
    ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω
      (fun z : ℂ ↦ b4cov_sphInv (z : OnePoint ℂ)) := by
  have ht : b4cov_chartInf.target = Set.univ := by
    ext z
    simp only [b4cov_chartInf, OpenPartialHomeomorph.trans_target,
      Homeomorph.toOpenPartialHomeomorph_target, Set.preimage_univ, Set.inter_univ,
      b4cov_chart0_target, Set.mem_univ]
  have h := contMDiffOn_chart_symm (I := 𝓘(ℂ, ℂ)) (n := ω)
    (x := (OnePoint.infty : OnePoint ℂ))
  rw [b4cov_chartAt_infty, ht] at h
  have he : (fun z : ℂ ↦ b4cov_sphInv (z : OnePoint ℂ)) = b4cov_chartInf.symm :=
    funext fun z ↦ (b4cov_chartInf_symm z).symm
  rw [he]
  exact contMDiffOn_univ.mp h

#print axioms RiemannRochAna_inverse_coe_holomorphic

/-- RiemannRochAna: a nonzero simple principal part minus an analytic function extends holomorphically to the sphere. -/
theorem RiemannRochAna_simple_pole_extension {a : ℂ} (ha : a ≠ 0)
    {u : ℂ → ℂ} (hu : AnalyticAt ℂ u 0) :
    ∃ F : ℂ → OnePoint ℂ, ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω F 0 ∧
      F 0 = OnePoint.infty ∧ ∀ᶠ z in 𝓝[≠] (0 : ℂ),
        F z = ((a / z - u z : ℂ) : OnePoint ℂ) := by
  let d : ℂ → ℂ := fun z ↦ a - z * u z
  have hd : AnalyticAt ℂ d 0 := analyticAt_const.sub (analyticAt_id.mul hu)
  have hd0 : d 0 ≠ 0 := by simpa [d] using ha
  have hq : AnalyticAt ℂ (fun z ↦ z / d z) 0 := analyticAt_id.div hd hd0
  refine ⟨fun z ↦ b4cov_sphInv ((z / d z : ℂ) : OnePoint ℂ), ?_, ?_, ?_⟩
  · exact RiemannRochAna_inverse_coe_holomorphic.contMDiffAt.comp 0
      hq.contDiffAt.contMDiffAt
  · simp
  · filter_upwards [nhdsWithin_le_nhds (hd.continuousAt.eventually_ne hd0),
      self_mem_nhdsWithin] with z hdz hz
    have hz0 : z ≠ 0 := hz
    rw [b4cov_sphInv_coe (div_ne_zero hz0 hdz)]
    congr 1
    dsimp only [d]
    field_simp

#print axioms RiemannRochAna_simple_pole_extension

section RiemannRochAnaPrincipalParts

attribute [local instance] b3Forms_isManifold_real

/-- RiemannRochAna: a smooth cutoff supported in a prescribed neighbourhood is one near its centre. -/
theorem RiemannRochAna_cutoff [T2Space C] (hE : Module.finrank ℂ E = 1)
    (x : C) {U : Set C} (hU : U ∈ 𝓝 x) :
    ∃ χ : C → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ χ ∧
      χ =ᶠ[𝓝 x] 1 ∧ tsupport χ ⊆ U := by
  letI : FiniteDimensional ℂ E := Module.finite_of_finrank_eq_succ hE
  letI : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
  obtain ⟨χ, _, hχ⟩ := (SmoothBumpFunction.nhds_basis_tsupport
    (I := 𝓘(ℝ, E)) x).mem_iff.mp hU
  exact ⟨χ, χ.contMDiff, χ.eventuallyEq_one, hχ⟩

/-- RiemannRochAna: the centred scalar chart coordinate. -/
def RiemannRochAna_coordinate (hE : Module.finrank ℂ E = 1) (x y : C) : ℂ :=
  (b4cov_lineEquiv hE).symm (extChartAt 𝓘(ℂ, E) x y - extChartAt 𝓘(ℂ, E) x x)

/-- RiemannRochAna: the centred coordinate vanishes at its centre. -/
theorem RiemannRochAna_coordinate_self (hE : Module.finrank ℂ E = 1) (x : C) :
    RiemannRochAna_coordinate hE x x = 0 := by
  simp only [RiemannRochAna_coordinate, sub_self, map_zero]

/-- RiemannRochAna: within its chart the centred coordinate vanishes only at its centre. -/
theorem RiemannRochAna_coordinate_ne (hE : Module.finrank ℂ E = 1) (x y : C)
    (hy : y ∈ (extChartAt 𝓘(ℂ, E) x).source) (hne : y ≠ x) :
    RiemannRochAna_coordinate hE x y ≠ 0 := by
  intro hz
  have hh : extChartAt 𝓘(ℂ, E) x y = extChartAt 𝓘(ℂ, E) x x := by
    apply sub_eq_zero.mp
    exact (b4cov_lineEquiv hE).symm.injective (hz.trans (map_zero _).symm)
  exact hne ((extChartAt 𝓘(ℂ, E) x).injOn hy (mem_extChartAt_source x) hh)

/-- RiemannRochAna: the centred coordinate is analytic on its chart. -/
theorem RiemannRochAna_coordinate_analytic (hE : Module.finrank ℂ E = 1) (x y : C)
    (hy : y ∈ (extChartAt 𝓘(ℂ, E) x).source) :
    ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ω (RiemannRochAna_coordinate hE x) y := by
  exact (b4cov_lineEquiv hE).symm.contDiff.contMDiff.contMDiffAt.comp y
    ((contMDiffAt_extChartAt' (by simpa only [extChartAt_source] using hy)).sub contMDiffAt_const)

/-- RiemannRochAna: a cutoff simple principal part is smooth away from its centre. -/
theorem RiemannRochAna_cutoff_principal_smooth [T2Space C]
    (hE : Module.finrank ℂ E = 1) (x : C) (χ : C → ℝ)
    (hχ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ χ)
    (hs : tsupport χ ⊆ (extChartAt 𝓘(ℂ, E) x).source) (y : C) (hy : y ≠ x) :
    ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞
      (fun z ↦ (χ z : ℂ) / RiemannRochAna_coordinate hE x z) y := by
  by_cases hys : y ∈ tsupport χ
  · have hc := RiemannRochAna_coordinate_analytic hE x y (hs hys)
    have hcr : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞
        (RiemannRochAna_coordinate hE x) y :=
      (b3A_contMDiffWithinAt_real hc).of_le (by simp)
    exact (Complex.ofRealCLM.contMDiff.contMDiffAt.comp y hχ.contMDiffAt).mul
      ((contDiffAt_inv (𝕜 := ℝ) (RiemannRochAna_coordinate_ne hE x y (hs hys) hy)).contMDiffAt.comp y hcr)
  · apply (contMDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hys] with z hz
    simp only [show χ z = 0 from hz, Complex.ofReal_zero, zero_div]

/-- RiemannRochAna: a cutoff simple principal part agrees with the reciprocal coordinate near its centre. -/
theorem RiemannRochAna_cutoff_principal_germ (hE : Module.finrank ℂ E = 1)
    (x : C) (χ : C → ℝ) (hχ : χ =ᶠ[𝓝 x] 1) :
    (fun z ↦ (χ z : ℂ) / RiemannRochAna_coordinate hE x z) =ᶠ[𝓝 x]
      (fun z ↦ (RiemannRochAna_coordinate hE x z)⁻¹) := by
  filter_upwards [hχ] with z hz
  simp only [show χ z = 1 from hz, Complex.ofReal_one, one_div]

/-- RiemannRochAna: cutoff simple principal parts have support inside the cutoff support. -/
theorem RiemannRochAna_cutoff_principal_support (hE : Module.finrank ℂ E = 1)
    (x : C) (χ : C → ℝ) :
    tsupport (fun z ↦ (χ z : ℂ) / RiemannRochAna_coordinate hE x z) ⊆ tsupport χ := by
  apply closure_mono
  intro z hz
  contrapose! hz
  simp only [Function.mem_support, not_not] at hz ⊢
  simp only [hz, Complex.ofReal_zero, zero_div]

#print axioms RiemannRochAna_cutoff
#print axioms RiemannRochAna_coordinate_self
#print axioms RiemannRochAna_coordinate_ne
#print axioms RiemannRochAna_coordinate_analytic
#print axioms RiemannRochAna_cutoff_principal_smooth
#print axioms RiemannRochAna_cutoff_principal_germ
#print axioms RiemannRochAna_cutoff_principal_support

section
set_option backward.isDefEq.respectTransparency false

/-- RiemannRochAna: the conjugate differential depends only on the local germ. -/
theorem RiemannRochAna_dbar_congr {u v : C → ℂ} {x : C}
    (h : u =ᶠ[𝓝 x] v) (w : E) :
    b4c_dbar E C u ⟨x, w⟩ = b4c_dbar E C v ⟨x, w⟩ := by
  have hd := h.mfderiv_eq (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, ℂ))
  simp only [b4c_dbar, hd]
  rfl

/-- RiemannRochAna: locally constant functions have zero conjugate differential. -/
theorem RiemannRochAna_dbar_const_germ {u : C → ℂ} {x : C} {a : ℂ}
    (h : u =ᶠ[𝓝 x] fun _ ↦ a) (w : E) : b4c_dbar E C u ⟨x, w⟩ = 0 := by
  rw [RiemannRochAna_dbar_congr h w]
  simp only [b4c_dbar, mfderiv_const]
  change ((0 : ℂ) + Complex.I * 0) / 2 = 0
  ring

/-- RiemannRochAna: the conjugate differential vanishes over a neighbourhood on which a function is constant. -/
theorem RiemannRochAna_dbar_eventually_zero {u : C → ℂ} {x : C} {a : ℂ}
    (h : u =ᶠ[𝓝 x] fun _ ↦ a) :
    ∀ᶠ y in 𝓝 x, ∀ w : E, b4c_dbar E C u ⟨y, w⟩ = 0 := by
  filter_upwards [h.eventually_nhds] with y hy
  exact fun w ↦ RiemannRochAna_dbar_const_germ hy w

/-- RiemannRochAna: the tangent bundle projection is real smooth. -/
theorem RiemannRochAna_projection_smooth :
    ContMDiff 𝓘(ℝ, E).tangent 𝓘(ℝ, E) ∞
      (fun p : TangentBundle 𝓘(ℂ, E) C ↦ p.1) := by
  exact (Bundle.contMDiff_proj (TangentSpace 𝓘(ℝ, E))).comp
    RiemannRochAna_realTangent

/-- RiemannRochAna: the smooth obstruction associated with a cutoff principal part. -/
def RiemannRochAna_principalObstruction (hE : Module.finrank ℂ E = 1)
    (x : C) (χ : C → ℝ) : TangentBundle 𝓘(ℂ, E) C → ℂ :=
  fun p ↦ b4c_dbar E C (fun y ↦ (χ y : ℂ)) p /
    RiemannRochAna_coordinate hE x p.1

/-- RiemannRochAna: the principal-part obstruction vanishes over any constant germ of the cutoff. -/
theorem RiemannRochAna_principalObstruction_zero_germ
    (hE : Module.finrank ℂ E = 1) (x y : C) (χ : C → ℝ) {a : ℝ}
    (hχ : χ =ᶠ[𝓝 y] fun _ ↦ a) :
    ∀ᶠ z in 𝓝 y, ∀ v : E, RiemannRochAna_principalObstruction hE x χ ⟨z, v⟩ = 0 := by
  have hh : (fun z ↦ (χ z : ℂ)) =ᶠ[𝓝 y] fun _ ↦ (a : ℂ) :=
    hχ.mono fun z hz ↦ congrArg Complex.ofReal hz
  filter_upwards [RiemannRochAna_dbar_eventually_zero (E := E) hh] with z hz
  intro v
  simp only [RiemannRochAna_principalObstruction, hz, zero_div]

/-- RiemannRochAna: the obstruction of a cutoff simple principal part is a smooth antiholomorphic one-form. -/
theorem RiemannRochAna_principalObstruction_mem [T2Space C]
    (hE : Module.finrank ℂ E = 1) (x : C) (χ : C → ℝ)
    (hχ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ χ)
    (hχx : χ =ᶠ[𝓝 x] 1)
    (hs : tsupport χ ⊆ (extChartAt 𝓘(ℂ, E) x).source) :
    RiemannRochAna_principalObstruction hE x χ ∈ b4c_Smooth01 E C := by
  let u : b4c_SmoothFun E C := ⟨fun y ↦ (χ y : ℂ), Complex.ofRealCLM.contMDiff.comp hχ⟩
  have hd := b4c_dbar_mem_aux u
  refine ⟨?_, ?_⟩
  · intro p
    have hzero (a : ℝ) (hc : χ =ᶠ[𝓝 p.1] fun _ ↦ a) :
        ContMDiffAt 𝓘(ℝ, E).tangent 𝓘(ℝ, ℂ) ∞
          (RiemannRochAna_principalObstruction hE x χ) p := by
      apply (contMDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
      have hh := RiemannRochAna_principalObstruction_zero_germ hE x p.1 χ hc
      have hp := (FiberBundle.continuous_proj E (TangentSpace 𝓘(ℂ, E) : C → Type)).continuousAt (x := p)
      filter_upwards [hp.preimage_mem_nhds hh] with q hq
      exact hq q.2
    by_cases hpx : p.1 = x
    · apply hzero 1
      rw [hpx]
      filter_upwards [hχx] with z hz
      exact hz
    by_cases hps : p.1 ∈ tsupport χ
    · have hc := RiemannRochAna_coordinate_analytic hE x p.1 (hs hps)
      have hcr : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞
          (RiemannRochAna_coordinate hE x) p.1 :=
        (b3A_contMDiffWithinAt_real hc).of_le (by simp)
      have hi := (contDiffAt_inv (𝕜 := ℝ)
        (RiemannRochAna_coordinate_ne hE x p.1 (hs hps) hpx)).contMDiffAt.comp p.1 hcr
      exact hd.1.contMDiffAt.mul (hi.comp p RiemannRochAna_projection_smooth.contMDiffAt)
    · exact hzero 0 (notMem_tsupport_iff_eventuallyEq.mp hps)
  · intro y a v w
    simp only [RiemannRochAna_principalObstruction]
    have hh := hd.2 y a v w
    change b4c_dbar E C (fun y ↦ (χ y : ℂ)) ⟨y, a • v + w⟩ = _ at hh
    rw [hh]
    ring

/-- RiemannRochAna: the conjugate differential obeys the product rule at differentiable points. -/
theorem RiemannRochAna_dbar_mul_at (u v : C → ℂ) (x : C)
    (hu : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ) u x)
    (hv : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ) v x) (w : E) :
    b4c_dbar E C (fun y ↦ u y * v y) ⟨x, w⟩ =
      u x * b4c_dbar E C v ⟨x, w⟩ + v x * b4c_dbar E C u ⟨x, w⟩ := by
  let du : E →L[ℝ] ℂ := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ) u x
  let dv : E →L[ℝ] ℂ := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ) v x
  have hd : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ) (fun y ↦ u y * v y) x : E →L[ℝ] ℂ) =
      u x • dv + v x • du := (hu.hasMFDerivAt.mul hv.hasMFDerivAt).mfderiv
  unfold b4c_dbar
  rw [hd]
  change ((u x • dv + v x • du) w + Complex.I *
    (u x • dv + v x • du) (Complex.I • w)) / 2 =
      u x * ((dv w + Complex.I * dv (Complex.I • w)) / 2) +
      v x * ((du w + Complex.I * du (Complex.I • w)) / 2)
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

/-- RiemannRochAna: complex differentiability at a point annihilates the conjugate differential. -/
theorem RiemannRochAna_dbar_holomorphic_at (u : C → ℂ) (x : C)
    (hu : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, ℂ) u x) (v : E) :
    b4c_dbar E C u ⟨x, v⟩ = 0 := by
  have hd := (b3A_mdifferentiableAt_real hu).2
  change ((show ℂ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ) u x v) + Complex.I *
    (show ℂ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ) u x (Complex.I • v))) / 2 = 0
  rw [hd v, hd (Complex.I • v), map_smul]
  change (_ + Complex.I * (Complex.I * _)) / 2 = 0
  simp only [← mul_assoc, Complex.I_mul_I, neg_one_mul, add_neg_cancel, zero_div]

/-- RiemannRochAna: away from the pole the cutoff obstruction is the conjugate differential of the principal part. -/
theorem RiemannRochAna_principalObstruction_eq_dbar [T2Space C]
    (hE : Module.finrank ℂ E = 1) (x : C) (χ : C → ℝ)
    (hχ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ χ)
    (hs : tsupport χ ⊆ (extChartAt 𝓘(ℂ, E) x).source)
    (y : C) (hy : y ≠ x) (v : E) :
    b4c_dbar E C (fun z ↦ (χ z : ℂ) / RiemannRochAna_coordinate hE x z) ⟨y, v⟩ =
      RiemannRochAna_principalObstruction hE x χ ⟨y, v⟩ := by
  by_cases hys : y ∈ tsupport χ
  · have hc := RiemannRochAna_coordinate_analytic hE x y (hs hys)
    have hi : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ω
        (fun z ↦ (RiemannRochAna_coordinate hE x z)⁻¹) y :=
      (contDiffAt_inv (𝕜 := ℂ) (RiemannRochAna_coordinate_ne hE x y (hs hys) hy)).contMDiffAt.comp y hc
    have hh := hi.mdifferentiableAt (by simp)
    have hr := (b3A_mdifferentiableAt_real hh).1
    have hχr : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ) (fun z ↦ (χ z : ℂ)) y :=
      (Complex.ofRealCLM.contMDiff.comp hχ).mdifferentiable (by simp) y
    simp only [div_eq_mul_inv]
    rw [RiemannRochAna_dbar_mul_at (fun z ↦ (χ z : ℂ)) _ y hχr hr v,
      RiemannRochAna_dbar_holomorphic_at _ y hh v]
    simp only [mul_zero, zero_add, RiemannRochAna_principalObstruction, div_eq_mul_inv]
    exact mul_comm _ _
  · have hz : χ =ᶠ[𝓝 y] 0 := notMem_tsupport_iff_eventuallyEq.mp hys
    have hquot : (fun z ↦ (χ z : ℂ) / RiemannRochAna_coordinate hE x z) =ᶠ[𝓝 y]
        fun _ ↦ (0 : ℂ) := by
      filter_upwards [hz] with z hz
      simp only [show χ z = 0 from hz, Complex.ofReal_zero, zero_div]
    rw [RiemannRochAna_dbar_const_germ hquot v]
    have hc : χ =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) := hz
    exact ((RiemannRochAna_principalObstruction_zero_germ hE x y χ hc).self_of_nhds v).symm

/-- RiemannRochAna: finitely many marked points have cutoffs excluding the other marked points. -/
theorem RiemannRochAna_separated_cutoffs [T2Space C]
    (hE : Module.finrank ℂ E = 1) {ι : Type} [Finite ι]
    (p : ι → C) (hp : Function.Injective p) :
    ∃ χ : ι → C → ℝ, ∀ i,
      ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (χ i) ∧ χ i =ᶠ[𝓝 (p i)] 1 ∧
      tsupport (χ i) ⊆ (extChartAt 𝓘(ℂ, E) (p i)).source ∧
      ∀ j, j ≠ i → p j ∉ tsupport (χ i) := by
  classical
  have hi (i : ι) : ∃ χ : C → ℝ,
      ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ χ ∧ χ =ᶠ[𝓝 (p i)] 1 ∧
      tsupport χ ⊆ (extChartAt 𝓘(ℂ, E) (p i)).source ∧
      ∀ j, j ≠ i → p j ∉ tsupport χ := by
    have hc : IsClosed (p '' {j | j ≠ i}) := ((Set.toFinite _).image p).isClosed
    have hn : p i ∈ (p '' {j | j ≠ i})ᶜ := by
      rintro ⟨j, hj, he⟩
      exact hj (hp he)
    have hsrc : (extChartAt 𝓘(ℂ, E) (p i)).source ∈ 𝓝 (p i) := by
      rw [extChartAt_source]
      exact (chartAt E (p i)).open_source.mem_nhds (mem_chart_source E (p i))
    obtain ⟨χ, hχ, hχi, hs⟩ := RiemannRochAna_cutoff hE (p i)
      (inter_mem hsrc (hc.isOpen_compl.mem_nhds hn))
    refine ⟨χ, hχ, hχi, fun z hz ↦ (hs hz).1, ?_⟩
    intro j hj hjχ
    exact (hs hjχ).2 ⟨j, hj, rfl⟩
  choose χ hχ using hi
  exact ⟨χ, hχ⟩

/-- RiemannRochAna: genus-plus-one cutoff principal parts have a nontrivial obstruction relation with a smooth potential. -/
theorem RiemannRochAna_principal_obstruction_relation [T2Space C] [CompactSpace C]
    [ConnectedSpace C] (hE : Module.finrank ℂ E = 1)
    (p : Fin (Module.finrank ℂ (b3_HolForm E C) + 1) → C) (hp : Function.Injective p) :
    ∃ χ : Fin (Module.finrank ℂ (b3_HolForm E C) + 1) → C → ℝ,
      (∀ i, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (χ i) ∧ χ i =ᶠ[𝓝 (p i)] 1 ∧
        tsupport (χ i) ⊆ (extChartAt 𝓘(ℂ, E) (p i)).source ∧
        ∀ j, j ≠ i → p j ∉ tsupport (χ i)) ∧
      ∃ c : Fin (Module.finrank ℂ (b3_HolForm E C) + 1) → ℂ,
        (∃ j, c j ≠ 0) ∧ ∃ u : b4c_SmoothFun E C,
          ∀ q : TangentBundle 𝓘(ℂ, E) C, b4c_dbar E C u q =
            ∑ i, c i * RiemannRochAna_principalObstruction hE (p i) (χ i) q := by
  obtain ⟨χ, hχ⟩ := RiemannRochAna_separated_cutoffs hE p hp
  let β : Fin (Module.finrank ℂ (b3_HolForm E C) + 1) → b4c_Smooth01 E C :=
    fun i ↦ ⟨RiemannRochAna_principalObstruction hE (p i) (χ i),
      RiemannRochAna_principalObstruction_mem hE (p i) (χ i)
        (hχ i).1 (hχ i).2.1 (hχ i).2.2.1⟩
  obtain ⟨c, hc, u, hu⟩ := RiemannRochAna_obstruction_dependence hE β
  refine ⟨χ, hχ, c, hc, u, ?_⟩
  intro q
  have hh := congrFun hu q
  simpa only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, β] using hh


#print axioms RiemannRochAna_dbar_congr
#print axioms RiemannRochAna_dbar_const_germ
#print axioms RiemannRochAna_dbar_eventually_zero
#print axioms RiemannRochAna_projection_smooth
#print axioms RiemannRochAna_principalObstruction
#print axioms RiemannRochAna_principalObstruction_zero_germ
#print axioms RiemannRochAna_principalObstruction_mem
#print axioms RiemannRochAna_dbar_mul_at
#print axioms RiemannRochAna_dbar_holomorphic_at
#print axioms RiemannRochAna_principalObstruction_eq_dbar
#print axioms RiemannRochAna_separated_cutoffs
#print axioms RiemannRochAna_principal_obstruction_relation

end

section
set_option backward.isDefEq.respectTransparency false

/-- RiemannRochAna: the pointwise Cauchy--Riemann equation implies complex differentiability. -/
theorem RiemannRochAna_mdifferentiableAt_of_dbar (u : C → ℂ) (x : C)
    (hu : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ u x)
    (hz : ∀ v : E, b4c_dbar E C u ⟨x, v⟩ = 0) :
    MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, ℂ) u x := by
  let g : E → ℂ := u ∘ (chartAt E x).symm
  have hd : DifferentiableAt ℝ g (chartAt E x x) :=
    differentiableAt_comp_chartAt_symm (by simp) hu
  have hm := mfderiv_eq_fderiv_comp_chartAt_symm (hu.mdifferentiableAt (by simp))
  have ha : antiLinearPart (fderiv ℝ g (chartAt E x x)) = 0 := by
    ext v
    have h := hz v
    let du : E →L[ℝ] ℂ := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ) u x
    change (du v + Complex.I * du (Complex.I • v)) / 2 = 0 at h
    dsimp only [du] at h
    rw [hm] at h
    simpa only [antiLinearPart_apply, _root_.zero_apply, Complex.real_smul,
      Complex.ofReal_div, Complex.ofReal_inv, Complex.ofReal_one,
      Complex.ofReal_ofNat, div_eq_mul_inv, mul_comm, g] using h
  obtain ⟨L, hL⟩ := exists_restrictScalars_eq_of_antiLinearPart_eq_zero _ ha
  have hc := (hasFDerivAt_of_restrictScalars ℝ hd.hasFDerivAt hL).differentiableAt
  rw [mdifferentiableAt_iff]
  refine ⟨hu.continuousAt, ?_⟩
  simpa only [mfld_simps] using hc.differentiableWithinAt (s := Set.univ)

/-- RiemannRochAna: complex differentiability on a neighbourhood implies analyticity on a curve. -/
theorem RiemannRochAna_analyticAt_of_eventually_mdifferentiable
    (hE : Module.finrank ℂ E = 1) (u : C → ℂ) (x : C)
    (hu : ∀ᶠ y in 𝓝 x, MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, ℂ) u y) :
    ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ω u x := by
  let e := chartAt E x
  let φ := b4cov_lineEquiv hE
  let g : E → ℂ := u ∘ e.symm
  have hc : ContinuousAt e.symm (e x) :=
    e.continuousOn_symm.continuousAt (e.open_target.mem_nhds (mem_chart_target E x))
  have hh : ∀ᶠ z in 𝓝 (e x), DifferentiableAt ℂ g z := by
    have hp : e.symm (e x) = x := e.left_inv (mem_chart_source E x)
    have hu' := hc.preimage_mem_nhds (hp.symm ▸ hu)
    filter_upwards [hu', e.open_target.mem_nhds (mem_chart_target E x)] with z hz hzt
    have he := ((contMDiffOn_chart_symm (I := 𝓘(ℂ, E)) (n := ω) (x := x)) z hzt).contMDiffAt
      (e.open_target.mem_nhds hzt)
    exact (hz.comp z (he.mdifferentiableAt (by simp))).differentiableAt
  have hn : {z : ℂ | DifferentiableAt ℂ g (φ z)} ∈ 𝓝 (φ.symm (e x)) := by
    have hφ := φ.continuous.continuousAt (x := φ.symm (e x))
    exact hφ.preimage_mem_nhds (t := {z : E | DifferentiableAt ℂ g z})
      (by
        rw [ContinuousLinearEquiv.apply_symm_apply]
        exact hh)
  have hg : DifferentiableOn ℂ (g ∘ φ) {z : ℂ | DifferentiableAt ℂ g (φ z)} :=
    fun z hz ↦ (hz.comp z φ.differentiableAt).differentiableWithinAt
  have ha := (hg.analyticAt hn).comp (φ.symm.toContinuousLinearMap.analyticAt (e x))
  have he : (g ∘ φ) ∘ φ.symm = g := by
    funext z
    simp only [Function.comp_apply, ContinuousLinearEquiv.apply_symm_apply]
  rw [he] at ha
  rw [contMDiffAt_iff]
  refine ⟨hu.self_of_nhds.continuousAt, ?_⟩
  simpa only [mfld_simps, g, e] using ha.contDiffAt.contDiffWithinAt (s := Set.univ)

/-- RiemannRochAna: the local Cauchy--Riemann equation yields an analytic germ. -/
theorem RiemannRochAna_analyticAt_of_dbar_germ
    (hE : Module.finrank ℂ E = 1) (u : C → ℂ) (x : C)
    (hu : ∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ u y ∧
      ∀ v : E, b4c_dbar E C u ⟨y, v⟩ = 0) :
    ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ω u x := by
  apply RiemannRochAna_analyticAt_of_eventually_mdifferentiable hE u x
  filter_upwards [hu] with y hy
  exact RiemannRochAna_mdifferentiableAt_of_dbar u y hy.1 hy.2

/-- RiemannRochAna: a principal-part obstruction potential is analytic near every marked point. -/
theorem RiemannRochAna_potential_analytic_at_poles [T2Space C]
    (hE : Module.finrank ℂ E = 1) {ι : Type} [Fintype ι]
    (p : ι → C) (χ : ι → C → ℝ)
    (hχ : ∀ i, χ i =ᶠ[𝓝 (p i)] 1 ∧ ∀ j, j ≠ i → p j ∉ tsupport (χ i))
    (c : ι → ℂ) (u : b4c_SmoothFun E C)
    (hu : ∀ q : TangentBundle 𝓘(ℂ, E) C, b4c_dbar E C u q =
      ∑ i, c i * RiemannRochAna_principalObstruction hE (p i) (χ i) q) (j : ι) :
    ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ω (u : C → ℂ) (p j) := by
  classical
  have hh (i : ι) : ∀ᶠ y in 𝓝 (p j), ∀ v : E,
      RiemannRochAna_principalObstruction hE (p i) (χ i) ⟨y, v⟩ = 0 := by
    by_cases hij : j = i
    · subst i
      exact RiemannRochAna_principalObstruction_zero_germ hE (p j) (p j) (χ j) (hχ j).1
    · exact RiemannRochAna_principalObstruction_zero_germ hE (p i) (p j) (χ i)
        (notMem_tsupport_iff_eventuallyEq.mp ((hχ i).2 j hij))
  apply RiemannRochAna_analyticAt_of_dbar_germ hE u (p j)
  filter_upwards [Filter.eventually_all.mpr hh] with y hy
  refine ⟨u.property.contMDiffAt, ?_⟩
  intro v
  rw [hu]
  apply Finset.sum_eq_zero
  intro i _
  rw [hy i v, mul_zero]

/-- RiemannRochAna: the conjugate differential is additive at real differentiable points. -/
theorem RiemannRochAna_dbar_add_at (u v : C → ℂ) (x : C)
    (hu : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ) u x)
    (hv : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ) v x) (w : E) :
    b4c_dbar E C (u + v) ⟨x, w⟩ = b4c_dbar E C u ⟨x, w⟩ + b4c_dbar E C v ⟨x, w⟩ := by
  let du : E →L[ℝ] ℂ := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ) u x
  let dv : E →L[ℝ] ℂ := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ) v x
  have hd : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ) (u + v) x : E →L[ℝ] ℂ) = du + dv :=
    mfderiv_add hu hv
  unfold b4c_dbar
  rw [hd]
  change ((du + dv) w + Complex.I * (du + dv) (Complex.I • w)) / 2 =
    (du w + Complex.I * du (Complex.I • w)) / 2 +
    (dv w + Complex.I * dv (Complex.I • w)) / 2
  simp only [ContinuousLinearMap.add_apply]
  ring

/-- RiemannRochAna: finite sums commute with the conjugate differential at real differentiable points. -/
theorem RiemannRochAna_dbar_sum_at {ι : Type} (s : Finset ι) (f : ι → C → ℂ)
    (x : C) (hf : ∀ i ∈ s, MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ) (f i) x) (v : E) :
    b4c_dbar E C (∑ i ∈ s, f i) ⟨x, v⟩ = ∑ i ∈ s, b4c_dbar E C (f i) ⟨x, v⟩ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact RiemannRochAna_dbar_const_germ (Filter.EventuallyEq.refl _ _) v
  | @insert i s his ih =>
    rw [Finset.sum_insert his, Finset.sum_insert his]
    rw [RiemannRochAna_dbar_add_at _ _ x (hf i (Finset.mem_insert_self i s))
      (MDifferentiableAt.sum fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)) v]
    rw [ih (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))]

/-- RiemannRochAna: scalar multiplication commutes with the conjugate differential at a differentiable point. -/
theorem RiemannRochAna_dbar_smul_at (a : ℂ) (u : C → ℂ) (x : C)
    (hu : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ) u x) (v : E) :
    b4c_dbar E C (a • u) ⟨x, v⟩ = a * b4c_dbar E C u ⟨x, v⟩ := by
  have hh := RiemannRochAna_dbar_mul_at (fun _ ↦ a) u x mdifferentiableAt_const hu v
  have hz := RiemannRochAna_dbar_const_germ (E := E) (x := x)
    (u := fun _ ↦ a) (Filter.EventuallyEq.refl _ _) v
  change b4c_dbar E C (fun y ↦ a * u y) ⟨x, v⟩ = _
  simpa only [hz, mul_zero, add_zero] using hh

/-- RiemannRochAna: subtracting an obstruction potential annihilates the conjugate differential away from the marked points. -/
theorem RiemannRochAna_corrected_principal_dbar [T2Space C]
    (hE : Module.finrank ℂ E = 1) {ι : Type} [Fintype ι]
    (p : ι → C) (χ : ι → C → ℝ)
    (hχ : ∀ i, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (χ i) ∧
      tsupport (χ i) ⊆ (extChartAt 𝓘(ℂ, E) (p i)).source)
    (c : ι → ℂ) (u : b4c_SmoothFun E C)
    (hu : ∀ q : TangentBundle 𝓘(ℂ, E) C, b4c_dbar E C u q =
      ∑ i, c i * RiemannRochAna_principalObstruction hE (p i) (χ i) q)
    (y : C) (hy : y ∉ Set.range p) (v : E) :
    b4c_dbar E C (fun z ↦ (∑ i, c i * ((χ i z : ℂ) /
      RiemannRochAna_coordinate hE (p i) z)) - (u : C → ℂ) z) ⟨y, v⟩ = 0 := by
  let f : ι → C → ℂ := fun i z ↦ (χ i z : ℂ) / RiemannRochAna_coordinate hE (p i) z
  have hf (i : ι) : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ (f i) y :=
    RiemannRochAna_cutoff_principal_smooth hE (p i) (χ i) (hχ i).1 (hχ i).2 y
      (fun he ↦ hy ⟨i, he.symm⟩)
  have hcf (i : ι) : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ) (c i • f i) y :=
    (contMDiffAt_const.mul (hf i)).mdifferentiableAt (by simp)
  have hs : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ) (∑ i, c i • f i) y :=
    MDifferentiableAt.sum fun i _ ↦ hcf i
  have hum := u.property.mdifferentiable (by simp) y
  have hneg : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ((-1 : ℂ) • (u : C → ℂ)) y :=
    (contMDiffAt_const.mul u.property.contMDiffAt).mdifferentiableAt (by simp)
  have he : (fun z ↦ (∑ i, c i * ((χ i z : ℂ) / RiemannRochAna_coordinate hE (p i) z)) - (u : C → ℂ) z) =
      (∑ i, c i • f i) + (-1 : ℂ) • (u : C → ℂ) := by
    funext z
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      neg_one_mul, sub_eq_add_neg, f]
  rw [he, RiemannRochAna_dbar_add_at _ _ y hs hneg v,
    RiemannRochAna_dbar_sum_at _ _ y (fun i _ ↦ hcf i) v,
    RiemannRochAna_dbar_smul_at _ _ y hum v, hu]
  have hi (i : ι) : b4c_dbar E C (c i • f i) ⟨y, v⟩ =
      c i * RiemannRochAna_principalObstruction hE (p i) (χ i) ⟨y, v⟩ := by
    rw [RiemannRochAna_dbar_smul_at _ _ y ((hf i).mdifferentiableAt (by simp)) v]
    congr 1
    exact RiemannRochAna_principalObstruction_eq_dbar hE (p i) (χ i)
      (hχ i).1 (hχ i).2 y (fun he ↦ hy ⟨i, he.symm⟩) v
  simp only [hi, neg_one_mul, add_neg_cancel]

/-- RiemannRochAna: corrected cutoff principal parts are holomorphic away from their marked points. -/
theorem RiemannRochAna_corrected_principal_analytic [T2Space C]
    (hE : Module.finrank ℂ E = 1) {ι : Type} [Fintype ι]
    (p : ι → C) (χ : ι → C → ℝ)
    (hχ : ∀ i, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (χ i) ∧
      tsupport (χ i) ⊆ (extChartAt 𝓘(ℂ, E) (p i)).source)
    (c : ι → ℂ) (u : b4c_SmoothFun E C)
    (hu : ∀ q : TangentBundle 𝓘(ℂ, E) C, b4c_dbar E C u q =
      ∑ i, c i * RiemannRochAna_principalObstruction hE (p i) (χ i) q)
    (y : C) (hy : y ∉ Set.range p) :
    ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ω (fun z ↦
      (∑ i, c i * ((χ i z : ℂ) / RiemannRochAna_coordinate hE (p i) z)) - (u : C → ℂ) z) y := by
  have hn : (Set.range p)ᶜ ∈ 𝓝 y :=
    (Set.finite_range p).isClosed.isOpen_compl.mem_nhds hy
  apply RiemannRochAna_analyticAt_of_dbar_germ hE _ y
  filter_upwards [hn] with z hz
  refine ⟨?_, RiemannRochAna_corrected_principal_dbar hE p χ hχ c u hu z hz⟩
  apply ContMDiffAt.sub _ u.property.contMDiffAt
  apply ContMDiffAt.sum
  intro i _
  exact contMDiffAt_const.mul (RiemannRochAna_cutoff_principal_smooth hE (p i) (χ i)
    (hχ i).1 (hχ i).2 z (fun he ↦ hz ⟨i, he.symm⟩))

/-- RiemannRochAna: near a marked point the corrected sum has exactly its prescribed simple principal part. -/
theorem RiemannRochAna_corrected_principal_germ [T2Space C]
    (hE : Module.finrank ℂ E = 1) {ι : Type} [Fintype ι]
    (p : ι → C) (χ : ι → C → ℝ)
    (hχ : ∀ i, χ i =ᶠ[𝓝 (p i)] 1 ∧ ∀ j, j ≠ i → p j ∉ tsupport (χ i))
    (c : ι → ℂ) (u : C → ℂ) (j : ι) :
    (fun z ↦ (∑ i, c i * ((χ i z : ℂ) / RiemannRochAna_coordinate hE (p i) z)) - u z)
      =ᶠ[𝓝 (p j)] (fun z ↦ c j / RiemannRochAna_coordinate hE (p j) z - u z) := by
  classical
  have hh (i : ι) : ∀ᶠ z in 𝓝 (p j),
      c i * ((χ i z : ℂ) / RiemannRochAna_coordinate hE (p i) z) =
        if i = j then c j / RiemannRochAna_coordinate hE (p j) z else 0 := by
    by_cases hij : i = j
    · subst i
      filter_upwards [(hχ j).1] with z hz
      simp only [show χ j z = 1 from hz, Complex.ofReal_one, if_pos rfl,
        one_div, div_eq_mul_inv, one_mul, ite_true]
    · have hz := notMem_tsupport_iff_eventuallyEq.mp ((hχ i).2 j (Ne.symm hij))
      filter_upwards [hz] with z hz
      simp only [show χ i z = 0 from hz, Complex.ofReal_zero, zero_div, mul_zero, if_neg hij]
  filter_upwards [Filter.eventually_all.mpr hh] with z hz
  simp only [hz, Finset.sum_ite_eq', Finset.mem_univ, if_true]


#print axioms RiemannRochAna_mdifferentiableAt_of_dbar
#print axioms RiemannRochAna_analyticAt_of_eventually_mdifferentiable
#print axioms RiemannRochAna_analyticAt_of_dbar_germ
#print axioms RiemannRochAna_potential_analytic_at_poles
#print axioms RiemannRochAna_dbar_add_at
#print axioms RiemannRochAna_dbar_sum_at
#print axioms RiemannRochAna_dbar_smul_at
#print axioms RiemannRochAna_corrected_principal_dbar
#print axioms RiemannRochAna_corrected_principal_analytic
#print axioms RiemannRochAna_corrected_principal_germ

end

section
set_option backward.isDefEq.respectTransparency false

/-- RiemannRochAna: a simple pole with analytic regular part extends to a sphere-valued analytic germ on the surface. -/
theorem RiemannRochAna_surface_simple_pole_extension
    (hE : Module.finrank ℂ E = 1) (x : C) {a : ℂ} (ha : a ≠ 0)
    (u : C → ℂ) (hu : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ω u x) :
    ∃ F : C → OnePoint ℂ, ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ω F x ∧
      F x = OnePoint.infty ∧ ∀ᶠ y in 𝓝[≠] x,
        F y = ((a / RiemannRochAna_coordinate hE x y - u y : ℂ) : OnePoint ℂ) := by
  let z := RiemannRochAna_coordinate hE x
  let d : C → ℂ := fun y ↦ a - z y * u y
  have hz : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ω z x :=
    RiemannRochAna_coordinate_analytic hE x x (mem_extChartAt_source x)
  have hd : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ω d x :=
    contMDiffAt_const.sub (hz.mul hu)
  have hd0 : d x ≠ 0 := by
    simpa only [d, z, RiemannRochAna_coordinate_self, zero_mul, sub_zero] using ha
  have hi : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ω (fun y ↦ (d y)⁻¹) x :=
    (contDiffAt_inv (𝕜 := ℂ) hd0).contMDiffAt.comp x hd
  refine ⟨fun y ↦ b4cov_sphInv (((z y / d y : ℂ)) : OnePoint ℂ), ?_, ?_, ?_⟩
  · exact RiemannRochAna_inverse_coe_holomorphic.contMDiffAt.comp x (hz.mul hi)
  · simp only [z, RiemannRochAna_coordinate_self, zero_div, b4cov_sphInv_zero]
  · have hsrc : (extChartAt 𝓘(ℂ, E) x).source ∈ 𝓝 x := by
      rw [extChartAt_source]
      exact (chartAt E x).open_source.mem_nhds (mem_chart_source E x)
    filter_upwards [nhdsWithin_le_nhds (hd.continuousAt.eventually_ne hd0),
      nhdsWithin_le_nhds hsrc, self_mem_nhdsWithin] with y hdy hys hy
    have hzy : z y ≠ 0 := RiemannRochAna_coordinate_ne hE x y hys hy
    rw [b4cov_sphInv_coe (div_ne_zero hzy hdy)]
    congr 1
    change (z y / (a - z y * u y))⁻¹ = a / z y - u y
    field_simp

/-- RiemannRochAna: near a marked point the nonzero-pole predicate tests only that point. -/
theorem RiemannRochAna_pole_test_germ [T2Space C] {ι : Type} [Finite ι]
    (p : ι → C) (hp : Function.Injective p) (c : ι → ℂ) (j : ι) :
    ∀ᶠ y in 𝓝 (p j), (∃ i, p i = y ∧ c i ≠ 0) ↔ (y = p j ∧ c j ≠ 0) := by
  have hc : IsClosed (p '' {i | i ≠ j}) := ((Set.toFinite _).image p).isClosed
  have hn : p j ∈ (p '' {i | i ≠ j})ᶜ := by
    rintro ⟨i, hi, he⟩
    exact hi (hp he)
  filter_upwards [hc.isOpen_compl.mem_nhds hn] with y hy
  constructor
  · rintro ⟨i, hi, hci⟩
    have hij : i = j := by
      by_contra hn
      exact hy ⟨i, hn, hi⟩
    subst i
    exact ⟨hi.symm, hci⟩
  · rintro ⟨rfl, hcj⟩
    exact ⟨j, rfl, hcj⟩

/-- RiemannRochAna: a finite collection of simple-pole germs extends to a global sphere-valued holomorphic map. -/
theorem RiemannRochAna_sphere_extension [T2Space C]
    (hE : Module.finrank ℂ E = 1) {ι : Type} [Fintype ι]
    (p : ι → C) (hp : Function.Injective p) (c : ι → ℂ) (A : C → ℂ)
    (hA : ∀ y, y ∉ Set.range p → ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ω A y)
    (hloc : ∀ j, ∃ u : C → ℂ, ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ω u (p j) ∧
      A =ᶠ[𝓝 (p j)] fun y ↦ c j / RiemannRochAna_coordinate hE (p j) y - u y) :
    ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ω
      (fun y ↦ if ∃ i, p i = y ∧ c i ≠ 0 then OnePoint.infty else (A y : OnePoint ℂ)) := by
  classical
  intro x
  by_cases hx : x ∈ Set.range p
  · obtain ⟨j, rfl⟩ := hx
    obtain ⟨u, hu, hAu⟩ := hloc j
    have htest := RiemannRochAna_pole_test_germ p hp c j
    by_cases hc : c j = 0
    · apply (b4cov_coe_contMDiff.contMDiffAt.comp (p j) hu.neg).congr_of_eventuallyEq
      filter_upwards [htest, hAu] with y hy hAy
      have hn : ¬ ∃ i, p i = y ∧ c i ≠ 0 := fun h ↦ (hy.mp h).2 hc
      rw [if_neg hn, hAy, hc, zero_div, zero_sub]
      rfl
    · obtain ⟨F, hF, hFx, hFg⟩ := RiemannRochAna_surface_simple_pole_extension hE (p j) hc u hu
      apply hF.congr_of_eventuallyEq
      have hFg' : ∀ᶠ y in 𝓝 (p j), y ≠ p j →
          F y = ((c j / RiemannRochAna_coordinate hE (p j) y - u y : ℂ) : OnePoint ℂ) :=
        eventually_nhdsWithin_iff.mp hFg
      filter_upwards [htest, hAu, hFg'] with y hy hAy hFy
      by_cases hyj : y = p j
      · subst y
        rw [if_pos (hy.mpr ⟨rfl, hc⟩), hFx]
      · rw [if_neg (fun h ↦ hyj (hy.mp h).1), hAy, hFy hyj]
  · apply (b4cov_coe_contMDiff.contMDiffAt.comp x (hA x hx)).congr_of_eventuallyEq
    filter_upwards [(Set.finite_range p).isClosed.isOpen_compl.mem_nhds hx] with y hy
    rw [if_neg (fun h ↦ hy ⟨h.choose, h.choose_spec.1⟩)]
    rfl

/-- RiemannRochAna: a one-dimensional complex manifold has points outside any finite marked set. -/
theorem RiemannRochAna_exists_unmarked (hE : Module.finrank ℂ E = 1)
    (x : C) {ι : Type} [Finite ι] (p : ι → C) : ∃ y : C, y ∉ Set.range p := by
  letI : Nontrivial E := Module.nontrivial_of_finrank_eq_succ hE
  let e := chartAt E x
  have hi : e.target.Infinite := infinite_of_mem_nhds (e x)
    (e.open_target.mem_nhds (mem_chart_target E x))
  obtain ⟨z, hz, hzp⟩ := hi.exists_notMem_finite ((Set.finite_range p).image e)
  refine ⟨e.symm z, ?_⟩
  rintro ⟨i, he⟩
  apply hzp
  refine ⟨p i, ⟨i, rfl⟩, ?_⟩
  rw [he, e.right_inv hz]

/-- RiemannRochAna: the Dolbeault obstruction relation supplies a nonconstant meromorphic function with poles among the marked points. -/
theorem RiemannRochAna_exists_meroFun_supported [T2Space C] [CompactSpace C]
    [ConnectedSpace C] (hE : Module.finrank ℂ E = 1)
    (p : Fin (Module.finrank ℂ (b3_HolForm E C) + 1) → C) (hp : Function.Injective p) :
    ∃ f : b4c_MeroFun E C, (∃ x y, f x ≠ f y) ∧
      ∀ y, y ∉ Set.range p → f y ≠ OnePoint.infty := by
  obtain ⟨χ, hχ, c, ⟨j, hcj⟩, u, hu⟩ := RiemannRochAna_principal_obstruction_relation hE p hp
  let A : C → ℂ := fun z ↦ (∑ i, c i * ((χ i z : ℂ) /
    RiemannRochAna_coordinate hE (p i) z)) - (u : C → ℂ) z
  let f : C → OnePoint ℂ := fun y ↦
    if ∃ i, p i = y ∧ c i ≠ 0 then OnePoint.infty else (A y : OnePoint ℂ)
  have hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ω f := by
    have hh := RiemannRochAna_sphere_extension hE p hp c A
    apply ContMDiff.congr (hh ?_ ?_)
    · intro y
      dsimp only [f]
      split_ifs <;> rfl
    · intro y hy
      exact RiemannRochAna_corrected_principal_analytic hE p χ
        (fun i ↦ ⟨(hχ i).1, (hχ i).2.2.1⟩) c u hu y hy
    · intro k
      refine ⟨u, RiemannRochAna_potential_analytic_at_poles hE p χ
        (fun i ↦ ⟨(hχ i).2.1, (hχ i).2.2.2⟩) c u hu k, ?_⟩
      exact RiemannRochAna_corrected_principal_germ hE p χ
        (fun i ↦ ⟨(hχ i).2.1, (hχ i).2.2.2⟩) c u k
  have hout (y : C) (hy : y ∉ Set.range p) : f y ≠ OnePoint.infty := by
    have hn : ¬ ∃ i, p i = y ∧ c i ≠ 0 := by
      rintro ⟨i, hi, _⟩
      exact hy ⟨i, hi⟩
    simp only [f, if_neg hn]
    exact OnePoint.coe_ne_infty _
  obtain ⟨y, hy⟩ := RiemannRochAna_exists_unmarked hE (p j) p
  have hj : f (p j) = OnePoint.infty := if_pos ⟨j, rfl, hcj⟩
  refine ⟨⟨f, hf, y, hout y hy⟩, ⟨p j, y, ?_⟩, hout⟩
  change f (p j) ≠ f y
  rw [hj]
  exact (hout y hy).symm


#print axioms RiemannRochAna_surface_simple_pole_extension
#print axioms RiemannRochAna_pole_test_germ
#print axioms RiemannRochAna_sphere_extension
#print axioms RiemannRochAna_exists_unmarked
#print axioms RiemannRochAna_exists_meroFun_supported

end

section
set_option backward.isDefEq.respectTransparency false

/-- RiemannRochAna: the reciprocal sphere coordinate has identity derivative at its centre. -/
theorem RiemannRochAna_inverse_coe_derivative :
    (mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ)
      (fun z : ℂ ↦ b4cov_sphInv (z : OnePoint ℂ)) 0 : ℂ →L[ℂ] ℂ) =
      ContinuousLinearMap.id ℂ ℂ := by
  have he : (fun z : ℂ ↦ b4cov_sphInv (z : OnePoint ℂ)) =
      (extChartAt 𝓘(ℂ, ℂ) (OnePoint.infty : OnePoint ℂ)).symm := by
    funext z
    simp only [extChartAt_coe_symm, b4cov_chartAt_infty,
      modelWithCornersSelf_coe_symm, Function.comp_apply, b4cov_chartInf_symm, id_eq]
  rw [he]
  have hh := mfderivWithin_range_extChartAt_symm (I := 𝓘(ℂ, ℂ))
    (x := (OnePoint.infty : OnePoint ℂ))
  have h0 : extChartAt 𝓘(ℂ, ℂ) (OnePoint.infty : OnePoint ℂ) OnePoint.infty = 0 := by
    change b4cov_chart0 (b4cov_sphInv OnePoint.infty) = 0
    rw [b4cov_sphInv_infty, b4cov_chart0_coe]
  rw [h0] at hh
  dsimp only [TangentSpace] at hh ⊢
  simpa only [modelWithCornersSelf_coe, Set.range_id, mfderivWithin_univ] using hh

/-- RiemannRochAna: the derivative of the centred coordinate is the inverse chosen tangent basis. -/
theorem RiemannRochAna_coordinate_derivative (hE : Module.finrank ℂ E = 1) (x : C) :
    (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, ℂ) (RiemannRochAna_coordinate hE x) x : E →L[ℂ] ℂ) =
      (b4cov_lineEquiv hE).symm.toContinuousLinearMap := by
  have he := (contMDiffAt_extChartAt (I := 𝓘(ℂ, E)) (n := ω) (x := x)).mdifferentiableAt
    (by simp)
  have hd := he.hasMFDerivAt.sub (hasMFDerivAt_const (I := 𝓘(ℂ, E))
    (extChartAt 𝓘(ℂ, E) x x) x)
  have hL := ((b4cov_lineEquiv hE).symm.toContinuousLinearMap.hasFDerivAt
    (x := extChartAt 𝓘(ℂ, E) x x - extChartAt 𝓘(ℂ, E) x x)).hasMFDerivAt
  have hh := (hL.comp x hd).mfderiv
  simp only [mfderiv_extChartAt_self, sub_zero] at hh
  change (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, ℂ) (RiemannRochAna_coordinate hE x) x : E →L[ℂ] ℂ) =
    (b4cov_lineEquiv hE).symm.toContinuousLinearMap.comp (ContinuousLinearMap.id ℂ E) at hh
  exact hh.trans (ContinuousLinearMap.comp_id _)

/-- RiemannRochAna: the reciprocal coordinate of a simple pole has nonzero derivative. -/
theorem RiemannRochAna_simple_pole_quotient_derivative
    (hE : Module.finrank ℂ E = 1) (x : C) (a : ℂ) (ha : a ≠ 0)
    (u : C → ℂ) (hu : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ω u x) :
    (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, ℂ) (fun y ↦ RiemannRochAna_coordinate hE x y /
      (a - RiemannRochAna_coordinate hE x y * u y)) x : E →L[ℂ] ℂ) ≠ 0 := by
  let z := RiemannRochAna_coordinate hE x
  let d : C → ℂ := fun y ↦ a - z y * u y
  have hz := RiemannRochAna_coordinate_analytic hE x x (mem_extChartAt_source x)
  have hd : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ω d x := contMDiffAt_const.sub (hz.mul hu)
  have hdx : d x = a := by simp only [d, z, RiemannRochAna_coordinate_self, zero_mul, sub_zero]
  have hi : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ω (fun y ↦ (d y)⁻¹) x :=
    (contDiffAt_inv (𝕜 := ℂ) (hdx.trans_ne ha)).contMDiffAt.comp x hd
  let L : E →L[ℂ] ℂ := mfderiv 𝓘(ℂ, E) 𝓘(ℂ, ℂ) (fun y ↦ (d y)⁻¹) x
  have he : (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, ℂ) (fun y ↦ z y * (d y)⁻¹) x : E →L[ℂ] ℂ) =
      z x • L + (d x)⁻¹ • (b4cov_lineEquiv hE).symm.toContinuousLinearMap := by
    have hh := ((hz.mdifferentiableAt (by simp)).hasMFDerivAt.mul
      (hi.mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
    dsimp only [TangentSpace] at hh ⊢
    simpa only [RiemannRochAna_coordinate_derivative, Pi.mul_def, z, L] using hh
  change (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, ℂ) (fun y ↦ z y * (d y)⁻¹) x : E →L[ℂ] ℂ) ≠ 0
  rw [he]
  simp only [z, RiemannRochAna_coordinate_self, zero_smul, zero_add, hdx]
  intro hzero
  have hh := congrArg (fun L : E →L[ℂ] ℂ ↦ L (b4cov_lineEquiv hE 1)) hzero
  have hinv : a⁻¹ = 0 := by simpa using hh
  exact (inv_ne_zero ha) hinv

/-- RiemannRochAna: a reciprocal-coordinate germ with nonzero differential has ramification index one. -/
theorem RiemannRochAna_ramIndex_one_of_reciprocal_germ
    (f : C → OnePoint ℂ) (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ω f)
    (x : C) (q : C → ℂ) (hq : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ω q x)
    (hqx : q x = 0) (hdq : (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, ℂ) q x : E →L[ℂ] ℂ) ≠ 0)
    (hg : f =ᶠ[𝓝 x] fun y ↦ b4cov_sphInv (q y : OnePoint ℂ)) :
    b4_ramIndex E ℂ f x = 1 := by
  apply (b4cov_ramIndex_eq_one_iff f hf x).mpr
  let F : C → OnePoint ℂ := fun y ↦ b4cov_sphInv (q y : OnePoint ℂ)
  have hF : (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, ℂ) F x : E →L[ℂ] ℂ) =
      mfderiv 𝓘(ℂ, E) 𝓘(ℂ, ℂ) q x := by
    have hh := mfderiv_comp (I := 𝓘(ℂ, E)) (I' := 𝓘(ℂ, ℂ)) (I'' := 𝓘(ℂ, ℂ)) x
      (RiemannRochAna_inverse_coe_holomorphic.mdifferentiableAt (by simp))
      (hq.mdifferentiableAt (by simp))
    dsimp only [TangentSpace] at hh ⊢
    rw [hqx, RiemannRochAna_inverse_coe_derivative, ContinuousLinearMap.id_comp] at hh
    exact hh
  have he : (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, ℂ) f x : E →L[ℂ] ℂ) =
      mfderiv 𝓘(ℂ, E) 𝓘(ℂ, ℂ) F x := by
    have hh := hg.mfderiv_eq (I := 𝓘(ℂ, E)) (I' := 𝓘(ℂ, ℂ))
    ext v
    exact congrArg (fun L : E →L[ℂ] ℂ ↦ L v) hh
  rw [he, hF]
  exact hdq

/-- RiemannRochAna: a nonzero simple principal part gives ramification index one at its pole. -/
theorem RiemannRochAna_ramIndex_one_of_simple_pole
    (hE : Module.finrank ℂ E = 1) (f : C → OnePoint ℂ)
    (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ω f) (x : C) (a : ℂ) (ha : a ≠ 0)
    (u : C → ℂ) (hu : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ω u x)
    (hfx : f x = OnePoint.infty)
    (hfg : ∀ᶠ y in 𝓝[≠] x,
      f y = ((a / RiemannRochAna_coordinate hE x y - u y : ℂ) : OnePoint ℂ)) :
    b4_ramIndex E ℂ f x = 1 := by
  let z := RiemannRochAna_coordinate hE x
  let d : C → ℂ := fun y ↦ a - z y * u y
  let q : C → ℂ := fun y ↦ z y / d y
  have hz := RiemannRochAna_coordinate_analytic hE x x (mem_extChartAt_source x)
  have hd : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ω d x := contMDiffAt_const.sub (hz.mul hu)
  have hd0 : d x ≠ 0 := by
    simpa only [d, z, RiemannRochAna_coordinate_self, zero_mul, sub_zero] using ha
  have hq : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ω q x :=
    hz.mul ((contDiffAt_inv (𝕜 := ℂ) hd0).contMDiffAt.comp x hd)
  have hqx : q x = 0 := by simp only [q, z, RiemannRochAna_coordinate_self, zero_div]
  apply RiemannRochAna_ramIndex_one_of_reciprocal_germ f hf x q hq hqx
    (RiemannRochAna_simple_pole_quotient_derivative hE x a ha u hu)
  have hsrc : (extChartAt 𝓘(ℂ, E) x).source ∈ 𝓝 x := by
    rw [extChartAt_source]
    exact (chartAt E x).open_source.mem_nhds (mem_chart_source E x)
  have hfg' := eventually_nhdsWithin_iff.mp hfg
  filter_upwards [hd.continuousAt.eventually_ne hd0, hsrc, hfg'] with y hdy hys hfy
  by_cases hy : y = x
  · subst y
    rw [hfx, hqx, b4cov_sphInv_zero]
  · have hzy : z y ≠ 0 := RiemannRochAna_coordinate_ne hE x y hys hy
    rw [hfy hy, b4cov_sphInv_coe (show q y ≠ 0 from div_ne_zero hzy hdy)]
    congr 1
    change a / z y - u y = (z y / (a - z y * u y))⁻¹
    field_simp

/-- RiemannRochAna: extending prescribed simple principal parts gives the corresponding divisor bounds. -/
theorem RiemannRochAna_sphere_extension_order [T2Space C]
    (hE : Module.finrank ℂ E = 1) {ι : Type} [Fintype ι]
    (p : ι → C) (hp : Function.Injective p) (c : ι → ℂ) (A : C → ℂ)
    (f : C → OnePoint ℂ) (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ω f)
    (hfdef : ∀ y, f y = if ∃ i, p i = y ∧ c i ≠ 0 then OnePoint.infty else (A y : OnePoint ℂ))
    (hloc : ∀ j, ∃ u : C → ℂ, ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ω u (p j) ∧
      A =ᶠ[𝓝 (p j)] fun y ↦ c j / RiemannRochAna_coordinate hE (p j) y - u y) :
    ∀ x, -(1 : ℤ) ≤ b4c_ord E f x ∧ (x ∉ Set.range p → 0 ≤ b4c_ord E f x) := by
  intro x
  by_cases hzero : f x = (0 : ℂ)
  · simp only [b4c_ord, hzero, if_pos]
    constructor <;> intros <;> omega
  by_cases hinf : f x = OnePoint.infty
  · have hex : ∃ i, p i = x ∧ c i ≠ 0 := by
      by_contra hn
      rw [hfdef, if_neg hn] at hinf
      exact OnePoint.coe_ne_infty _ hinf
    obtain ⟨j, rfl, hcj⟩ := hex
    obtain ⟨u, hu, hAu⟩ := hloc j
    have htest := RiemannRochAna_pole_test_germ p hp c j
    have hfg : ∀ᶠ y in 𝓝[≠] (p j),
        f y = ((c j / RiemannRochAna_coordinate hE (p j) y - u y : ℂ) : OnePoint ℂ) := by
      filter_upwards [nhdsWithin_le_nhds htest, nhdsWithin_le_nhds hAu,
        self_mem_nhdsWithin] with y hy hAy hne
      have hn : ¬ ∃ i, p i = y ∧ c i ≠ 0 := fun h ↦ hne (hy.mp h).1
      rw [hfdef, if_neg hn, hAy]
    have hr := RiemannRochAna_ramIndex_one_of_simple_pole hE f hf (p j) (c j) hcj u hu hinf hfg
    simp only [b4c_ord, if_neg hzero, if_pos hinf, hr]
    refine ⟨by norm_num, ?_⟩
    intro hn
    exact (hn ⟨j, rfl⟩).elim
  · simp only [b4c_ord, if_neg hzero, if_neg hinf]
    constructor <;> intros <;> norm_num

/-- RiemannRochAna: the obstruction construction gives a nonconstant function with at most simple marked poles. -/
theorem RiemannRochAna_exists_meroFun_simple [T2Space C] [CompactSpace C]
    [ConnectedSpace C] (hE : Module.finrank ℂ E = 1)
    (p : Fin (Module.finrank ℂ (b3_HolForm E C) + 1) → C) (hp : Function.Injective p) :
    ∃ f : b4c_MeroFun E C, (∃ x y, f x ≠ f y) ∧
      ∀ x, -(1 : ℤ) ≤ b4c_ord E f x ∧ (x ∉ Set.range p → 0 ≤ b4c_ord E f x) := by
  obtain ⟨χ, hχ, c, ⟨j, hcj⟩, u, hu⟩ := RiemannRochAna_principal_obstruction_relation hE p hp
  let A : C → ℂ := fun z ↦ (∑ i, c i * ((χ i z : ℂ) /
    RiemannRochAna_coordinate hE (p i) z)) - (u : C → ℂ) z
  let f : C → OnePoint ℂ := fun y ↦
    if ∃ i, p i = y ∧ c i ≠ 0 then OnePoint.infty else (A y : OnePoint ℂ)
  have hloc (k) : ∃ v : C → ℂ, ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ω v (p k) ∧
      A =ᶠ[𝓝 (p k)] fun y ↦ c k / RiemannRochAna_coordinate hE (p k) y - v y := by
    refine ⟨u, RiemannRochAna_potential_analytic_at_poles hE p χ
      (fun i ↦ ⟨(hχ i).2.1, (hχ i).2.2.2⟩) c u hu k, ?_⟩
    exact RiemannRochAna_corrected_principal_germ hE p χ
      (fun i ↦ ⟨(hχ i).2.1, (hχ i).2.2.2⟩) c u k
  have hfdef (y) : f y = if ∃ i, p i = y ∧ c i ≠ 0 then OnePoint.infty else (A y : OnePoint ℂ) := rfl
  have hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ω f := by
    have hh := RiemannRochAna_sphere_extension hE p hp c A
      (fun y hy ↦ RiemannRochAna_corrected_principal_analytic hE p χ
        (fun i ↦ ⟨(hχ i).1, (hχ i).2.2.1⟩) c u hu y hy) hloc
    apply hh.congr
    intro y
    dsimp only [f]
    split_ifs <;> rfl
  have hout (y : C) (hy : y ∉ Set.range p) : f y ≠ OnePoint.infty := by
    have hn : ¬ ∃ i, p i = y ∧ c i ≠ 0 := by
      rintro ⟨i, hi, _⟩
      exact hy ⟨i, hi⟩
    simp only [f, if_neg hn]
    exact OnePoint.coe_ne_infty _
  obtain ⟨y, hy⟩ := RiemannRochAna_exists_unmarked hE (p j) p
  have hj : f (p j) = OnePoint.infty := if_pos ⟨j, rfl, hcj⟩
  refine ⟨⟨f, hf, y, hout y hy⟩, ⟨p j, y, ?_⟩, ?_⟩
  · change f (p j) ≠ f y
    rw [hj]
    exact (hout y hy).symm
  · apply RiemannRochAna_sphere_extension_order hE p hp c A f hf _ hloc
    intro z
    dsimp only [f]
    split_ifs <;> rfl


theorem b4c_exists_meroFun_aux [T2Space C] [CompactSpace C] [ConnectedSpace C]
    (hE : Module.finrank ℂ E = 1) (p : Fin (Module.finrank ℂ (b3_HolForm E C) + 1) → C)
    (hp : Function.Injective p) : ∃ f : b4c_MeroFun E C, (∃ x y, f x ≠ f y) ∧
      ∀ x, -(1 : ℤ) ≤ b4c_ord E f x ∧ (x ∉ Set.range p → 0 ≤ b4c_ord E f x) :=
  RiemannRochAna_exists_meroFun_simple hE p hp

#print axioms RiemannRochAna_inverse_coe_derivative
#print axioms RiemannRochAna_coordinate_derivative
#print axioms RiemannRochAna_simple_pole_quotient_derivative
#print axioms RiemannRochAna_ramIndex_one_of_reciprocal_germ
#print axioms RiemannRochAna_ramIndex_one_of_simple_pole
#print axioms RiemannRochAna_sphere_extension_order
#print axioms RiemannRochAna_exists_meroFun_simple
#print axioms b4c_exists_meroFun_aux

end

end RiemannRochAnaPrincipalParts

end HodgeLean.Foundations.Program
