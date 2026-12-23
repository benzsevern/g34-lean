module

public import HodgeLean.Foundations.Motives.CorrespondenceGysinIso
public import HodgeLean.Foundations.Motives.CorrespondenceFilteredDualityChecks
public import HodgeLean.Foundations.Motives.CorrespondenceHodgeQuotientTrace
public import HodgeLean.Foundations.Motives.CorrespondenceFiltrationZeroCutoff
public import HodgeLean.Foundations.Motives.CorrespondencePrimeFlattenedChartCap
public import HodgeLean.Foundations.Motives.CorrespondencePrimeClassNormalization

@[expose] public section

/-! # Independent tests of the fourth correspondence split

The elliptic point tests use actual de Rham filtrations and relative chart caps.
The mutations change the complementary cutoff or multiply the local degree by two.
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace Classical
open AlgebraicTopology.Singular HodgeLean.RealDefs HodgeLean.Adapters
open HodgeLean.Foundations.Program
open scoped TensorProduct
namespace HodgeLean.Foundations.Motives.FourthSplitChecks
set_option maxHeartbeats 400000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace CorrespondenceFourthSplitChecks

abbrev elliptic := b5_model (Fin 2 → ℤ) b2_stdF b2_std_isWeightOne b2_stdForm

end CorrespondenceFourthSplitChecks
open CorrespondenceFourthSplitChecks

local instance fourthSplitCheckGroup : GrpObj elliptic := b5_groupObj _ _ _ _ b2_std_isRiemannForm
local instance fourthSplitCheckIntegral : IsIntegral elliptic.left := b5_integral _ _ _ _ b2_std_isRiemannForm
local instance fourthSplitCheckSmooth : Smooth elliptic.hom := b5_smooth _ _ _ _ b2_std_isRiemannForm
local instance fourthSplitCheckProjective : IsProjective elliptic.hom := b5_projective _ _ _ _ b2_std_isRiemannForm
local instance fourthSplitCheckComm : IsCommMonObj elliptic := b5_commutative _ _ _ _ b2_std_isRiemannForm

namespace CorrespondenceFourthSplitChecks

theorem elliptic_dim : dim elliptic.left = 1 := by
  have h := (LinearEquiv.ofBijective
    (b5_periodDerivative (Fin 2 → ℤ) b2_stdF b2_std_isWeightOne b2_stdForm b2_std_isRiemannForm)
    (b5_periodDerivative_bijective (Fin 2 → ℤ) b2_stdF b2_std_isWeightOne b2_stdForm b2_std_isRiemannForm)).finrank_eq
  have hq := b2_two_mul_finrank b2_stdF b2_std_isWeightOne
  have hz : Module.finrank ℤ (Fin 2 → ℤ) = 2 := by simp
  rw [hz] at hq
  simp only [b5_V, Module.finrank_pi, Fintype.card_fin] at h
  change Module.finrank ℂ ((ℂ ⊗[ℤ] (Fin 2 → ℤ)) ⧸ b2_stdF) = dim elliptic.left at h
  omega

end CorrespondenceFourthSplitChecks
open CorrespondenceFourthSplitChecks

namespace CorrespondenceFourthSplitChecks

def selectedPoint : {x : elliptic.left // Order.coheight x = 1} := by
  letI : SmoothOfRelativeDimension 1 elliptic.hom := by
    rw [← elliptic_dim]
    infer_instance
  have hex : ∃ x : elliptic.left, Order.coheight x = 1 := by
    obtain ⟨x, _, hx⟩ := isClosed_univ.exists_closed_singleton
      (Set.univ_nonempty (α := elliptic.left))
    exact ⟨x, SmoothOfRelativeDimension.coheight_eq_dimension_of_isClosed
      (f := elliptic.hom) x hx⟩
  exact Classical.indefiniteDescription _ hex

end CorrespondenceFourthSplitChecks
open CorrespondenceFourthSplitChecks

namespace CorrespondenceFourthSplitChecks

def pointClass : HQ elliptic 2 :=
  cycleComponentSheafClass elliptic selectedPoint.val selectedPoint.property

end CorrespondenceFourthSplitChecks
open CorrespondenceFourthSplitChecks

namespace CorrespondenceFourthSplitChecks

lemma point_trace : trace elliptic 1 pointClass = 1 :=
  trace_point_normalization elliptic 1 elliptic_dim selectedPoint.val selectedPoint.property

end CorrespondenceFourthSplitChecks
open CorrespondenceFourthSplitChecks

namespace CorrespondenceFourthSplitChecks

lemma point_filtration :
    bettiDeRhamHQ elliptic 2 ((1 : ℂ) ⊗ₜ[ℚ] pointClass) ∈
      hodgeFiltrationComplexSubmodule elliptic 1 2 := by
  rw [bettiDeRhamHQ_tmul, one_smul]
  apply (rationalHodgeClass_iff_deRhamFiltration elliptic 1 pointClass).mp
  rw [hodgeClasses_one_eq_top_of_dimension_one elliptic elliptic_dim]
  exact Submodule.mem_top

end CorrespondenceFourthSplitChecks
open CorrespondenceFourthSplitChecks

namespace CorrespondenceFourthSplitChecks

lemma point_tensor_ne_zero : ((1 : ℂ) ⊗ₜ[ℚ] pointClass) ≠ 0 := by
  intro h
  have ht := congrArg (complexifiedTrace elliptic 1) h
  rw [complexifiedTrace_tmul, point_trace, map_zero] at ht
  norm_num at ht

end CorrespondenceFourthSplitChecks
open CorrespondenceFourthSplitChecks

/-- At the elliptic top-degree cutoff, the actual filtered annihilator identity
is independently computed from the literal zero and full filtration spaces.
Source: Voisin I, §7.3, complementary filtered duality. -/
theorem elliptic_filtered_annihilator_example :
    ∃ E : (ℂ ⊗[ℚ] HQ elliptic 2) ≃ₗ[ℂ] Module.Dual ℂ (ℂ ⊗[ℚ] HQ elliptic 0),
      ((hodgeFiltrationComplexSubmodule elliptic 2 2).comap
        (bettiDeRhamHQ elliptic 2)).map E.toLinearMap =
      ((hodgeFiltrationComplexSubmodule elliptic 0 0).comap
        (bettiDeRhamHQ elliptic 0)).dualAnnihilator := by
  obtain ⟨E, _⟩ := exists_complex_trace_duality elliptic 1 2 0 elliptic_dim (by omega)
  refine ⟨E, ?_⟩
  have hF : (hodgeFiltrationComplexSubmodule elliptic 2 2).comap
      (bettiDeRhamHQ elliptic 2) = ⊥ := by
    rw [hodgeFiltration_eq_bot_above_dimension elliptic 2 2 (by rw [elliptic_dim]; norm_num)]
    exact LinearMap.ker_eq_bot.mpr (spec_injective_bettiDeRhamHQ elliptic 2)
  have hG : (hodgeFiltrationComplexSubmodule elliptic 0 0).comap
      (bettiDeRhamHQ elliptic 0) = ⊤ := by
    apply top_unique
    intro x _
    exact complexified_class_mem_filtration_zero elliptic 0 x
  rw [hF, hG, Submodule.map_bot, Submodule.dualAnnihilator_top]

example : ∃ E : (ℂ ⊗[ℚ] HQ elliptic 2) ≃ₗ[ℂ] Module.Dual ℂ (ℂ ⊗[ℚ] HQ elliptic 0),
    ((hodgeFiltrationComplexSubmodule elliptic 2 2).comap
      (bettiDeRhamHQ elliptic 2)).map E.toLinearMap =
    ((hodgeFiltrationComplexSubmodule elliptic 0 0).comap
      (bettiDeRhamHQ elliptic 0)).dualAnnihilator := elliptic_filtered_annihilator_example

/-- The actual endpoint filtration dimensions have the prescribed sum.
Mutation target: adding one to the complementary dimension sum.
Source: Voisin I, §7.3; the endpoint de Rham truncations. -/
theorem complementary_filtered_dimension_sum_index_mutation :
    Module.finrank ℂ ((hodgeFiltrationComplexSubmodule elliptic 2 2).comap
        (bettiDeRhamHQ elliptic 2)) +
      Module.finrank ℂ ((hodgeFiltrationComplexSubmodule elliptic 0 0).comap
        (bettiDeRhamHQ elliptic 0)) = Module.finrank ℂ (ℂ ⊗[ℚ] HQ elliptic 0) ∧
    Module.finrank ℂ ((hodgeFiltrationComplexSubmodule elliptic 2 2).comap
        (bettiDeRhamHQ elliptic 2)) +
      Module.finrank ℂ ((hodgeFiltrationComplexSubmodule elliptic 0 0).comap
        (bettiDeRhamHQ elliptic 0)) ≠ Module.finrank ℂ (ℂ ⊗[ℚ] HQ elliptic 0) + 1 := by
  have hF : (hodgeFiltrationComplexSubmodule elliptic 2 2).comap
      (bettiDeRhamHQ elliptic 2) = ⊥ := by
    rw [hodgeFiltration_eq_bot_above_dimension elliptic 2 2 (by rw [elliptic_dim]; norm_num)]
    exact LinearMap.ker_eq_bot.mpr (spec_injective_bettiDeRhamHQ elliptic 2)
  have hG : (hodgeFiltrationComplexSubmodule elliptic 0 0).comap
      (bettiDeRhamHQ elliptic 0) = ⊤ := by
    apply top_unique
    intro x _
    exact complexified_class_mem_filtration_zero elliptic 0 x
  rw [hF, hG, finrank_bot, finrank_top, zero_add]
  exact ⟨rfl, by omega⟩

example := complementary_filtered_dimension_sum_index_mutation

/-- Raising the complementary cutoff loses a nonzero top-degree class.
Mutation target: replace F⁰H⁰ with F¹H⁰ in the annihilator equality.
Source: Voisin I, §7.3. -/
theorem complementary_filtered_annihilator_aux_cutoff_mutation :
    (1 + 1 - 2 : ℕ) = 0 ∧
    ∃ a : ℂ ⊗[ℚ] HQ elliptic 2,
      a ≠ 0 ∧
      (∀ b : ℂ ⊗[ℚ] HQ elliptic 0,
        bettiDeRhamHQ elliptic 0 b ∈ hodgeFiltrationComplexSubmodule elliptic 1 0 →
        complexifiedTrace elliptic 1
          ((cupProductOf elliptic).cupC (show 2+0=2 by omega) a b) = 0) ∧
      bettiDeRhamHQ elliptic 2 a ∉ hodgeFiltrationComplexSubmodule elliptic 2 2 ∧
      ∃ b : ℂ ⊗[ℚ] HQ elliptic 0,
        bettiDeRhamHQ elliptic 0 b ∈ hodgeFiltrationComplexSubmodule elliptic 0 0 ∧
        complexifiedTrace elliptic 1
          ((cupProductOf elliptic).cupC (show 2+0=2 by omega) a b) = 1 :=
  FilteredDualityChecks.raised_detector_cutoff_nonzero_point_check

/-- The constructed normalized relative elliptic point class has a nonzero
actual chart cap. Doubling its coefficient changes that cap.
Mutation target: double the sheet-degree coefficient in the local cap formula.
Source: Fulton, Intersection Theory, §19.1; Hatcher, §3.3. -/
theorem proper_prime_local_cap_degree_aux_scale_mutation :
    ∃ β : RelativeCohomology ℚ
      (TopPair.ofSubset (X := TopCat.of (ComplexPoint elliptic))
        (a3b4_cycleSupport elliptic.hom
          (Function.locallyFinsuppWithin.single selectedPoint.val (1 : ℚ)))ᶜ) 2,
      a3b4_IsCycleClass elliptic.hom
        (Function.locallyFinsuppWithin.single selectedPoint.val (1 : ℚ)) 1 β ∧
      ∃ L : RelativeCohomology ℚ
        (TopPair.ofSubset (X := TopCat.of (ComplexPoint elliptic))
          (a3b4_cycleSupport elliptic.hom
            (Function.locallyFinsuppWithin.single selectedPoint.val (1 : ℚ)))ᶜ) 2 →ₗ[ℚ]
          RelativeHomology ℚ (puncturedPair ℂ 0) 0,
        L β = standardComplexLocalClass ℚ 0 ∧ L ((2 : ℚ) • β) ≠ L β := by
  obtain ⟨β, hβ, _⟩ := exists_normalized_actual_prime elliptic 1
    selectedPoint.val selectedPoint.property
  let w := Classical.choice (nonempty_complexPoint_cycleComponentSmoothLocusOver
    elliptic selectedPoint.val)
  let y := Point.map (cycleComponentSmoothLocusClosedLiftOver elliptic selectedPoint.val) w
  let x := Point.map (openInclusion elliptic
    (cycleComponentSmoothLocusAmbientOpen elliptic selectedPoint.val)) y
  have hx : x ∈ cycleComponentSmoothSupportAmbientOpen elliptic selectedPoint.val :=
    (cycleComponentSmoothLocusAmbientOpen_analytic_image elliptic selectedPoint.val).subset ⟨y, rfl⟩
  have hxS : x ∈ cycleComponentSupport elliptic selectedPoint.val :=
    (cycleComponentSmoothLocusClosedLift_complexPoints_range elliptic selectedPoint.val).subset
      ⟨w, rfl⟩
  obtain ⟨e, he, hS, hhol, hcap⟩ := normalized_prime_flattened_chart_cap elliptic
    1 0 (by simpa using elliptic_dim) selectedPoint.val selectedPoint.property β hβ x hx hxS
  let W := flattenedSupportNeighborhood (Fin 0 → ℂ) 1 e x he
  let L := ambientChartCanonicalCapLinear elliptic 1 0 (by simpa using elliptic_dim)
    e x he ((hS x he).mp ((prime_cycle_analytic_support elliptic selectedPoint.val).symm ▸ hxS))
    (a3b4_cycleSupport elliptic.hom (Function.locallyFinsuppWithin.single selectedPoint.val (1 : ℚ)))
    hS W (flattenedSupportNeighborhood_subset_source (Fin 0 → ℂ) 1 e x he) W.isOpen
    (mem_flattenedSupportNeighborhood (Fin 0 → ℂ) 1 e x he)
  refine ⟨β, hβ, L, hcap, ?_⟩
  rw [map_smul, hcap]
  intro h
  have ht : (2 : ℚ) = 1 := (smul_left_injective ℚ
    (standardComplexLocalClass_ne_zero_for_chart 0)) (h.trans (one_smul ℚ _).symm)
  norm_num at ht

example := proper_prime_local_cap_degree_aux_scale_mutation
example := complementary_filtered_annihilator_aux_cutoff_mutation

/-- Identity proper transport preserves the actual nonzero elliptic point class.
Mutation target: double the degree in the supported-to-absolute assembly.
Source: Fulton, Intersection Theory, §§1.4, 19.1. -/
theorem proper_prime_gysin_degree_scale_mutation :
    a1p_degree (𝟙 elliptic.left) selectedPoint.val = 1 ∧
    gysin (𝟙 elliptic) 1 1 1 1 (by omega) (by omega) pointClass = pointClass ∧
    gysin (𝟙 elliptic) 1 1 1 1 (by omega) (by omega) pointClass ≠
      (2 : ℚ) • pointClass := by
  have hid : gysin (𝟙 elliptic) 1 1 1 1 (by omega) (by omega) pointClass = pointClass := by
    rw [gysin_iso_eq_inverse_pullback (𝟙 elliptic) 1 1 elliptic_dim elliptic_dim (by omega),
      IsIso.inv_id, spec_homPullback_id, LinearMap.id_apply]
  refine ⟨Scheme.Hom.residueDegree_id _, hid, ?_⟩
  rw [hid]
  intro h
  have ht := congrArg (trace elliptic 1) h
  rw [map_smul, point_trace] at ht
  norm_num at ht

example := proper_prime_gysin_degree_scale_mutation

#print axioms complementary_filtered_dimension_sum_index_mutation
#print axioms proper_prime_gysin_degree_scale_mutation

#print axioms elliptic_filtered_annihilator_example
#print axioms complementary_filtered_annihilator_aux_cutoff_mutation
#print axioms proper_prime_local_cap_degree_aux_scale_mutation

end HodgeLean.Foundations.Motives.FourthSplitChecks
