module

public import HodgeLean.Foundations.Program.TorusAlgebraization
public import HodgeLean.Foundations.Motives.CorrespondenceComplexifiedTrace
public import HodgeLean.Foundations.Motives.CorrespondenceHodgeCurve
public import HodgeLean.Foundations.Motives.CorrespondenceRationalHodgeFiltration
public import HodgeLean.Foundations.Motives.CorrespondenceHodgeFiltrationAboveDimension
public import HodgeLean.Adapters.BettiDeRham

@[expose] public section

/-! # Positive-degree independent filtration checks

The fixed elliptic model supplies a point class in degree two. Its trace is
one, its filtration cutoff is one, and cutoff two rejects the same class.
No general filtered duality or resolution statement is imported.
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
open HodgeLean.RealDefs HodgeLean.Adapters HodgeLean.Foundations.Program
open scoped TensorProduct
namespace HodgeLean.Foundations.Motives.FilteredDualityChecks
set_option maxHeartbeats 400000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
namespace CorrespondenceFilteredDualityChecks

abbrev elliptic := b5_model (Fin 2 → ℤ) b2_stdF b2_std_isWeightOne b2_stdForm

end CorrespondenceFilteredDualityChecks
open CorrespondenceFilteredDualityChecks

local instance filteredCheckGroup : GrpObj elliptic := b5_groupObj _ _ _ _ b2_std_isRiemannForm
local instance filteredCheckIntegral : IsIntegral elliptic.left := b5_integral _ _ _ _ b2_std_isRiemannForm
local instance filteredCheckSmooth : Smooth elliptic.hom := b5_smooth _ _ _ _ b2_std_isRiemannForm
local instance filteredCheckProjective : IsProjective elliptic.hom := b5_projective _ _ _ _ b2_std_isRiemannForm
local instance filteredCheckComm : IsCommMonObj elliptic := b5_commutative _ _ _ _ b2_std_isRiemannForm

namespace CorrespondenceFilteredDualityChecks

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

end CorrespondenceFilteredDualityChecks
open CorrespondenceFilteredDualityChecks

namespace CorrespondenceFilteredDualityChecks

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

end CorrespondenceFilteredDualityChecks
open CorrespondenceFilteredDualityChecks

namespace CorrespondenceFilteredDualityChecks

def pointClass : HQ elliptic 2 :=
  cycleComponentSheafClass elliptic selectedPoint.val selectedPoint.property

end CorrespondenceFilteredDualityChecks
open CorrespondenceFilteredDualityChecks

namespace CorrespondenceFilteredDualityChecks

lemma point_trace : trace elliptic 1 pointClass = 1 :=
  trace_point_normalization elliptic 1 elliptic_dim selectedPoint.val selectedPoint.property

end CorrespondenceFilteredDualityChecks
open CorrespondenceFilteredDualityChecks

namespace CorrespondenceFilteredDualityChecks

lemma point_filtration :
    bettiDeRhamHQ elliptic 2 ((1 : ℂ) ⊗ₜ[ℚ] pointClass) ∈
      hodgeFiltrationComplexSubmodule elliptic 1 2 := by
  rw [bettiDeRhamHQ_tmul, one_smul]
  apply (rationalHodgeClass_iff_deRhamFiltration elliptic 1 pointClass).mp
  rw [hodgeClasses_one_eq_top_of_dimension_one elliptic elliptic_dim]
  exact Submodule.mem_top

end CorrespondenceFilteredDualityChecks
open CorrespondenceFilteredDualityChecks

namespace CorrespondenceFilteredDualityChecks

lemma point_tensor_ne_zero : ((1 : ℂ) ⊗ₜ[ℚ] pointClass) ≠ 0 := by
  intro h
  have ht := congrArg (complexifiedTrace elliptic 1) h
  rw [complexifiedTrace_tmul, point_trace, map_zero] at ht
  norm_num at ht

end CorrespondenceFilteredDualityChecks
open CorrespondenceFilteredDualityChecks

/-- The actual positive-degree point class has filtration cutoff one and trace one.
Source: Voisin I, §7.3; Fulton, Intersection Theory, §19.1. -/
theorem positive_degree_filtration_example :
    bettiDeRhamHQ elliptic 2 ((1 : ℂ) ⊗ₜ[ℚ] pointClass) ∈
      hodgeFiltrationComplexSubmodule elliptic 1 2 ∧
    complexifiedTrace elliptic 1 ((1 : ℂ) ⊗ₜ[ℚ] pointClass) = 1 := by
  refine ⟨point_filtration, ?_⟩
  rw [complexifiedTrace_tmul, point_trace]
  norm_num

namespace CorrespondenceFilteredDualityChecks

theorem filtration_detected_by_trace_aux_falsification :
    bettiDeRhamHQ elliptic 2 ((1 : ℂ) ⊗ₜ[ℚ] pointClass) ∉
      hodgeFiltrationComplexSubmodule elliptic 2 2 := by
  rw [hodgeFiltration_eq_bot_above_dimension elliptic 2 2 (by rw [elliptic_dim]; norm_num)]
  intro h
  apply point_tensor_ne_zero
  apply spec_injective_bettiDeRhamHQ elliptic 2
  exact (Submodule.mem_bot ℂ).mp h |>.trans (map_zero _).symm

end CorrespondenceFilteredDualityChecks
open CorrespondenceFilteredDualityChecks

namespace CorrespondenceFilteredDualityChecks

lemma point_unit_trace :
    complexifiedTrace elliptic 1 ((cupProductOf elliptic).cupC (show 2+0=2 by omega)
      ((1 : ℂ) ⊗ₜ[ℚ] pointClass) ((1 : ℂ) ⊗ₜ[ℚ] cupUnit elliptic)) = 1 := by
  rw [CupProduct.cupC_tmul, one_mul]
  change complexifiedTrace elliptic 1 ((1 : ℂ) ⊗ₜ[ℚ]
    ((cupProductOf elliptic).cup (add_zero 2) pointClass (unitClass elliptic))) = 1
  rw [(cupProductOf elliptic).cup_one, complexifiedTrace_tmul, point_trace]
  norm_num

end CorrespondenceFilteredDualityChecks
open CorrespondenceFilteredDualityChecks

namespace CorrespondenceFilteredDualityChecks

theorem filtered_trace_annihilation_falsification :
    complexifiedTrace elliptic 1 ((cupProductOf elliptic).cupC (show 2+0=2 by omega)
      ((1 : ℂ) ⊗ₜ[ℚ] pointClass) ((1 : ℂ) ⊗ₜ[ℚ] cupUnit elliptic)) ≠ 0 := by
  rw [point_unit_trace]
  exact one_ne_zero

end CorrespondenceFilteredDualityChecks
open CorrespondenceFilteredDualityChecks

/-- The actual point class annihilates every complementary F¹ degree-zero test.
The test space is computed independently from the literal filtration cutoff.
Source: Voisin I, §7.3; the de Rham truncation in degree zero. -/
theorem positive_degree_annihilation_example
    (b : ℂ ⊗[ℚ] HQ elliptic 0)
    (hb : bettiDeRhamHQ elliptic 0 b ∈ hodgeFiltrationComplexSubmodule elliptic 1 0) :
    complexifiedTrace elliptic 1 ((cupProductOf elliptic).cupC (show 2+0=2 by omega)
      ((1 : ℂ) ⊗ₜ[ℚ] pointClass) b) = 0 := by
  have hz : b = 0 := by
    apply spec_injective_bettiDeRhamHQ elliptic 0
    rw [HodgeLean.RealDefs.hodgeFiltration_eq_bot_of_lt elliptic (by norm_num : (0 : ℤ) < 1)] at hb
    exact (Submodule.mem_bot ℂ).mp hb |>.trans (map_zero _).symm
  rw [hz, map_zero, map_zero]

/-- Raising the complementary test cutoff from zero to one loses detection
of the point class outside the second filtration step. -/
theorem raised_detector_cutoff_counterexample :
    ∃ a : ℂ ⊗[ℚ] HQ elliptic 2,
      (∀ b : ℂ ⊗[ℚ] HQ elliptic 0,
        bettiDeRhamHQ elliptic 0 b ∈ hodgeFiltrationComplexSubmodule elliptic 1 0 →
        complexifiedTrace elliptic 1
          ((cupProductOf elliptic).cupC (show 2+0=2 by omega) a b) = 0) ∧
      bettiDeRhamHQ elliptic 2 a ∉ hodgeFiltrationComplexSubmodule elliptic 2 2 := by
  exact ⟨(1 : ℂ) ⊗ₜ[ℚ] pointClass, positive_degree_annihilation_example,
    filtration_detected_by_trace_aux_falsification⟩

/-- With n = 1, i = 2, j = 0 and p = 2, the nonzero point class
annihilates the raised cutoff, while a test at the prescribed cutoff has trace one. -/
theorem raised_detector_cutoff_nonzero_point_check :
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
          ((cupProductOf elliptic).cupC (show 2+0=2 by omega) a b) = 1 := by
  refine ⟨by omega, (1 : ℂ) ⊗ₜ[ℚ] pointClass, point_tensor_ne_zero,
    positive_degree_annihilation_example, filtration_detected_by_trace_aux_falsification,
    (1 : ℂ) ⊗ₜ[ℚ] cupUnit elliptic, ?_, point_unit_trace⟩
  rw [hodgeFiltration_eq_top_of_nonpos elliptic (by omega : (0 : ℤ) ≤ 0)]
  exact Submodule.mem_top

#print axioms raised_detector_cutoff_counterexample
#print axioms raised_detector_cutoff_nonzero_point_check

example := positive_degree_annihilation_example
example := positive_degree_filtration_example
example := point_unit_trace
#print axioms positive_degree_filtration_example
#print axioms positive_degree_annihilation_example
#print axioms filtration_detected_by_trace_aux_falsification
#print axioms filtered_trace_annihilation_falsification
end HodgeLean.Foundations.Motives.FilteredDualityChecks
