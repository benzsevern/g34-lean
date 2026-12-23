module

public import HodgeLean.Adapters.CycleClassDivisorLocal

@[expose] public section

/-! # Exact scalar coordinate in the original complex local homology line
-/
noncomputable section
open CategoryTheory AlgebraicTopology.Singular TopologicalSpace HodgeLean.Adapters
open HodgeLean.RealDefs
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000

/-- The original normalized point coclass evaluates to one on the original
complex local class.
Source: `normalizedPointCoclass`; Borel--Haefliger (1961), §2. -/
theorem normalizedPointCoclass_standard_evaluation (q : ℕ) :
    relativeCohomologyEquivDualHomology ℚ (puncturedPair ℂ q) (2 * q)
      (normalizedPointCoclass q) (standardComplexLocalClass ℚ q) = 1 := by
  change (relativeCohomologyEquivDualHomology ℚ (puncturedPair ℂ q) (2 * q))
    ((relativeCohomologyEquivDualHomology ℚ (puncturedPair ℂ q) (2 * q)).symm
      (normalizedDual (standardComplexLocalClass ℚ q) _)) _ = _
  rw [LinearEquiv.apply_symm_apply]
  exact Classical.choose_spec (Module.Projective.exists_dual_eq_one ℚ
    (standardComplexLocalClass_ne_zero_for_chart q))

#print axioms normalizedPointCoclass_standard_evaluation

/-- The original normal coclass reads the exact scalar of every class in the
complex local homology line.
Source: Borel--Haefliger (1961), §2; `span_standardComplexLocalClass_eq_top_for_chart`. -/
theorem normal_local_class_eq_evaluation_smul (q : ℕ)
    (v : RelativeHomology ℚ (puncturedPair ℂ q) (2 * q)) :
    v = (relativeCohomologyEquivDualHomology ℚ (puncturedPair ℂ q) (2 * q)
      (normalizedPointCoclass q) v) • standardComplexLocalClass ℚ q := by
  have hmem : v ∈ Submodule.span ℚ {standardComplexLocalClass ℚ q} := by
    rw [span_standardComplexLocalClass_eq_top_for_chart]
    exact Submodule.mem_top
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
  rw [← hc, map_smul, normalizedPointCoclass_standard_evaluation]
  simp only [smul_eq_mul, mul_one]

#print axioms normal_local_class_eq_evaluation_smul
end HodgeLean.Foundations.Motives
