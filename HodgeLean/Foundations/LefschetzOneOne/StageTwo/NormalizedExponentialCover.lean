module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.NormalizedExponentialFibers
public import Mathlib.Analysis.Complex.CoveringMap

@[expose] public section

/-! The actual normalized exponential covering with literal integer deck translations. -/
noncomputable section
set_option maxHeartbeats 200000
open Topology
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo

/-- The normalized exponential as a map to the punctured complex line.
Source: Voisin, Hodge Theory and Complex Algebraic Geometry I, Theorem 11.30. -/
def normalizedExpCover (z : ℂ) : {w : ℂ // w ≠ 0} :=
  ⟨Complex.exp ((2 * Real.pi * Complex.I) * z), Complex.exp_ne_zero _⟩

/-- The actual normalized exponential is the quotient covering by literal integral translations.
Source: Voisin, Hodge Theory and Complex Algebraic Geometry I, Theorem 11.30. -/
theorem normalizedExpCover_isAddQuotient :
    IsAddQuotientCoveringMap normalizedExpCover (AddSubgroup.zmultiples (1 : ℂ)) := by
  have hk : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  have hq : IsQuotientMap normalizedExpCover :=
    Complex.isAddQuotientCoveringMap_exp.toIsQuotientMap.comp
      (Homeomorph.mulLeft₀ (2 * Real.pi * Complex.I : ℂ) hk).isQuotientMap
  apply hq.isAddQuotientCoveringMap_of_addSubgroup _
    ⟨NormedSpace.discreteTopology_zmultiples _⟩
  intro z w
  rw [Subtype.ext_iff]
  change Complex.exp ((2 * Real.pi * Complex.I) * z) =
    Complex.exp ((2 * Real.pi * Complex.I) * w) ↔ _
  rw [eq_comm, normalizedExp_eq_iff, AddSubgroup.mem_zmultiples_iff]
  simp only [zsmul_eq_mul, mul_one]
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨n, by linear_combination -hn⟩
  · rintro ⟨n, hn⟩
    exact ⟨n, by linear_combination -hn⟩

#print axioms normalizedExpCover_isAddQuotient
end HodgeLean.Foundations.LefschetzOneOne.StageTwo
