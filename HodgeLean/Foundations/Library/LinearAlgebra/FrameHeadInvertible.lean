module

public import HodgeLean.Foundations.Library.LinearAlgebra.FrameSplitting
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

@[expose] public section

/-! # Invertible heads depend on the plane rather than its frame -/
noncomputable section
namespace HodgeLean.Foundations.Library
variable {E P : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup P] [NormedSpace ℂ P] [FiniteDimensional ℂ P]

/-- A second frame of the same plane has invertible head whenever the
original frame does. The plane equality is used literally. -/
theorem frame_head_isUnit_of_range
    (p : E →L[ℂ] P) (s t : P →L[ℂ] E)
    (h : LinearMap.range s.toLinearMap = LinearMap.range t.toLinearMap)
    (ht : IsUnit (p.comp t)) : IsUnit (p.comp s) := by
  have hsurj : Function.Surjective (p.comp t) := by
    obtain ⟨u, hu⟩ := ht
    intro y
    refine ⟨(↑u⁻¹ : P →L[ℂ] P) y, ?_⟩
    rw [← hu]
    exact congrArg (fun L : P →L[ℂ] P ↦ L y) u.mul_inv
  have hrange : LinearMap.range (p.toLinearMap.comp s.toLinearMap) = ⊤ := by
    rw [LinearMap.range_comp, h, ← LinearMap.range_comp]
    exact LinearMap.range_eq_top.mpr hsurj
  have hu := (LinearMap.isUnit_iff_range_eq_top (p.comp s).toLinearMap).mpr hrange
  exact hu.map (Module.End.toContinuousLinearMap P)

#print axioms frame_head_isUnit_of_range
end HodgeLean.Foundations.Library
