module

public import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryCoordinateChartHolomorphic

@[expose] public section


/-! # The retained centre of actual untwist coordinates -/
noncomputable section
open scoped UpperHalfPlane TensorProduct
namespace HodgeLean.Foundations.Program

/-- Relative coordinate untwisting fixes its covering centre.
Source: Schmid, Invent. Math. 22 (1973), §8, (8.16), at parameter zero. -/
theorem boundary_coordinateUntwist_zero {n : ℕ}
    (V : d1_PolarizedVHS (Fin n → ℂ) (boundary_punctured n))
    (z₀ z : Fin n → ℍ) (i : Fin n) :
    boundary_coordinateUntwist V z₀ z i 0 = boundary_lifted V z₀ z := by
  have hv : UpperHalfPlane.ofComplex ((z i : ℂ) + 0) = z i := by
    apply UpperHalfPlane.ext
    rw [add_zero, UpperHalfPlane.ofComplex_apply_of_im_pos (z i).im_pos]
  funext p
  simp only [boundary_coordinateUntwist, hv, Function.update_eq_self,
    sub_self, zero_smul, PeriodDomainGeometryGeo_expNil_zero,
    Module.End.one_eq_id, Submodule.map_id]

#print axioms boundary_coordinateUntwist_zero

/-- The chosen normalized coordinates have value zero at their centre.
Source: Schmid, Invent. Math. 22 (1973), §8, (8.16), centre normalization. -/
theorem boundary_coordinateChart_zero {n : ℕ}
    (V : d1_PolarizedVHS (Fin n → ℂ) (boundary_punctured n))
    (z₀ z : Fin n → ℍ) (i : Fin n)
    (g : V.L.cFiber (boundary_cover n z₀) ≃ₗ[ℂ] V.L.cFiber (boundary_cover n z₀))
    (hg : d1b_act g (boundary_lifted V z₀ z) = boundary_lifted V z₀ z₀) :
    boundary_coordinateChart V z₀ z i g 0 = 0 := by
  have h₀ := boundary_lifted_mem_periodDomain V z₀ z₀
  have hC := d1b_conj_mem V.weight (V.Q (boundary_cover n z₀))
    (d1_hodgeNumbers V (boundary_cover n z₀)) h₀
  have he := d1b_isEmbedding_cell V.weight (V.Q (boundary_cover n z₀))
    (d1_hodgeNumbers V (boundary_cover n z₀)) h₀.1.nondegenerate h₀.1.symm
    (d1b_periodDomain_subset_compactDual _ _ _ h₀) hC.1 hC.2
  have hcell : d1b_cell (boundary_lifted V z₀ z₀)
      ((0 : d1b_nilCoord (V.Q (boundary_cover n z₀))
        (d1b_conj (boundary_lifted V z₀ z₀))) : _) = boundary_lifted V z₀ z₀ := by
    funext p
    simp only [Submodule.coe_zero, d1b_cell, map_zero,
      PeriodDomainGeometryGeo_expNil_zero, Module.End.one_eq_id, Submodule.map_id]
  unfold boundary_coordinateChart
  rw [boundary_coordinateUntwist_zero, hg]
  simpa only [d1b_chartInv, hcell] using Function.leftInverse_invFun he.injective
    (0 : d1b_nilCoord (V.Q (boundary_cover n z₀))
      (d1b_conj (boundary_lifted V z₀ z₀)))

#print axioms boundary_coordinateChart_zero
end HodgeLean.Foundations.Program
