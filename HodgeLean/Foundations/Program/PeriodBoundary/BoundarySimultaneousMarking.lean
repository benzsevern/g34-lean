module

public import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryCoordinateSimultaneousComparison

@[expose] public section


/-! # The fixed central marking for coordinate-slice estimates -/
noncomputable section
open scoped UpperHalfPlane TensorProduct
namespace HodgeLean.Foundations.Program

/-- Forward central reference map for a normalized coordinate slice.
Source: Schmid, Invent. Math. 22 (1973), §8, (8.24)--(8.27). -/
def boundary_simultaneousForward {n : ℕ}
    (V : d1_PolarizedVHS (Fin n → ℂ) (boundary_punctured n)) (z₀ z : Fin n → ℍ)
    (g : V.L.cFiber (boundary_cover n z₀) ≃ₗ[ℂ] V.L.cFiber (boundary_cover n z₀)) :
    Module.End ℂ (V.L.cFiber (boundary_cover n z₀)) :=
  (e1_expNil (∑ k, (z k : ℂ) •
    (e1_monodromyLog (boundary_monodromy V z₀ k).toLinearMap).baseChange ℂ)) ∘ₗ g.symm.toLinearMap

/-- Backward central reference map, using the negative simultaneous exponent.
Source: Schmid, Invent. Math. 22 (1973), §8, (8.24)--(8.27). -/
def boundary_simultaneousBackward {n : ℕ}
    (V : d1_PolarizedVHS (Fin n → ℂ) (boundary_punctured n)) (z₀ z : Fin n → ℍ)
    (g : V.L.cFiber (boundary_cover n z₀) ≃ₗ[ℂ] V.L.cFiber (boundary_cover n z₀)) :
    Module.End ℂ (V.L.cFiber (boundary_cover n z₀)) :=
  g.toLinearMap ∘ₗ (e1_expNil (-(∑ k, (z k : ℂ) •
    (e1_monodromyLog (boundary_monodromy V z₀ k).toLinearMap).baseChange ℂ)))

/-- The central simultaneous exponential followed by inverse normalization,
with its explicit negative-exponential inverse in the same reference fibre.
Source: Schmid, Invent. Math. 22 (1973), §8, (8.24)--(8.27). -/
def boundary_simultaneousMarking {n : ℕ}
    (V : d1_PolarizedVHS (Fin n → ℂ) (boundary_punctured n)) (z₀ z : Fin n → ℍ)
    (hT : ∀ k, IsNilpotent ((boundary_monodromy V z₀ k).toLinearMap - 1))
    (g : V.L.cFiber (boundary_cover n z₀) ≃ₗ[ℂ] V.L.cFiber (boundary_cover n z₀)) :
    V.L.cFiber (boundary_cover n z₀) ≃ₗ[ℂ] V.L.cFiber (boundary_cover n z₀) := by
  let N := ∑ k, (z k : ℂ) •
    (e1_monodromyLog (boundary_monodromy V z₀ k).toLinearMap).baseChange ℂ
  have hN : IsNilpotent N := boundary_simultaneous_log_nilpotent V z₀ hT (fun k ↦ (z k : ℂ))
  refine { toLinearMap := (e1_expNil N) ∘ₗ g.symm.toLinearMap
           invFun := fun x ↦ g (e1_expNil (-N) x)
           left_inv := ?_
           right_inv := ?_ }
  · intro x
    change g (e1_expNil (-N) (e1_expNil N (g.symm x))) = x
    have h := LinearMap.congr_fun (PeriodDomainGeometryGeo_expNil_neg_mul hN) (g.symm x)
    change e1_expNil (-N) (e1_expNil N (g.symm x)) = g.symm x at h
    rw [h, g.apply_symm_apply]
  · intro x
    change e1_expNil N (g.symm (g (e1_expNil (-N) x))) = x
    rw [g.symm_apply_apply]
    exact LinearMap.congr_fun (PeriodDomainGeometryGeo_expNil_mul_neg hN) x

/-- The retained marking has the specified forward linear map.
Source: Schmid, Invent. Math. 22 (1973), §8, (8.24)--(8.27). -/
theorem boundary_simultaneousMarking_forward {n : ℕ}
    (V : d1_PolarizedVHS (Fin n → ℂ) (boundary_punctured n)) (z₀ z : Fin n → ℍ)
    (hT : ∀ k, IsNilpotent ((boundary_monodromy V z₀ k).toLinearMap - 1))
    (g : V.L.cFiber (boundary_cover n z₀) ≃ₗ[ℂ] V.L.cFiber (boundary_cover n z₀)) :
    (boundary_simultaneousMarking V z₀ z hT g).toLinearMap = boundary_simultaneousForward V z₀ z g := rfl

/-- The inverse marking has the specified backward linear map.
Source: Schmid, Invent. Math. 22 (1973), §8, (8.24)--(8.27). -/
theorem boundary_simultaneousMarking_backward {n : ℕ}
    (V : d1_PolarizedVHS (Fin n → ℂ) (boundary_punctured n)) (z₀ z : Fin n → ℍ)
    (hT : ∀ k, IsNilpotent ((boundary_monodromy V z₀ k).toLinearMap - 1))
    (g : V.L.cFiber (boundary_cover n z₀) ≃ₗ[ℂ] V.L.cFiber (boundary_cover n z₀)) :
    (boundary_simultaneousMarking V z₀ z hT g).symm.toLinearMap = boundary_simultaneousBackward V z₀ z g := rfl

#print axioms boundary_simultaneousForward
#print axioms boundary_simultaneousBackward
#print axioms boundary_simultaneousMarking_forward
#print axioms boundary_simultaneousMarking_backward

#print axioms boundary_simultaneousMarking

/-- The fixed central marking sends the normalized reference flag to the
actual simultaneous untwist at the centre.
Source: Schmid, Invent. Math. 22 (1973), §8, (8.24)--(8.27). -/
theorem boundary_simultaneousMarking_centre {n : ℕ}
    (V : d1_PolarizedVHS (Fin n → ℂ) (boundary_punctured n)) (z₀ z : Fin n → ℍ)
    (hT : ∀ k, IsNilpotent ((boundary_monodromy V z₀ k).toLinearMap - 1))
    (g : V.L.cFiber (boundary_cover n z₀) ≃ₗ[ℂ] V.L.cFiber (boundary_cover n z₀))
    (hg : d1b_act g (boundary_lifted V z₀ z) = boundary_lifted V z₀ z₀) (p : ℤ) :
    (boundary_lifted V z₀ z₀ p).map (boundary_simultaneousMarking V z₀ z hT g).toLinearMap =
      boundary_untwisted V z₀ z p := by
  rw [← hg]
  change ((boundary_lifted V z₀ z p).map g.toLinearMap).map
    ((e1_expNil _) ∘ₗ g.symm.toLinearMap) = _
  rw [← Submodule.map_comp, LinearMap.comp_assoc, g.symm_comp, LinearMap.comp_id]
  rfl

#print axioms boundary_simultaneousMarking_centre
end HodgeLean.Foundations.Program
