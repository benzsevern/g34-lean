module

public import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryActualMonodromy
public import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryLogPolarization
public import HodgeLean.Foundations.Program.PeriodDomainGeometryGeoChart

@[expose] public section

/-! # The simultaneous logarithm on the retained reference fibre -/
noncomputable section
open scoped UpperHalfPlane TensorProduct
namespace HodgeLean.Foundations.Program

/-- Every complex linear combination of the actual commuting monodromy
logarithms is nilpotent on the retained reference fibre.
Source: Schmid, Invent. Math. 22 (1973), §4, commuting nilpotent logarithms. -/
theorem boundary_simultaneous_log_nilpotent {n : ℕ}
    (V : d1_PolarizedVHS (Fin n → ℂ) (boundary_punctured n)) (z₀ : Fin n → ℍ)
    (hT : ∀ k, IsNilpotent ((boundary_monodromy V z₀ k).toLinearMap - 1))
    (c : Fin n → ℂ) :
    IsNilpotent (∑ k, c k •
      (e1_monodromyLog (boundary_monodromy V z₀ k).toLinearMap).baseChange ℂ) := by
  apply Commute.isNilpotent_sum
  · intro k _
    exact ((e1_monodromyLog_isNilpotent (boundary_monodromy V z₀ k).toLinearMap).map
      (Module.End.baseChangeHom ℚ ℂ _)).smul (c k)
  · intro i j _ _
    exact (((boundary_actual_log_commute V z₀ hT i j).map
      (Module.End.baseChangeHom ℚ ℂ _)).smul_left (c i)).smul_right (c j)

#print axioms boundary_simultaneous_log_nilpotent

/-- The actual simultaneous exponential preserves the complex bilinear
reference polarization. This statement does not assert real positivity.
Source: Schmid, Invent. Math. 22 (1973), §4, the complex polarization group. -/
theorem boundary_actual_expNil_isometry {n : ℕ}
    (V : d1_PolarizedVHS (Fin n → ℂ) (boundary_punctured n)) (z₀ : Fin n → ℍ)
    (hT : ∀ k, IsNilpotent ((boundary_monodromy V z₀ k).toLinearMap - 1))
    (c : Fin n → ℂ) (x y : V.L.cFiber (boundary_cover n z₀)) :
    (V.Q (boundary_cover n z₀)).baseChange ℂ
      (e1_expNil (∑ k, c k •
        (e1_monodromyLog (boundary_monodromy V z₀ k).toLinearMap).baseChange ℂ) x)
      (e1_expNil (∑ k, c k •
        (e1_monodromyLog (boundary_monodromy V z₀ k).toLinearMap).baseChange ℂ) y) =
      (V.Q (boundary_cover n z₀)).baseChange ℂ x y := by
  exact LimitMixedHodgeTop2.expNil_isometry_complex _
    (boundary_simultaneous_log_nilpotent V z₀ hT c)
    (boundary_simultaneous_log_skew V z₀ c) x y

#print axioms boundary_actual_expNil_isometry

/-- The exponential used by the simultaneous untwist is bijective, with
the negative exponential as inverse.
Source: Schmid, Invent. Math. 22 (1973), §4, the nilpotent exponential. -/
theorem boundary_actual_expNil_bijective {n : ℕ}
    (V : d1_PolarizedVHS (Fin n → ℂ) (boundary_punctured n)) (z₀ : Fin n → ℍ)
    (hT : ∀ k, IsNilpotent ((boundary_monodromy V z₀ k).toLinearMap - 1))
    (c : Fin n → ℂ) :
    Function.Bijective (e1_expNil (∑ k, c k •
      (e1_monodromyLog (boundary_monodromy V z₀ k).toLinearMap).baseChange ℂ)) := by
  let N := ∑ k, c k •
    (e1_monodromyLog (boundary_monodromy V z₀ k).toLinearMap).baseChange ℂ
  have hN : IsNilpotent N := boundary_simultaneous_log_nilpotent V z₀ hT c
  have hl : Function.LeftInverse (e1_expNil (-N)) (e1_expNil N) := by
    intro x
    change (e1_expNil (-N) * e1_expNil N) x = x
    rw [PeriodDomainGeometryGeo_expNil_neg_mul hN]
    rfl
  have hr : Function.RightInverse (e1_expNil (-N)) (e1_expNil N) := by
    intro x
    change (e1_expNil N * e1_expNil (-N)) x = x
    rw [PeriodDomainGeometryGeo_expNil_mul_neg hN]
    rfl
  exact ⟨hl.injective, hr.surjective⟩

#print axioms boundary_actual_expNil_bijective

/-- The actual simultaneous untwist retains every reference Hodge-step rank.
Source: Schmid, Invent. Math. 22 (1973), §4, the untwisted flag map. -/
theorem boundary_untwisted_finrank {n : ℕ}
    (V : d1_PolarizedVHS (Fin n → ℂ) (boundary_punctured n)) (z₀ : Fin n → ℍ)
    (hT : ∀ k, IsNilpotent ((boundary_monodromy V z₀ k).toLinearMap - 1))
    (z : Fin n → ℍ) (p : ℤ) :
    Module.finrank ℂ (boundary_untwisted V z₀ z p) =
      Module.finrank ℂ (V.F p (boundary_cover n z₀)) := by
  let e := LinearEquiv.ofBijective _ (boundary_actual_expNil_bijective V z₀ hT (fun k ↦ (z k : ℂ)))
  calc
    Module.finrank ℂ (boundary_untwisted V z₀ z p) =
        Module.finrank ℂ (boundary_lifted V z₀ z p) := e.finrank_map_eq _
    _ = Module.finrank ℂ (V.F p (boundary_cover n z₀)) := boundary_lifted_finrank V z₀ z p

#print axioms boundary_untwisted_finrank
end HodgeLean.Foundations.Program
