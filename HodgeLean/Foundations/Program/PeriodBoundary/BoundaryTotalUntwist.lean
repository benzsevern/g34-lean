module

public import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryDescendedUntwistContinuous

@[expose] public section


noncomputable section
open Topology Manifold
open scoped UpperHalfPlane TensorProduct
namespace HodgeLean.Foundations.Program

/-- A total ambient function for `extendFrom`, retaining the specified
untwist on the punctured polydisc and the reference flag elsewhere.
Source: Mathlib `extendFrom`; Schmid, Invent. Math. 22 (1973), §4,
the specified descended map ψ. -/
def boundary_totalUntwist {n : ℕ}
    (V : d1_PolarizedVHS (Fin n → ℂ) (boundary_punctured n)) (z₀ : Fin n → ℍ) :
    (Fin n → ℂ) → d1b_Flag (V.L.fiber (boundary_cover n z₀)) := by
  classical
  exact fun u ↦ if h : u ∈ boundary_punctured n then boundary_descendedUntwist V z₀ ⟨u, h⟩
    else boundary_lifted V z₀ z₀

#print axioms boundary_totalUntwist

/-- Totalization retains the literal descended map on its original domain.
Source: Mathlib `extendFrom`, totalization of a function on a subset. -/
theorem boundary_totalUntwist_of_mem {n : ℕ}
    (V : d1_PolarizedVHS (Fin n → ℂ) (boundary_punctured n)) (z₀ : Fin n → ℍ)
    (u : boundary_punctured n) :
    boundary_totalUntwist V z₀ u = boundary_descendedUntwist V z₀ u := by
  simp [boundary_totalUntwist, u.property]
  rfl

#print axioms boundary_totalUntwist_of_mem

/-- The totalized function is continuous on the punctured polydisc.
Source: Schmid, Invent. Math. 22 (1973), §4, holomorphy of ψ in (4.12). -/
theorem boundary_totalUntwist_continuousOn {n : ℕ}
    (V : d1_PolarizedVHS (Fin n → ℂ) (boundary_punctured n)) (z₀ : Fin n → ℍ)
    (hT : ∀ k, IsNilpotent ((boundary_monodromy V z₀ k).toLinearMap - 1)) :
    ContinuousOn (boundary_totalUntwist V z₀) (boundary_punctured n : Set (Fin n → ℂ)) := by
  rw [continuousOn_iff_continuous_restrict]
  change Continuous (fun u : boundary_punctured n ↦ boundary_totalUntwist V z₀ u)
  have heq : (fun u : boundary_punctured n ↦ boundary_totalUntwist V z₀ u) =
      boundary_descendedUntwist V z₀ := funext (boundary_totalUntwist_of_mem V z₀)
  rw [heq]
  exact boundary_descendedUntwist_continuous V z₀ hT

#print axioms boundary_totalUntwist_continuousOn

/-- On its original domain the totalized map takes values in the retained
compact dual, with the original polarization and all Hodge numbers.
Source: Schmid, Invent. Math. 22 (1973), §4, the compact-dual-valued map ψ. -/
theorem boundary_totalUntwist_mem_compactDual {n : ℕ}
    (V : d1_PolarizedVHS (Fin n → ℂ) (boundary_punctured n)) (z₀ : Fin n → ℍ)
    (hT : ∀ k, IsNilpotent ((boundary_monodromy V z₀ k).toLinearMap - 1)) :
    Set.MapsTo (boundary_totalUntwist V z₀) (boundary_punctured n : Set (Fin n → ℂ))
      (d1b_CompactDual V.weight (V.Q (boundary_cover n z₀))
        (d1_hodgeNumbers V (boundary_cover n z₀))) := by
  intro u hu
  change boundary_totalUntwist V z₀ (⟨u, hu⟩ : boundary_punctured n) ∈ _
  rw [boundary_totalUntwist_of_mem]
  exact boundary_descendedUntwist_mem_compactDual V z₀ hT ⟨u, hu⟩

#print axioms boundary_totalUntwist_mem_compactDual

end HodgeLean.Foundations.Program
