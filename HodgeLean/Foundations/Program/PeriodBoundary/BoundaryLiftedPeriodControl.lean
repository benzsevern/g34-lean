module

public import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryPolydiscGeometry
public import HodgeLean.Foundations.Program.VariationHodgePeriod

@[expose] public section


/-!
# Polarization and ranks of the actual lifted period map

The period subspaces here use the specified inverse path transport on the
simultaneous cover. No chart or limiting filtration is supplied as input.
-/

noncomputable section
open Topology Manifold
open scoped UpperHalfPlane TensorProduct

namespace HodgeLean.Foundations.Program

/-- Inverse transport retains the polarization of every Hodge step in the
single rational reference fibre, in every weight.
Source: Schmid, Invent. Math. 22 (1973), §3 and §4 before (4.12);
Griffiths, Publ. Math. IHES 38 (1970), §1, flat polarization. -/
theorem boundary_lifted_isPolarized {n : ℕ}
    (V : d1_PolarizedVHS (Fin n → ℂ) (boundary_punctured n))
    (z₀ z : Fin n → ℍ) :
    d1_IsPolarizedFiltration V.weight (V.Q (boundary_cover n z₀))
      (boundary_lifted V z₀ z) := by
  let τ := V.L.transport (Path.Homotopic.Quotient.mk
    ((PathConnectedSpace.somePath z z₀).map (boundary_cover n).continuous))
  exact d1per_isPolarized_map τ (V.polarized (boundary_cover n z))
    (fun x y ↦ V.flat _ _ _ x y)
    (V.polarized (boundary_cover n z₀)).nondegenerate
    (V.polarized (boundary_cover n z₀)).symm

#print axioms boundary_lifted_isPolarized

/-- The actual lifted Hodge steps have the reference rank throughout the
simultaneous cover. Only the deposited holomorphic subbundles and path
transport are used; no limiting frame or boundary extension is assumed.
Source: Griffiths, Publ. Math. IHES 38 (1970), §1, locally constant Hodge
numbers; Schmid, Invent. Math. 22 (1973), §3--§4. -/
theorem boundary_lifted_finrank {n : ℕ}
    (V : d1_PolarizedVHS (Fin n → ℂ) (boundary_punctured n))
    (z₀ z : Fin n → ℍ) (p : ℤ) :
    Module.finrank ℂ (boundary_lifted V z₀ z p) =
      Module.finrank ℂ (V.F p (boundary_cover n z₀)) := by
  have hr := d1per_finrank_isLocallyConstant (Fin n → ℂ) V.L (V.F p) (V.holomorphic p)
  have heq := hr.apply_eq_of_isPreconnected
    (isPreconnected_range (boundary_cover n).continuous) ⟨z, rfl⟩ ⟨z₀, rfl⟩
  let τ := LinearEquiv.baseChange ℚ ℂ _ _
    (V.L.transport (Path.Homotopic.Quotient.mk
      ((PathConnectedSpace.somePath z z₀).map (boundary_cover n).continuous)))
  calc
    Module.finrank ℂ (boundary_lifted V z₀ z p) =
        Module.finrank ℂ ((V.F p (boundary_cover n z)).map τ.toLinearMap) := rfl
    _ = Module.finrank ℂ (V.F p (boundary_cover n z)) := τ.finrank_map_eq _
    _ = Module.finrank ℂ (V.F p (boundary_cover n z₀)) := heq

#print axioms boundary_lifted_finrank

/-- The actual inverse-transport period map takes values in the polarized
period domain with the fixed reference Hodge numbers, in every weight.
Source: Schmid, Invent. Math. 22 (1973), §3--§4, the lifted period map
before the untwist in (4.12); Griffiths, Publ. Math. IHES 38 (1970), §1. -/
theorem boundary_lifted_mem_periodDomain {n : ℕ}
    (V : d1_PolarizedVHS (Fin n → ℂ) (boundary_punctured n))
    (z₀ z : Fin n → ℍ) :
    boundary_lifted V z₀ z ∈ d1_PeriodDomain V.weight
      (V.Q (boundary_cover n z₀)) (d1_hodgeNumbers V (boundary_cover n z₀)) :=
  ⟨boundary_lifted_isPolarized V z₀ z, fun p ↦ boundary_lifted_finrank V z₀ z p⟩

#print axioms boundary_lifted_mem_periodDomain

end HodgeLean.Foundations.Program
