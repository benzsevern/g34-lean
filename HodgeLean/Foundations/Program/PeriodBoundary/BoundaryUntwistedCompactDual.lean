module

public import HodgeLean.Foundations.Program.PeriodBoundary.BoundarySimultaneousLog
public import HodgeLean.Foundations.Program.PeriodDomainGeometry

@[expose] public section


/-! # The actual simultaneous untwist in the fixed compact dual -/
noncomputable section
open scoped UpperHalfPlane TensorProduct
namespace HodgeLean.Foundations.Program

/-- The actual untwisted flag takes values in the compact dual of the
retained polarized period domain, with the original Hodge-step ranks.
Source: Schmid, Invent. Math. 22 (1973), §4, the map ψ of (4.12). -/
theorem boundary_untwisted_mem_compactDual {n : ℕ}
    (V : d1_PolarizedVHS (Fin n → ℂ) (boundary_punctured n)) (z₀ : Fin n → ℍ)
    (hT : ∀ k, IsNilpotent ((boundary_monodromy V z₀ k).toLinearMap - 1))
    (z : Fin n → ℍ) :
    boundary_untwisted V z₀ z ∈ d1b_CompactDual V.weight
      (V.Q (boundary_cover n z₀)) (d1_hodgeNumbers V (boundary_cover n z₀)) := by
  let G := boundary_lifted V z₀ z
  have hG := d1b_periodDomain_subset_compactDual V.weight
    (V.Q (boundary_cover n z₀)) (d1_hodgeNumbers V (boundary_cover n z₀))
    (boundary_lifted_mem_periodDomain V z₀ z)
  let e := LinearEquiv.ofBijective _
    (boundary_actual_expNil_bijective V z₀ hT (fun k ↦ (z k : ℂ)))
  have he : ∀ x y, (V.Q (boundary_cover n z₀)).baseChange ℂ (e x) (e y) =
      (V.Q (boundary_cover n z₀)).baseChange ℂ x y :=
    boundary_actual_expNil_isometry V z₀ hT (fun k ↦ (z k : ℂ))
  have hmap (p : ℤ) : boundary_untwisted V z₀ z p = (G p).map e.toLinearMap := rfl
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro p q hpq
    rw [hmap, hmap]
    exact Submodule.map_mono (hG.1.antitone hpq)
  · obtain ⟨a, ha⟩ := hG.1.exhaustive
    refine ⟨a, ?_⟩
    rw [hmap, show G a = ⊤ from ha, Submodule.map_top, LinearEquiv.range]
  · obtain ⟨c, hc⟩ := hG.1.separated
    exact ⟨c, by rw [hmap, show G c = ⊥ from hc, Submodule.map_bot]⟩
  · intro p
    rw [hmap, hmap, show G (V.weight - p + 1) =
      ((V.Q (boundary_cover n z₀)).baseChange ℂ).orthogonal (G p) from hG.1.orthogonal p]
    exact PeriodDomainGeometryGeo_map_orthogonal _ e he (G p)
  · exact boundary_untwisted_finrank V z₀ hT z

#print axioms boundary_untwisted_mem_compactDual
end HodgeLean.Foundations.Program
