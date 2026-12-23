module

public import HodgeLean.Foundations.Program.PeriodBoundary.SchmidPolydiscExtension

@[expose] public section

/-!
# The simultaneous extension statement

Checked: B1 is the origin specialization of the general Schmid extension
clause. Its frames span the actual simultaneous untwist on the interior.
-/

noncomputable section
open Topology Manifold
open scoped UpperHalfPlane

namespace HodgeLean.Foundations.Program

/-- B1: an effective weight-one polarized integral variation with unipotent
coordinate monodromies has a jointly holomorphic untwisted frame near the
origin, including the nearby coordinate strata. The frame has the rank of
the original Hodge subspace on the entire rational complexification.
Source: Schmid, Invent. Math. 22 (1973), (4.12), p. 233 (extension clause),
and (8.34)--(8.35), p. 291 (joint extension). -/
theorem boundary_common_extension_aux {n : ℕ} (hn : 0 < n)
    (V : d1_PolarizedVHS (Fin n → ℂ) (boundary_punctured n))
    (z₀ : Fin n → ℍ) (hw : V.weight = 1) (h0 : ∀ b, V.F 0 b = ⊤)
    (Λ : Submodule ℤ (V.L.fiber (boundary_cover n z₀)))
    (hΛ : ∀ j, e1_IsIntegralLattice (boundary_monodromy V z₀ j).toLinearMap Λ)
    (hT : ∀ j, IsNilpotent ((boundary_monodromy V z₀ j).toLinearMap - 1)) :
    ∃ U : TopologicalSpace.Opens (Fin n → ℂ), (0 : Fin n → ℂ) ∈ U ∧
      ∃ σ : Fin (Module.finrank ℂ (V.F 1 (boundary_cover n z₀))) →
        (Fin n → ℂ) → V.L.cFiber (boundary_cover n z₀),
        (∀ i, AnalyticOnNhd ℂ (fun u ↦ d1_coord _ (σ i u)) U) ∧
        (∀ u ∈ U, LinearIndependent ℂ (fun i ↦ σ i u)) ∧
        (∀ z, (boundary_cover n z).val ∈ U →
          Submodule.span ℂ (Set.range fun i ↦ σ i (boundary_cover n z).val) =
            boundary_untwisted V z₀ z 1) := by
  obtain ⟨U, hU, _, σ, hσ, hind, heq⟩ :=
    schmid_polydisc_extension_aux hn V z₀ Λ hΛ hT 1 0
      (fun j ↦ by simp only [Pi.zero_apply, norm_zero]; exact zero_lt_one)
  exact ⟨U, hU, σ, hσ, hind, heq⟩

#print axioms boundary_common_extension_aux

end HodgeLean.Foundations.Program
