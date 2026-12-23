module

public import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryLocalCoverSection
public import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryFamilyPullback

@[expose] public section


/-! # Holomorphic frames of the descended actual untwist -/
noncomputable section
open Manifold
open scoped UpperHalfPlane TensorProduct ContDiff
namespace HodgeLean.Foundations.Program

/-- The specified descended untwist has jointly holomorphic local frames
on the punctured polydisc, in the original common reference fibre.
Source: Schmid, Invent. Math. 22 (1973), §4, the descended map ψ in (4.12). -/
theorem boundary_descendedUntwist_holomorphic {n : ℕ}
    (V : d1_PolarizedVHS (Fin n → ℂ) (boundary_punctured n)) (z₀ : Fin n → ℍ)
    (hT : ∀ k, IsNilpotent ((boundary_monodromy V z₀ k).toLinearMap - 1)) (p : ℤ) :
    d1_IsHolomorphicFamilyOn (Fin n → ℂ)
      (fun u : boundary_punctured n ↦ boundary_descendedUntwist V z₀ u p) Set.univ := by
  intro u _
  obtain ⟨W, hWo, huW, s, hs, hcov⟩ := boundary_cover_local_section u
  have hF := boundary_holomorphicFamily_comp
    (fun z : boundary_upperDomain n ↦
      boundary_untwisted V z₀ (fun j ↦ ⟨z.val j, z.property j⟩) p)
    Set.univ (boundary_untwisted_joint_holomorphic V z₀ hT p)
    s W hWo hs (fun _ _ ↦ Set.mem_univ _)
  obtain ⟨O, hO, huO, hOW, k, σ, hσ, hspan⟩ := hF u huW
  refine ⟨O, hO, huO, Set.subset_univ _, k, σ, hσ, fun v hv ↦ ?_⟩
  have he := boundary_descendedUntwist_cover V z₀ hT
    (fun j ↦ ⟨(s v).val j, (s v).property j⟩) p
  rw [hcov v (hOW hv)] at he
  exact ⟨(hspan v hv).1, (hspan v hv).2.trans he.symm⟩

#print axioms boundary_descendedUntwist_holomorphic

/-- The descended flag lies in the same compact dual as its covering map,
with the original reference polarization and Hodge numbers.
Source: Schmid, Invent. Math. 22 (1973), §4, the descended map ψ. -/
theorem boundary_descendedUntwist_mem_compactDual {n : ℕ}
    (V : d1_PolarizedVHS (Fin n → ℂ) (boundary_punctured n)) (z₀ : Fin n → ℍ)
    (hT : ∀ k, IsNilpotent ((boundary_monodromy V z₀ k).toLinearMap - 1))
    (u : boundary_punctured n) :
    boundary_descendedUntwist V z₀ u ∈ d1b_CompactDual V.weight
      (V.Q (boundary_cover n z₀)) (d1_hodgeNumbers V (boundary_cover n z₀)) := by
  exact boundary_untwisted_mem_compactDual V z₀ hT (boundary_principalLift u)

#print axioms boundary_descendedUntwist_mem_compactDual

/-- The descended untwisted Hodge steps retain the original reference ranks.
Source: Schmid, Invent. Math. 22 (1973), §4, the descended flag map. -/
theorem boundary_descendedUntwist_finrank {n : ℕ}
    (V : d1_PolarizedVHS (Fin n → ℂ) (boundary_punctured n)) (z₀ : Fin n → ℍ)
    (hT : ∀ k, IsNilpotent ((boundary_monodromy V z₀ k).toLinearMap - 1))
    (u : boundary_punctured n) (p : ℤ) :
    Module.finrank ℂ (boundary_descendedUntwist V z₀ u p) =
      Module.finrank ℂ (V.F p (boundary_cover n z₀)) := by
  exact boundary_untwisted_finrank V z₀ hT (boundary_principalLift u) p

#print axioms boundary_descendedUntwist_finrank
end HodgeLean.Foundations.Program
