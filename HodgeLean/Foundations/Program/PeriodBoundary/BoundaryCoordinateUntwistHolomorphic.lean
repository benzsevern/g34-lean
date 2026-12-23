module

public import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryCoordinateUntwist
public import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryFamilyActions
public import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryFamilyPullback

@[expose] public section


/-! # Holomorphic frames of the actual periodic coordinate untwist -/
noncomputable section
open Manifold
open scoped UpperHalfPlane TensorProduct ContDiff
namespace HodgeLean.Foundations.Program
open HodgeBlocks

/-- The actual coordinate untwist has holomorphic local frames wherever its
translated complex coordinate remains in the upper half-plane.
Source: Schmid, Invent. Math. 22 (1973), §8, (8.16). -/
theorem boundary_coordinateUntwist_holomorphic {n : ℕ}
    (V : d1_PolarizedVHS (Fin n → ℂ) (boundary_punctured n))
    (z₀ z : Fin n → ℍ) (i : Fin n) (p : ℤ) :
    d1_IsHolomorphicFamilyOn ℂ (fun u ↦ boundary_coordinateUntwist V z₀ z i u p)
      {u : ℂ | 0 < ((z i : ℂ) + u).im} := by
  let W : Set ℂ := {u | 0 < ((z i : ℂ) + u).im}
  have hW : IsOpen W := isOpen_lt continuous_const
    (Complex.continuous_im.comp (continuous_const.add continuous_id))
  let F := fun u : ℂ ↦ boundary_lifted V z₀
    (Function.update z i (UpperHalfPlane.ofComplex ((z i : ℂ) + u))) p
  have hF : d1_IsHolomorphicFamilyOn ℂ F W :=
    boundary_holomorphicFamily_comp _ _ (boundary_lifted_slice_complex_holomorphic V z₀ z i p)
      (fun u : ℂ ↦ (z i : ℂ) + u) W hW
      (contMDiff_const.add contMDiff_id).contMDiffOn (fun _ hu ↦ hu)
  let N := (e1_monodromyLog (boundary_monodromy V z₀ i).toLinearMap).baseChange ℂ
  have hN : IsNilpotent N :=
    (e1_monodromyLog_isNilpotent (boundary_monodromy V z₀ i).toLinearMap).map
      (Module.End.baseChangeHom ℚ ℂ _)
  have hE := boundary_holomorphicFamily_expNil N hN (fun u : ℂ ↦ u) F W
    contMDiff_id.contMDiffOn hF
  intro u hu
  obtain ⟨O, hO, huO, hOW, k, σ, hσ, hspan⟩ := hE u hu
  refine ⟨O, hO, huO, hOW, k, σ, hσ, ?_⟩
  intro v hv
  refine ⟨(hspan v hv).1, ?_⟩
  have hcoef : ((UpperHalfPlane.ofComplex ((z i : ℂ) + v) : ℍ) : ℂ) - (z i : ℂ) = v := by
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos (hOW hv)]
    simp
  change Submodule.span ℂ (Set.range fun j ↦ σ j v) =
    (F v).map (e1_expNil ((((UpperHalfPlane.ofComplex ((z i : ℂ) + v) : ℍ) : ℂ) - (z i : ℂ)) • N))
  rw [hcoef]
  exact (hspan v hv).2

#print axioms boundary_coordinateUntwist_holomorphic
end HodgeLean.Foundations.Program
