module

public import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryBasePin
public import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryTotalUntwist

@[expose] public section


/-! # Continuous interior approximations of the specified untwist -/
noncomputable section
open Filter Topology
open scoped UpperHalfPlane TensorProduct
namespace HodgeLean.Foundations.Program

/-- The actual phase-pinned covering flag equals the totalized descended
flag evaluated on the continuous pinned base map.
Source: Schmid, Invent. Math. 22 (1973), §4, descent of ψ along the exponential cover. -/
theorem boundary_phasePin_untwist_eq_basePin {n : ℕ}
    (V : d1_PolarizedVHS (Fin n → ℂ) (boundary_punctured n)) (z₀ : Fin n → ℍ)
    (hT : ∀ k, IsNilpotent ((boundary_monodromy V z₀ k).toLinearMap - 1))
    (u : boundary_punctured n) (S : Finset (Fin n)) (t : ℝ) (ht : 0 < t) (p : ℤ) :
    boundary_untwisted V z₀ (boundary_phasePin (boundary_principalLift u) S t ht) p =
      boundary_totalUntwist V z₀ (boundary_basePin S t u.val) p := by
  let z := boundary_phasePin (boundary_principalLift u) S t ht
  have hcover : (boundary_cover n z).val = boundary_basePin S t u.val :=
    boundary_cover_phasePin u S t ht
  have heq := congrArg (fun G ↦ G p)
    (boundary_totalUntwist_of_mem V z₀ (boundary_cover n z))
  rw [boundary_descendedUntwist_cover V z₀ hT z p] at heq
  rw [← hcover]
  exact heq.symm

#print axioms boundary_phasePin_untwist_eq_basePin

/-- Every positive-height pinned approximation has a limit at the chosen
boundary point, by continuity at its interior pinned image.
Source: Schmid, Invent. Math. 22 (1973), §4, holomorphy of ψ;
continuity of coordinate pinning. -/
theorem boundary_pinned_projection_tendsto {n : ℕ}
    (V : d1_PolarizedVHS (Fin n → ℂ) (boundary_punctured n)) (z₀ : Fin n → ℍ)
    (hT : ∀ k, IsNilpotent ((boundary_monodromy V z₀ k).toLinearMap - 1))
    (x : Fin n → ℂ) (hx : ∀ j, ‖x j‖ < 1) (S : Finset (Fin n))
    (hS : ∀ j, j ∈ S ↔ x j = 0) (t : ℝ) (ht : 0 < t) (p : ℤ) :
    Tendsto (fun u : boundary_punctured n ↦
      d1b_proj (boundary_totalUntwist V z₀ (boundary_basePin S t u.val) p))
      (comap Subtype.val (𝓝 x))
      (𝓝 (d1b_proj (boundary_totalUntwist V z₀ (boundary_basePin S t x) p))) := by
  have hp := boundary_basePin_mem S t ht x hx hS
  have hcont := (boundary_totalUntwist_continuousOn V z₀ hT
    (boundary_basePin S t x) hp).continuousAt ((boundary_punctured n).isOpen.mem_nhds hp)
  have hproj := (PeriodDomainGeometryGeo_continuous_proj
    (V := V.L.fiber (boundary_cover n z₀)) p).continuousAt.comp hcont
  exact (hproj.comp (boundary_basePin_continuous S t).continuousAt).tendsto.comp tendsto_comap

#print axioms boundary_pinned_projection_tendsto
end HodgeLean.Foundations.Program
