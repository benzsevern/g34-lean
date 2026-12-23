module

public import HodgeLean.Foundations.Program.SchoenSelectedGeometryFlatCurve
public import HodgeLean.Foundations.Program.SchoenSelectedGeometryLineStalks

@[expose] public section

/-! # Flatness of dominant families over the projective line
-/

noncomputable section
open CategoryTheory AlgebraicGeometry
open HodgeLean.Foundations.Program
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000

/-- A dominant integral family over the complex projective line is flat. -/
theorem dominant_projective_line_flat
    (K : Scheme.{0}) [IsIntegral K]
    (f : K ⟶ ProjectiveSpace (Fin 2) (Spec ↧ℂ)) [QuasiCompact f] [IsDominant f] :
    Flat f := by
  letI : IsIntegral (ProjectiveSpace (Fin 2) (Spec ↧ℂ)) := s0_complex_projective_integral 1
  exact s0_flat_of_dominant_dedekind_stalks f s0_projective_line_stalk_dedekind

/-- A generic point mapping to the generic point of the projective line gives
a flat integral family. -/
theorem projective_line_flat_of_genericPoint
    (K : Scheme.{0}) [IsIntegral K]
    (f : K ⟶ ProjectiveSpace (Fin 2) (Spec ↧ℂ)) [QuasiCompact f]
    (hf : letI : IsIntegral (ProjectiveSpace (Fin 2) (Spec ↧ℂ)) := s0_complex_projective_integral 1
      f (genericPoint K) = genericPoint (ProjectiveSpace (Fin 2) (Spec ↧ℂ))) :
    Flat f := by
  letI : IsIntegral (ProjectiveSpace (Fin 2) (Spec ↧ℂ)) := s0_complex_projective_integral 1
  letI : IsDominant f := by
    constructor
    rw [denseRange_iff_closure_range]
    apply Set.Subset.antisymm (Set.subset_univ _)
    rw [← (genericPoint_spec (ProjectiveSpace (Fin 2) (Spec ↧ℂ))).def]
    apply closure_mono
    intro y hy
    obtain rfl := Set.mem_singleton_iff.mp hy
    exact ⟨genericPoint K, hf⟩
  exact dominant_projective_line_flat K f

end HodgeLean.Foundations.Motives
