module

public import HodgeLean.Foundations.Library.Hilbert.ProjectiveTwistingReconstructionProofs

/-!
# Reconstruction from an identity projective presentation

The coordinate presentation over the identity determines the twisting sheaf
through the coordinate frames and their transition ratios.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory MvPolynomial
open Scheme.Modules

namespace HodgeLean.Foundations.Library.Hilbert

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Reconstruct the twisting sheaf from the frames of an identity presentation.
Source: NYLL, `TwistingSheafReconstruction.lean:94`, checked against source. -/
theorem twistingSheaf_iso_of_identityPresentation (R : Type) [CommRing R] (n : ℕ)
    (M : (Proj (homogeneousSubmodule (Fin (n + 1)) R)).Modules)
    (P : M.ProjPresentation (ProjSpace.π R n) n) (hP : P.toProj = 𝟙 _) :
    Nonempty (M ≅ ProjSpace.twistingSheaf R n) :=
  twistingSheaf_iso_of_identityPresentation_aux R n M P hP

example : Nonempty (ProjSpace.twistingSheaf ℚ 1 ≅ ProjSpace.twistingSheaf ℚ 1) :=
  twistingSheaf_iso_of_identityPresentation ℚ 1 _
    (ProjSpace.twistingSheafPresentation ℚ 1) rfl

#print axioms twistingSheaf_iso_of_identityPresentation

end HodgeLean.Foundations.Library.Hilbert
