module

public import HodgeLean.Foundations.Library.RationalHomologyManifold.AmbientCochainEpi
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian

@[expose] public section

/-! Epimorphy of the actual ambient-to-local cochain complex restriction.
-/
noncomputable section
set_option maxHeartbeats 200000
open CategoryTheory CategoryTheory.Limits
namespace HodgeLean.Foundations.RationalHomologyManifold

/-- Actual ambient-to-local restriction is an epimorphism in the category of cochain presheaf complexes.
Source: Hatcher, Algebraic Topology, section 3.1; extension of cochains in every degree.
-/
theorem ambientCochainPresheafComplexRestriction_epi (X : TopCat.{0}) :
    Epi (ambientCochainPresheafComplexRestriction X) := by
  apply HomologicalComplex.epi_of_epi_f
  intro p
  exact ambientCochainPresheafRestriction_epi X p

#print axioms ambientCochainPresheafComplexRestriction_epi
end HodgeLean.Foundations.RationalHomologyManifold
