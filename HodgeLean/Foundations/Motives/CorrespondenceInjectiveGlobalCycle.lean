module

public import HodgeLean.Foundations.ComplexSheafSingularParts.EdgeMap
public import Mathlib.Algebra.Category.Grp.EpiMono

@[expose] public section

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false

/-- Every hypercohomology class of a K-injective sheaf complex is represented by an actual global cocycle. -/
theorem exists_globalSections_cycle_of_isKInjective (X : Over (Spec ↧ℂ))
    (I : CochainComplex (AnalyticAdditiveSheaf X) ℤ) [I.IsKInjective]
    (n : ℤ) (α : ℍ^n(X; I)) :
    ∃ z : (TopCat.Sheaf.globalSectionsComplexInt (TopCat.of (ComplexPoint X)) I).cycles n,
      globalSectionsToHypercohomology X I n
        ((TopCat.Sheaf.globalSectionsComplexInt (TopCat.of (ComplexPoint X)) I).homologyπ n z) = α := by
  obtain ⟨h, hh⟩ := (globalSectionsToHypercohomology_bijective_of_isKInjective X I n).surjective α
  obtain ⟨z, hz⟩ := (AddCommGrpCat.epi_iff_surjective
    ((TopCat.Sheaf.globalSectionsComplexInt (TopCat.of (ComplexPoint X)) I).homologyπ n)).mp
      inferInstance h
  exact ⟨z, by rw [hz]; exact hh⟩

end HodgeLean.Foundations.Motives
