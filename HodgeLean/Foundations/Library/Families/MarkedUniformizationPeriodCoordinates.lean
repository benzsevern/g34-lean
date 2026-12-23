module

public import HodgeLean.Foundations.Library.Families.MarkedUniformizationPeriodCoordinatesProofs

/-! # Exponential cover in period coordinates

A projective complex abelian variety supplies a cover identifying its lattice paths
with the exponential loops. -/

public section

open AlgebraicGeometry CategoryTheory HodgeLean.Adapters HodgeLean.Foundations.Program

namespace HodgeLean.Foundations.Library.Families.ThetaAmpleComparison

/-- The integral lattice paths of the exponential cover are the abelian lattice loops.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), Lemma 1.1.1
and Prop. 1.1.2 (checked against source in `ThetaAmpleUniformization`). -/
theorem exists_markedUniformization_periodCoordinates
    (X : Over (Spec ↧ℂ)) [GrpObj X] [IsCommMonObj X]
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom] :
    ∃ (u : MarkedUniformization X) (ν : abelianPeriodLattice X ≃+ (Fin u.rank → ℤ)),
      ∀ l (t : ℝ), u.cover ((t : ℂ) • b5_lattice _ u.filtration (ν l)) =
        abelianLatticeLoop X l (t : UnitAddCircle) :=
  exists_markedUniformization_periodCoordinates_aux X

#print axioms exists_markedUniformization_periodCoordinates

end HodgeLean.Foundations.Library.Families.ThetaAmpleComparison
