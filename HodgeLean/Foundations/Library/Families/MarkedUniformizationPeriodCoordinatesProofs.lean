module

public import HodgeLean.Foundations.Library.Families.ThetaAmpleUniformization
public import HodgeLean.Adapters.DegreeOneLattice
import HodgeLean.Foundations.Library.Families.FLTComplexAdaptersPointedChecks

/-! # Proofs for exponential period coordinates -/

public section

open AlgebraicGeometry CategoryTheory HodgeLean.Adapters HodgeLean.Foundations.Program

namespace HodgeLean.Foundations.Library.Families.ThetaAmpleComparison

/-- The exponential cover identifies integral periods with straight lattice paths.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), Lemma 1.1.1
and Prop. 1.1.2 (checked against source in `ThetaAmpleUniformization`). -/
theorem exists_markedUniformization_periodCoordinates_aux
    (X : Over (Spec ↧ℂ)) [GrpObj X] [IsCommMonObj X]
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom] :
    ∃ (u : MarkedUniformization X) (ν : abelianPeriodLattice X ≃+ (Fin u.rank → ℤ)),
      ∀ l (t : ℝ), u.cover ((t : ℂ) • b5_lattice _ u.filtration (ν l)) =
        abelianLatticeLoop X l (t : UnitAddCircle) := by
  obtain ⟨ν, _, _, _, hloop⟩ :=
    FLTComplexAdaptersPointedChecks.canonicalCover_latticeLoops_check X
  exact ⟨markedUniformization X, ν, hloop⟩

#print axioms exists_markedUniformization_periodCoordinates_aux

end HodgeLean.Foundations.Library.Families.ThetaAmpleComparison
