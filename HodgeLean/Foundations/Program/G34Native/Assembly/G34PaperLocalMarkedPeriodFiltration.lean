module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperLocalMarkedPeriodFiltrationProofs

/-! # Period filtration of a marked paper fibre

The implication uses the cover cycles of a marking at any point of the paper family. -/

public section

open AlgebraicGeometry
open HodgeLean.Adapters HodgeLean.Foundations.Program

namespace HodgeLean.Foundations.Program.G34Native.G34PaperLocalMarkedPeriod

open G34PaperHmwc

/-- The cycle identification of a paper-fibre marking carries its cover filtration onto the
period filtration of that fibre.
Source: Severn, G34 v1.5, `sec:spread`, `thm:transfer` proof, TeX 369–371
(checked against source). -/
theorem PaperFibreMarking.filtration_map_eq_abelianF
    {n : ℕ} {M : OrdinaryModel n} {K : WeilModel M} {D : MarkedFibres n} {hn : 3 ≤ n}
    {x : ComplexPoint (K.paper D)} (mark : PaperFibreMarking K D hn x) :
    letI : IsIntegral (paperFibre K D hn x).left :=
      b1_baseChange_isIntegral_of_field (K.paperFamily D hn) x.left
    letI : IsProjective (paperFibre K D hn x).hom := mark.projective
    mark.uniformization.filtration.map
      (b2_cplxMap (mark.coordinates.symm.trans mark.lattice).toAddMonoidHom) =
        b2_abelianF (paperFibre K D hn x) :=
  mark.filtration_map_eq_abelianF_aux

#print axioms PaperFibreMarking.filtration_map_eq_abelianF

end HodgeLean.Foundations.Program.G34Native.G34PaperLocalMarkedPeriod
