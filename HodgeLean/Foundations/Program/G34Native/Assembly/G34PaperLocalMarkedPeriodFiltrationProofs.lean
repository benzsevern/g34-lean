module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperLocalMarkedPeriodDefs
public import HodgeLean.Foundations.Program.RelativeTorusAbelianDefs
import HodgeLean.Foundations.Library.Families.FLTComplexAdaptersPointed
import HodgeLean.Foundations.Program.TorusAlgebraizationB56Period

/-! # Proofs for the paper-fibre filtration comparison -/

public section

open AlgebraicGeometry TopologicalSpace
open HodgeLean.Adapters HodgeLean.Foundations.Program
open HodgeLean.Foundations.Library.Families

namespace HodgeLean.Foundations.Program.G34Native.G34PaperLocalMarkedPeriod

open G34PaperHmwc

theorem PaperFibreMarking.filtration_map_eq_abelianF_aux
    {n : ℕ} {M : OrdinaryModel n} {K : WeilModel M} {D : MarkedFibres n} {hn : 3 ≤ n}
    {x : ComplexPoint (K.paper D)} (mark : PaperFibreMarking K D hn x) :
    letI : IsIntegral (paperFibre K D hn x).left :=
      b1_baseChange_isIntegral_of_field (K.paperFamily D hn) x.left
    letI : IsProjective (paperFibre K D hn x).hom := mark.projective
    mark.uniformization.filtration.map
      (b2_cplxMap (mark.coordinates.symm.trans mark.lattice).toAddMonoidHom) =
        b2_abelianF (paperFibre K D hn x) := by
  letI : IsIntegral (paperFibre K D hn x).left :=
    b1_baseChange_isIntegral_of_field (K.paperFamily D hn) x.left
  letI : IsProjective (paperFibre K D hn x).hom := mark.projective
  let X := paperFibre K D hn x
  let u := mark.uniformization
  let e : (Fin u.rank → ℤ) ≃+ abelianPeriodLattice X :=
    mark.coordinates.symm.trans mark.lattice
  have hloop (l : abelianPeriodLattice X) (r : ℝ) :
      u.cover ((r : ℂ) • b5_lattice (Fin u.rank → ℤ) u.filtration (e.symm l)) =
        abelianLatticeLoop X l (r : UnitAddCircle) := by
    change u.cover ((r : ℂ) • b5_lattice (Fin u.rank → ℤ) u.filtration
      (mark.coordinates (mark.lattice.symm l))) = _
    have hl := mark.coverCycles (mark.lattice.symm l) r
    rw [AddEquiv.apply_symm_apply] at hl
    exact hl
  obtain ⟨c, _, hc⟩ :=
    FLTComplexAdaptersPointed.exists_pointedCoverEquiv_of_latticeLoops X u e.symm hloop
  have hperiod (l : Fin u.rank → ℤ) :
      (e l : Fin (dim X.left) → ℂ) = c (b5_lattice (Fin u.rank → ℤ) u.filtration l) := by
    simpa only [AddEquiv.symm_apply_apply] using (hc (e l)).symm
  exact b56_filtration_eq (F := u.filtration) (abelianPeriodLattice X) e.toAddMonoidHom
    e.surjective c.toLinearEquiv.toLinearMap c.injective hperiod

#print axioms PaperFibreMarking.filtration_map_eq_abelianF_aux

end HodgeLean.Foundations.Program.G34Native.G34PaperLocalMarkedPeriod
