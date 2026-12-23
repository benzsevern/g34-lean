module

public import HodgeConjecture.Definitions.AlgebraicGeometry.ComplexPoint.Basic
public import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic

@[expose] public section

open AlgebraicGeometry

namespace CategoryTheory.Over

/-- Maps from a reduced complex scheme locally of finite type to a separated complex scheme
are determined by their actions on complex points.

Consumer: `HodgeLean.Foundations.Program.G34Native.G34PaperModuliA2W.reMarking_atTransport_target`
uses uniqueness of the algebraic morphism in the canonical re-marking.

Source: Stacks Project, Lemma 33.14.1 (Tag 0478) for closed-point density and rationality, and
Lemma 26.21.5 (Tag 01KM) for the closed equalizer. See also Görtz–Wedhorn, *Algebraic Geometry I:
Schemes* (2010), Proposition 3.35 and §5.1. Checked against source.
-/
theorem hom_ext_of_point_map {Y X : Over (Spec ↧ℂ)} [IsReduced Y.left]
    [LocallyOfFiniteType Y.hom] [IsSeparated X.hom] {f g : Y ⟶ X}
    (h : Point.map f = Point.map g) : f = g := by
  have : JacobsonSpace Y.left := LocallyOfFiniteType.jacobsonSpace Y.hom
  refine OverMorphism.ext (ext_of_fromSpecResidueField_eq f.left g.left X.hom
    (closedPoints Y.left) (dense_iff_closure_eq.mpr closure_closedPoints) ?_
    (f.w.trans g.w.symm))
  intro x hx
  let p : ComplexPoint Y :=
    Over.homMk (pointOfClosedPoint Y.hom x hx) (pointOfClosedPoint_comp Y.hom x hx)
  have hp : pointOfClosedPoint Y.hom x hx ≫ f.left =
      pointOfClosedPoint Y.hom x hx ≫ g.left :=
    congrArg (fun q : ComplexPoint X => q.left) (congrFun h p)
  rw [← cancel_epi (Spec.map (residueFieldIsoBase Y.hom x hx).hom)]
  simpa only [pointOfClosedPoint, Category.assoc] using hp

#print axioms CategoryTheory.Over.hom_ext_of_point_map

end CategoryTheory.Over
