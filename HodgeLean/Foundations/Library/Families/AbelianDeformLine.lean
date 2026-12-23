module

public import HodgeLean.Foundations.Library.Families.AbelianDeformLineProofs

/-!
# Line gluing on a square-zero thickening

Unit 6 uses an affine presentation of the specified line on the reduction.
The equivalence gives the implication from vanishing of the computed Čech class
to a lifted line with the specified restriction, and the converse for each choice of lifted units.
-/

public section

open AlgebraicGeometry CategoryTheory

namespace HodgeLean.Foundations.Library.Families.AbelianDeformLine

universe u

/-- A presentation of the prescribed line on the reduction gives lifted transition units.
For each choice of these units, the triple-overlap class vanishes exactly when the line lifts.
Source: Stacks Project (2026), Lemma 37.4.1, Tag 0C6R (checked against source).
Application: G34 v1.5 §2.1 Unit 6. -/
theorem line_lift_obstruction_eq_zero_iff
    {X Y : Scheme.{u}} (i : X ⟶ Y) [IsClosedImmersion i] (hI : i.ker * i.ker = ⊥)
    (K : Y.OrderedAffineCover) (hAff : ∀ a b, IsAffineOpen (K.U a ⊓ K.U b))
    (g : Scheme.Modules.UnitCocycle (fun a => i ⁻¹ᵁ K.U a))
    (L : X.Modules) (hL : Nonempty (Scheme.Modules.glueOfCocycle g ≅ L)) :
    let C := idealCech i K
    Nonempty (LiftedTransitions i K g) ∧
      ∀ e : LiftedTransitions i K g, ∃ z : C.cycles 2, e.RepresentsDefect z ∧
        ((C.homologyπ 2).hom z = 0 ↔
          ∃ M : Y.Modules, Scheme.Modules.IsInvertible M ∧
            Nonempty ((Scheme.Modules.pullback i).obj M ≅ L)) :=
  line_lift_obstruction_eq_zero_iff_aux i hI K hAff g L hL

#print axioms line_lift_obstruction_eq_zero_iff

end HodgeLean.Foundations.Library.Families.AbelianDeformLine
