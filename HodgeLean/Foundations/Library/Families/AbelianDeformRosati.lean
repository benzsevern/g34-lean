module

public import HodgeLean.Foundations.Library.Families.AbelianDeformRosatiProofs

/-! # The Rosati constraint on the line obstruction

The line obstruction determines the Mumford obstruction by the reduced
coproduct. On a lift carrying the generator and its conjugate, the
reduction's Rosati identity confines the line obstruction to the mixed wedge. -/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits GoodReductionJacobian
open scoped TensorProduct MonoidalCategory

namespace HodgeLean.Foundations.Library.Families.AbelianDeformRosati

open AbelianDeformCohomology (structureCech)
open AbelianDeformLine (IdealCechPullback idealCech)

universe u

variable {R R' : Type u} [CommRing R] [CommRing R']
variable {X Y : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of R)}
  {f' : Y ⟶ Spec (CommRingCat.of R')}
  {G : RelativeGroupLaw R f} {G' : RelativeGroupLaw R' f'}

/-- The obstruction of the actual Mumford bundle is the addition pullback of
the line obstruction minus the two projection pullbacks. The representatives
of the line and the bundle may be chosen independently.
Source: G34 v1.5 §2.1 (moduli setting, checked against source). -/
theorem mumford_lift_obstruction_eq_reduced_coproduct
    (S : MumfordThickening f f' G G')
    [IsClosedImmersion S.reduction] [IsClosedImmersion S.productReduction]
    (hI : S.reduction.ker * S.reduction.ker = ⊥)
    (hIP : S.productReduction.ker * S.productReduction.ker = ⊥)
    {K : Y.OrderedAffineCover} {P : (pullback f' f').OrderedAffineCover}
    (hK : ∀ a b, IsAffineOpen (K.U a ⊓ K.U b))
    (D : MumfordCechData S K P) (L : X.Modules) (hL : Scheme.Modules.IsInvertible L)
    (E : LineDefect S.reduction K L)
    (B : LineDefect S.productReduction P (Polarisation.mumfordBundle f G L)) :
    B.obstruction = D.reducedCoproduct E.obstruction :=
  mumford_lift_obstruction_eq_reduced_coproduct_aux
    S hI hIP hK D L hL E B

/-- If the generator and its Rosati conjugate lift on the same deformation,
their reduction's Rosati identity restricts the line obstruction to the mixed
wedge in the closed-fibre coordinates. The distinct character roots are those
of the action in degree one.
Source: G34 v1.5 §2.1 (moduli setting, checked against source). -/
theorem line_lift_obstruction_mem_mixedWedge
    [IsLocalRing R] [IsArtinianRing R]
    {k I : Type u} [Field k] [CharZero k] [AddCommGroup I] [Module k I]
    (A₀ : Over (Spec (CommRingCat.of k))) (K₀ : A₀.left.OrderedAffineCover)
    (S : MumfordThickening f f' G G')
    [IsClosedImmersion S.reduction] [IsClosedImmersion S.productReduction]
    (hI : S.reduction.ker * S.reduction.ker = ⊥)
    (hIP : S.productReduction.ker * S.productReduction.ker = ⊥)
    {K : Y.OrderedAffineCover} {P : (pullback f' f').OrderedAffineCover}
    (hK : ∀ a b, IsAffineOpen (K.U a ⊓ K.U b))
    (D : MumfordCechData S K P) (L : X.Modules) (hL : Scheme.Modules.IsInvertible L)
    (E : LineDefect S.reduction K L)
    (B : LineDefect S.productReduction P (Polarisation.mumfordBundle f G L))
    {Q : (pullback f' f').OrderedAffineCover}
    (hQ : ∀ a b, IsAffineOpen (Q.U a ⊓ Q.U b))
    (j jConj : ReducingEndomorphism S)
    (hRosati : Polarisation.LocIsoOnBase (pullback.fst f f ≫ f)
      ((Scheme.Modules.pullback (onRightFactor f j.original j.original_over)).obj
        (Polarisation.mumfordBundle f G L))
      ((Scheme.Modules.pullback (onLeftFactor f jConj.original jConj.original_over)).obj
        (Polarisation.mumfordBundle f G L)))
    (F : IdealCechPullback S.productReduction S.productReduction
      (onRightFactor f' j.lifted j.lifted_over) P Q)
    (FConj : IdealCechPullback S.productReduction S.productReduction
      (onLeftFactor f' jConj.lifted jConj.lifted_over) P Q)
    (U : (structureCech A₀ K₀).homology 1 →ₗ[k] (structureCech A₀ K₀).homology 1)
    (leftRoot rightRoot : k) (hne : leftRoot ≠ rightRoot)
    (hquad : ∀ w, U (U w) = (leftRoot + rightRoot) • U w - (leftRoot * rightRoot) • w)
    (T : RosatiCechCoordinates (I := I) (C := (idealCech S.reduction K).homology 2)
      (P := (idealCech S.productReduction P).homology 2)
      (Q := (idealCech S.productReduction Q).homology 2)
      U (leftRoot + rightRoot) D.reducedCoproduct (F.onH 2) (FConj.onH 2)) :
    T.line E.obstruction ∈ mixedWedge U leftRoot rightRoot :=
  line_lift_obstruction_mem_mixedWedge_aux
    A₀ K₀ S hI hIP hK D L hL E B hQ j jConj hRosati F FConj U leftRoot rightRoot hne hquad T

#print axioms mumford_lift_obstruction_eq_reduced_coproduct
#print axioms line_lift_obstruction_mem_mixedWedge

end HodgeLean.Foundations.Library.Families.AbelianDeformRosati
