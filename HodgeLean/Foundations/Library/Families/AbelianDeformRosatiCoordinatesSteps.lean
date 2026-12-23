module

public import HodgeLean.Foundations.Library.Families.AbelianDeformRosatiCoordinatesStepsProofs

/-! Rosati Čech coordinates for the marked twist. The statement produces the
degree-two line coordinate, the product and refinement coordinates and the
alternating inclusion for the ideal of a small extension, on the lift's cover,
the product cover and its refinement. It is the producer for the coordinates that
the compatible twist coordinates of unit 17 take as input. It does not produce the
degree-one twist coordinates or the logarithmic-derivative identity. -/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits GoodReductionJacobian
open scoped TensorProduct CategoryTheory.MonObj

namespace HodgeLean.Foundations.Library.Families.AbelianDeformTwistHandoff

open AbelianDeformGluing (LiftAtlas MarkedSmoothLift)
open AbelianDeformLine (idealCech IdealCechPullback)
open AbelianDeformLineTwist (LiftCover)
open AbelianDeformRosati (MumfordCechData ReducingEndomorphism
  RosatiCechCoordinates onLeftFactor onRightFactor)

universe u

local notation "σ[" π "]" => Spec.map (CommRingCat.ofHom π)

variable {k R' R : Type u} [Field k] [CommRing R'] [CommRing R] [Algebra k R'] [Algebra k R]

/-- For a small extension with a marked smooth lift, the ideal's degree-two Čech cohomology on the
lift's cover has Rosati coordinates. The line coordinate goes to the exterior square of the closed
fibre's degree-one structure sheaf cohomology, tensored with the ideal. The product and refinement
coordinates are the mixed Künneth component on the product thickening. The right pullback by the
lifted endomorphism acts by the generator's action `P.U` on the second factor, and the left pullback
by the lifted `b - j` acts by `b - P.U` on the first factor. Source: G34 v1.5, §2.1 `subsec:moduli`
(TeX l.149) and Theorem `thm:transfer` (TeX l.364-371), whose deformation input uses these
coordinates (locations checked against source); Conrad, *Abelian Varieties* (2015), §5.1,
Proposition 5.1.1 and Theorem 5.1.2 (as cited at `abelian_H2_eq_exteriorSquare_H1`, checked against
source there); Consumer: `exists_compatible_twist_coordinates_aux`
(`AbelianDeformTwistHandoffProofs.lean`, unit 17). -/
theorem exists_rosatiCechCoordinates_markedTwist
    [CharZero k] (π : R' →ₐ[k] R) (ρ : R →ₐ[k] k) (hπ : Function.Surjective π)
    (hsmall : RingHom.ker (π : R' →+* R) * RingHom.ker (ρ.comp π : R' →+* k) = ⊥)
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)) [Smooth f] [IsProper f] [GeometricallyIntegral f]
    (j : X ⟶ X) (hj : j ≫ f = f) {K : X.OrderedAffineCover}
    (P : TwistClosedFibre (ρ : R →+* k) f j K) (hcomm : P.group.IsCommutative)
    (A : LiftAtlas (π : R' →+* R) f K) {L : MarkedSmoothLift f (π : R' →+* R)} (B : LiftCover A L)
    (G : RelativeGroupLaw R f) (G' : RelativeGroupLaw R' L.g)
    (hadd₀ : pullback.map P.fibre.hom P.fibre.hom f f P.reduction P.reduction
        σ[(ρ : R →+* k)] P.square.w.symm P.square.w.symm ≫
        Polarisation.addMor f G = Polarisation.addMor P.fibre.hom P.group ≫ P.reduction)
    (hadd : pullback.map f f L.g L.g L.reduction L.reduction
        σ[(π : R' →+* R)] L.pullback.w.symm L.pullback.w.symm ≫
        Polarisation.addMor L.g G' = Polarisation.addMor f G ≫ L.reduction)
    {Kprod Kref : (pullback L.g L.g).OrderedAffineCover}
    (D₉ : MumfordCechData (markedTwistMumfordThickening L G G' hadd) B.cover Kprod)
    (jLift jConj : ReducingEndomorphism (markedTwistMumfordThickening L G G' hadd))
    (hjLift : jLift.original = j) (b : ℤ)
    (hjConj :
      letI := G.grpObjOverMk
      jConj.original = ((𝟙 (Over.mk f)) ^ b * (Over.homMk j hj)⁻¹).left)
    (Pj : IdealCechPullback (markedTwistMumfordThickening L G G' hadd).productReduction
      (markedTwistMumfordThickening L G G' hadd).productReduction
      (onRightFactor L.g jLift.lifted jLift.lifted_over) Kprod Kref)
    (Pconj : IdealCechPullback (markedTwistMumfordThickening L G G' hadd).productReduction
      (markedTwistMumfordThickening L G G' hadd).productReduction
      (onLeftFactor L.g jConj.lifted jConj.lifted_over) Kprod Kref) :
    letI : Module k (RingHom.ker (π : R' →+* R)) := Module.compHom _ (algebraMap k R')
    let M := idealCech L.reduction B.cover
    let S := markedTwistMumfordThickening L G G' hadd
    Nonempty (RosatiCechCoordinates (I := RingHom.ker (π : R' →+* R))
      (C := M.homology 2) (P := (idealCech S.productReduction Kprod).homology 2)
      (Q := (idealCech S.productReduction Kref).homology 2)
      P.U (b : k) D₉.reducedCoproduct (Pj.onH 2) (Pconj.onH 2)) :=
  exists_rosatiCechCoordinates_markedTwist_aux π ρ hπ hsmall f j hj P hcomm A B G G' hadd₀ hadd
    D₉ jLift jConj hjLift b hjConj Pj Pconj

#print axioms exists_rosatiCechCoordinates_markedTwist

end HodgeLean.Foundations.Library.Families.AbelianDeformTwistHandoff
