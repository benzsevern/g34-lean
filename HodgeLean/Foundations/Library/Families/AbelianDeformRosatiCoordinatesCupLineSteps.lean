module

public import HodgeLean.Foundations.Library.Families.AbelianDeformRosatiCoordinatesCupLineStepsProofs

/-! Piece 17b with the line normalization (producer N1 of unit 17). For a small extension
with a marked smooth lift, the Rosati Čech coordinates of the marked twist exist with a line
coordinate normalized on lifted cup cocycles: it sends the class of an ideal 2-cycle whose
components are `l_s · a`, with `l_s` a lift of the closed-fibre cup component
`x_{s₀s₁} · y_{s₁s₂}`, to `[x] ∧ [y] ⊗ a`. This is the hypothesis `hline` of
`line_logDerivative_eq_wedgeTwist` (piece 17c) at the coordinates' own line. Consumer:
`line_logDerivative_twist_coordinates_aux` (`AbelianDeformTwistHandoffProofs.lean`, unit 17),
as the hypothesis `hN1` of `logDerivative_twist_coordinates_of_normalized_check`
(`AbelianDeformTwistLineStepsOpenChecks.lean`).

Not claimed: the twist coordinate and its normalization (producer N2, unit 16), and any
normalization of the product or refinement coordinates beyond the three identities of
`RosatiCechCoordinates`. The pinned `exists_rosatiCechCoordinates_markedTwist` is unchanged;
the statement here implies it. -/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits GoodReductionJacobian
open scoped TensorProduct CategoryTheory.MonObj
open Stacks.CategoryTheory.CechComplex (inter)

namespace HodgeLean.Foundations.Library.Families.AbelianDeformTwistHandoff

open AbelianDeformCohomology (structureCech structureSections cupComponent)
open AbelianDeformGluing (LiftAtlas MarkedSmoothLift)
open AbelianDeformLine (idealCech idealPresheaf IdealCechPullback)
open AbelianDeformLineTwist (LiftCover)
open AbelianDeformRosati (MumfordCechData ReducingEndomorphism
  RosatiCechCoordinates onLeftFactor onRightFactor)

universe u

local notation "σ[" π "]" => Spec.map (CommRingCat.ofHom π)
local notation "cechπ" => Stacks.CategoryTheory.CechComplex.π
local notation "sectionAlg" => Scheme.TwoAffineOpenCover.algebraOfHom
local notation "front[" a "," b "]" =>
  Fin.castLE (Nat.succ_le_succ (Nat.le_add_right a b))
local notation "back[" a "," b "]" =>
  fun i : Fin (b + 1) => Fin.cast (Eq.symm (Nat.add_assoc a b 1)) (Fin.natAdd a i)

variable {k R' R : Type u} [Field k] [CommRing R'] [CommRing R] [Algebra k R'] [Algebra k R]

/-- Piece 17b with the line normalization. For a small extension with a marked smooth lift,
the ideal's degree-two Čech cohomology on the lift's cover has Rosati coordinates (as in
`exists_rosatiCechCoordinates_markedTwist`) whose line coordinate sends the class of an ideal
2-cycle `w` with components `l_s · a` to `[x] ∧ [y] ⊗ a`, whenever each `l_s` restricts on
the closed fibre to the cup component `x_{s₀s₁} · y_{s₁s₂}` of two closed-fibre 1-cycles
`x` and `y`. The binders `hle` are inclusions of opens that always hold; they are quantified
so that the statement needs no proof terms. Consumer: `line_logDerivative_twist_coordinates_aux`
(`AbelianDeformTwistHandoffProofs.lean`, unit 17), as `hN1` in
`logDerivative_twist_coordinates_of_normalized_check`, then `hline` of
`line_logDerivative_eq_wedgeTwist` at `line := T₉.line`.
TeX anchor: G34 v1.5, Theorem `thm:transfer` (TeX l.364-371; the deformation of the fibres
over the ball, l.368-371), whose deformation input this line coordinate serves, and Lemma
`lem:locus` (TeX l.352-354; the exterior power of `R¹f_*ℚ` inside `R^{2n}f_*ℚ`, whose degree-two
analogue for the structure sheaf is the cup identification used here); checked against source.
The paper does not spell out the Čech normalization.
Source: G34 v1.5, §2.1 `subsec:moduli` (TeX l.149) and Theorem `thm:transfer`
(TeX l.364-371), whose deformation input uses these coordinates (locations checked against
source); Conrad, *Abelian Varieties*
(2015), §5.1, Proposition 5.1.1 and Theorem 5.1.2 (cup identifies degree two with the
exterior square; checked against source, as at `abelian_H2_eq_exteriorSquare_H1`). -/
theorem exists_rosatiCechCoordinates_markedTwist_cupLine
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
    ∃ T₉ : RosatiCechCoordinates (I := RingHom.ker (π : R' →+* R))
        (C := (idealCech L.reduction B.cover).homology 2)
        (P := (idealCech (markedTwistMumfordThickening L G G' hadd).productReduction
          Kprod).homology 2)
        (Q := (idealCech (markedTwistMumfordThickening L G G' hadd).productReduction
          Kref).homology 2)
        P.U (b : k) D₉.reducedCoproduct (Pj.onH 2) (Pconj.onH 2),
      ∀ (x y : (structureCech P.fibre P.cover).cycles 1) (a : RingHom.ker (π : R' →+* R))
        (w : (idealCech L.reduction B.cover).cycles 2)
        (l : ∀ s : Fin 3 → P.cover.ι, Γ(L.Y, inter B.cover.U (P.index ∘ s)))
        (hle : ∀ s : Fin 3 → P.cover.ι,
          inter P.cover.U s ≤ (P.reduction ≫ L.reduction) ⁻¹ᵁ inter B.cover.U (P.index ∘ s)),
        (∀ s, ((P.reduction ≫ L.reduction).appLE (inter B.cover.U (P.index ∘ s))
            (inter P.cover.U s) (hle s)).hom (l s) =
          cupComponent (X := P.fibre) (K := P.cover) (a := 1) (b := 1) s
            ((cechπ P.cover.U (structureSections P.fibre) 1 (s ∘ front[1, 1])).hom
              (((structureCech P.fibre P.cover).iCycles 1).hom x))
            ((cechπ P.cover.U (structureSections P.fibre) 1 (s ∘ back[1, 1])).hom
              (((structureCech P.fibre P.cover).iCycles 1).hom y))) →
        (∀ s, ((cechπ B.cover.U (idealPresheaf L.reduction) 2 (P.index ∘ s)).hom
            (((idealCech L.reduction B.cover).iCycles 2).hom w)).val =
          letI := sectionAlg L.g (inter B.cover.U (P.index ∘ s))
          l s * algebraMap R' Γ(L.Y, inter B.cover.U (P.index ∘ s)) (a : R')) →
        T₉.line (((idealCech L.reduction B.cover).homologyπ 2).hom w) =
          exteriorPower.ιMulti k 2 ![((structureCech P.fibre P.cover).homologyπ 1).hom x,
            ((structureCech P.fibre P.cover).homologyπ 1).hom y] ⊗ₜ[k] a :=
  exists_rosatiCechCoordinates_markedTwist_cupLine_aux π ρ hπ hsmall f j hj P hcomm A B G G'
    hadd₀ hadd D₉ jLift jConj hjLift b hjConj Pj Pconj

#print axioms exists_rosatiCechCoordinates_markedTwist_cupLine

end HodgeLean.Foundations.Library.Families.AbelianDeformTwistHandoff
