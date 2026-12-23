module

public import HodgeLean.Foundations.Library.Families.AbelianDeformRosatiCoordinatesSteps
import all HodgeLean.Foundations.Library.Families.AbelianDeformRosatiCoordinatesStepsProofs
import all HodgeLean.Foundations.Library.Families.AbelianDeformRosatiCoordinatesCupLinePieces

/-! Body for piece 17b with the line normalization (producer N1 of unit 17). The Rosati
Čech coordinates of the marked twist exist with a line coordinate that sends the class of an
ideal 2-cycle whose components are `l_s · a`, with `l_s` a lift of the closed-fibre cup
component `x_{s₀s₁} · y_{s₁s₂}`, to `[x] ∧ [y] ⊗ a`. The coordinates and the normalization
come from `rosatiCechCoordinates_markedTwist_idealFields_cup_step`
(`AbelianDeformRosatiCoordinatesCupLinePieces.lean`), with the alternating coordinate
`wedgeTensorMap` of piece 17b (`AbelianDeformRosatiCoordinatesStepsProofs.lean`). -/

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

/-- Body of `exists_rosatiCechCoordinates_markedTwist_cupLine`. -/
theorem exists_rosatiCechCoordinates_markedTwist_cupLine_aux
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
            ((structureCech P.fibre P.cover).homologyπ 1).hom y] ⊗ₜ[k] a := by
  let _ : Module k (RingHom.ker (π : R' →+* R)) := Module.compHom _ (algebraMap k R')
  obtain ⟨line, product, refinement, hcop, hright, hleft, hline⟩ :=
    rosatiCechCoordinates_markedTwist_idealFields_cup_step π ρ hπ hsmall f j hj P hcomm A B G
      G' hadd₀ hadd D₉ jLift jConj hjLift b hjConj Pj Pconj (wedgeTensorMap _)
      wedgeTensorMap_ιMulti
  exact ⟨⟨line, product, refinement, wedgeTensorMap _, wedgeTensorMap_ιMulti, hcop, hright,
    hleft⟩, hline⟩

end HodgeLean.Foundations.Library.Families.AbelianDeformTwistHandoff
