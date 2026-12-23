module

public import HodgeLean.Foundations.Library.Families.AbelianDeformCohomologyDefs
public import HodgeLean.Foundations.Library.Families.AbelianDeformLineDefs
public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_PolarisationRosati
public import Mathlib.LinearAlgebra.ExteriorPower.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Map

/-! The affine Čech data used to compare the line and its Mumford bundle. -/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits GoodReductionJacobian
open scoped TensorProduct MonoidalCategory

namespace HodgeLean.Foundations.Library.Families.AbelianDeformRosati

open AbelianDeformLine (IdealCechPullback LiftedTransitions idealCech)
open AbelianDeformCohomology (alternatingTensor)

universe u

variable {R R' : Type u} [CommRing R] [CommRing R']
variable {X Y : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of R)}
  {f' : Y ⟶ Spec (CommRingCat.of R')}

/-- A marked reduction of relative group schemes with compatible addition.
Source: G34 v1.5 §2.1 (moduli setting, checked against source). -/
structure MumfordThickening (f : X ⟶ Spec (CommRingCat.of R))
    (f' : Y ⟶ Spec (CommRingCat.of R')) (G : RelativeGroupLaw R f)
    (G' : RelativeGroupLaw R' f') where
  base : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of R')
  reduction : X ⟶ Y
  cartesian : IsPullback reduction f f' base
  add_commutes :
    pullback.map f f f' f' reduction reduction base cartesian.w.symm cartesian.w.symm ≫
      Polarisation.addMor f' G' = Polarisation.addMor f G ≫ reduction

variable {G : RelativeGroupLaw R f} {G' : RelativeGroupLaw R' f'}

/-- Reduction of the fibre square uses the same marking in both factors.
Source: G34 v1.5 §2.1 (moduli setting, checked against source). -/
abbrev MumfordThickening.productReduction (S : MumfordThickening f f' G G') :
    pullback f f ⟶ pullback f' f' :=
  pullback.map f f f' f' S.reduction S.reduction S.base S.cartesian.w.symm S.cartesian.w.symm

/-- The three pullbacks of ideal cochains used in the Mumford bundle formula.
Source: G34 v1.5 §2.1 (moduli setting, checked against source). -/
structure MumfordCechData (S : MumfordThickening f f' G G')
    (K : Y.OrderedAffineCover) (P : (pullback f' f').OrderedAffineCover) where
  affinePairs : ∀ a b, IsAffineOpen (P.U a ⊓ P.U b)
  addition : IdealCechPullback S.reduction S.productReduction (Polarisation.addMor f' G') K P
  firstProjection : IdealCechPullback S.reduction S.productReduction (pullback.fst f' f') K P
  secondProjection : IdealCechPullback S.reduction S.productReduction (pullback.snd f' f') K P

/-- Subtract the two projection pullbacks from the addition pullback on ideal cohomology.
Source: G34 v1.5 §2.1 (moduli setting, checked against source). -/
def MumfordCechData.reducedCoproduct {S : MumfordThickening f f' G G'}
    {K : Y.OrderedAffineCover} {P : (pullback f' f').OrderedAffineCover}
    (D : MumfordCechData S K P) :
    (idealCech S.reduction K).homology 2 →ₗ[ℤ] (idealCech S.productReduction P).homology 2 :=
  D.addition.onH 2 - D.firstProjection.onH 2 - D.secondProjection.onH 2

/-- A line's obstruction representative in the chosen ideal-section Čech complex.
Source: G34 v1.5 §2.1 (moduli setting, checked against source). -/
structure LineDefect (i : X ⟶ Y) (K : Y.OrderedAffineCover) (L : X.Modules) where
  cocycle : Scheme.Modules.UnitCocycle (fun a => i ⁻¹ᵁ K.U a)
  presentsLine : Nonempty (Scheme.Modules.glueOfCocycle cocycle ≅ L)
  transitions : LiftedTransitions i K cocycle
  cycle : (idealCech i K).cycles 2
  represents : transitions.RepresentsDefect cycle

/-- The class of the representative in degree-two ideal cohomology.
Source: G34 v1.5 §2.1 (moduli setting, checked against source). -/
abbrev LineDefect.obstruction {i : X ⟶ Y} {K : Y.OrderedAffineCover} {L : X.Modules}
    (D : LineDefect i K L) : (idealCech i K).homology 2 :=
  ((idealCech i K).homologyπ 2).hom D.cycle

/-- A relative endomorphism and its lift on the given marking.
Source: G34 v1.5 §2.1 (moduli setting, checked against source). -/
structure ReducingEndomorphism (S : MumfordThickening f f' G G') where
  original : X ⟶ X
  original_over : original ≫ f = f
  lifted : Y ⟶ Y
  lifted_over : lifted ≫ f' = f'
  reduces : S.reduction ≫ lifted = original ≫ S.reduction

/-- Apply a relative endomorphism to the right factor. This is the map used by
the first pullback in the port's Rosati identity.
Source: G34 v1.5 §2.1 (moduli setting, checked against source). -/
def onRightFactor (f : X ⟶ Spec (CommRingCat.of R)) (j : X ⟶ X) (hj : j ≫ f = f) :
    pullback f f ⟶ pullback f f :=
  pullback.lift (pullback.fst f f) (pullback.snd f f ≫ j)
    (by rw [Category.assoc, hj]; exact pullback.condition)

/-- Apply a relative endomorphism to the left factor. This is the map used by
the conjugate pullback in the port's Rosati identity.
Source: G34 v1.5 §2.1 (moduli setting, checked against source). -/
def onLeftFactor (f : X ⟶ Spec (CommRingCat.of R)) (j : X ⟶ X) (hj : j ≫ f = f) :
    pullback f f ⟶ pullback f f :=
  pullback.lift (pullback.fst f f ≫ j) (pullback.snd f f)
    (by rw [Category.assoc, hj]; exact pullback.condition)

/-- The span of wedges with one vector of each character, tensored with the small ideal.
Source: G34 v1.5 §2.1 (moduli setting, checked against source). -/
def mixedWedge {k W I : Type u} [Field k] [AddCommGroup W] [Module k W]
    [AddCommGroup I] [Module k I] (U : W →ₗ[k] W) (leftRoot rightRoot : k) :
    Submodule k ((⋀[k]^2 W) ⊗[k] I) :=
  Submodule.span k {z | ∃ (x y : W) (t : I), U x = leftRoot • x ∧ U y = rightRoot • y ∧
    z = exteriorPower.ιMulti k 2 ![x, y] ⊗ₜ[k] t}

/-- The degree-two ideal comparison on the line and the mixed Künneth coordinates
on the product and its common refinement. Each identity compares maps on all
classes. The right pullback acts on the second tensorand, and the conjugate
left pullback acts on the first.
Source: G34 v1.5 §2.1 (moduli setting, checked against source). -/
structure RosatiCechCoordinates {k W I : Type u} [Field k]
    [AddCommGroup W] [Module k W] [AddCommGroup I] [Module k I]
    {C P Q : ModuleCat.{u} ℤ}
    (U : W →ₗ[k] W) (trace : k) (coproduct : C →ₗ[ℤ] P) (right left : P →ₗ[ℤ] Q) where
  line : C ≃ₗ[ℤ] (⋀[k]^2 W) ⊗[k] I
  product : P →ₗ[ℤ] (W ⊗[k] W) ⊗[k] I
  refinement : Q →ₗ[ℤ] (W ⊗[k] W) ⊗[k] I
  alternating : (⋀[k]^2 W) →ₗ[k] W ⊗[k] W
  alternating_on_wedge : ∀ x y, alternating (exteriorPower.ιMulti k 2 ![x, y]) =
    alternatingTensor (k := k) x y
  coproduct_commutes : ∀ z, product (coproduct z) =
    TensorProduct.map alternating LinearMap.id (line z)
  right_commutes : ∀ z, refinement (right z) =
    TensorProduct.map (TensorProduct.map LinearMap.id U) LinearMap.id (product z)
  left_commutes : ∀ z, refinement (left z) =
    TensorProduct.map (TensorProduct.map (trace • LinearMap.id - U) LinearMap.id) LinearMap.id
      (product z)

#print axioms MumfordThickening.productReduction
#print axioms MumfordCechData.reducedCoproduct
#print axioms LineDefect.obstruction
#print axioms onRightFactor
#print axioms onLeftFactor
#print axioms mixedWedge

end HodgeLean.Foundations.Library.Families.AbelianDeformRosati
