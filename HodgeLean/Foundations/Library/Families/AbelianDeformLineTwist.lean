module

public import HodgeLean.Foundations.Library.Families.AbelianDeformLineTwistProofs

/-!
# Change of a line obstruction under a scheme twist

On a shared affine refinement, a marked change of the chart maps compares the
two line obstructions in the ideal-section Čech complexes. The formula supplies
the implication from a cancelling logarithmic derivative to a vanishing class.
-/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory
open Stacks.CategoryTheory.CechComplex (inter)

namespace HodgeLean.Foundations.Library.Families.AbelianDeformLineTwist

open AbelianDeformGluing (LiftAtlas MarkedSmoothLift derivationCech)
open AbelianDeformLine (LiftedTransitions idealCech)

universe u

/-- On the shared affine refinement, twisting the marked scheme lift adds the class
of `D₀₁(g₁₂)/g₁₂` to the old line obstruction transported into the new ideal complex.
Here the twisted ring transition is the old one plus the derivation and the
line defect is the triple product with the direct transition inverted.
Source: G34 v1.5 §2.1 (moduli setting, checked against source). -/
theorem line_lift_obstruction_twist
    {R' R : Type u} [CommRing R'] [CommRing R] (π : R' →+* R)
    (hπ : Function.Surjective π) (hI : RingHom.ker π * RingHom.ker π = ⊥)
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R))
    {K : X.OrderedAffineCover} (A : LiftAtlas π f K)
    (hAff : ∀ {n : ℕ} (s : Fin (n + 1) → K.ι), IsAffineOpen (inter K.U s))
    (e e' : A.Transitions)
    (z : (derivationCech (f ≫ Spec.map (CommRingCat.ofHom π)) (RingHom.ker π) K).cycles 1)
    (htwist : e.ChangesBy e' z)
    {L L' : MarkedSmoothLift f π} (B : LiftCover A L) (B' : LiftCover A L')
    (hB : B.Realizes e) (hB' : B'.Realizes e')
    (g : Scheme.Modules.UnitCocycle K.U)
    (b : LiftedTransitions L.reduction B.cover (B.lineCocycle g))
    (b' : LiftedTransitions L'.reduction B'.cover (B'.lineCocycle g))
    (w : (idealCech L.reduction B.cover).cycles 2)
    (w' : (idealCech L'.reduction B'.cover).cycles 2)
    (hw : b.RepresentsDefect w) (hw' : b'.RepresentsDefect w') :
    let C := idealCech L.reduction B.cover
    let C' := idealCech L'.reduction B'.cover
    ∃ (F : C ≅ C') (δ : C'.cycles 2),
      B.PreservesIdealSections B' F.hom ∧
      B'.RepresentsLogDerivative (fun s => hAff s) g z δ ∧
      (C'.homologyπ 2).hom w' =
        (HomologicalComplex.homologyMap (K := C) (L := C') F.hom 2).hom ((C.homologyπ 2).hom w) +
          (C'.homologyπ 2).hom δ :=
  line_lift_obstruction_twist_aux π hπ hI f A hAff e e' z htwist B B' hB hB' g b b' w w' hw hw'

#print axioms line_lift_obstruction_twist

end HodgeLean.Foundations.Library.Families.AbelianDeformLineTwist
