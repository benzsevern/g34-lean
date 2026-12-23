module

public import HodgeLean.Foundations.Library.Families.AbelianDeformGluingProofs

/-!
# Čech gluing for marked smooth lifts

The triple-composite defect gives the obstruction class for the existence of a
marked smooth lift. A degree-one cohomology class changes the reducing transition
maps by an actual cocycle and produces a marked lift obtained with the new maps.
-/

public section

open AlgebraicGeometry CategoryTheory

namespace HodgeLean.Foundations.Library.Families.AbelianDeformGluing

universe u

/-- A finite affine atlas with smooth lifted charts and reducing overlap
identifications, assembled from the local affine lifting results.
Source: G34 v1.5 §2.1 (moduli setting, checked against source) (affine assembly). -/
theorem exists_liftAtlas_transitions_of_squareZero
    {R' R : Type u} [CommRing R'] [CommRing R] (π : R' →+* R)
    (hπ : Function.Surjective π) (hI : RingHom.ker π * RingHom.ker π = ⊥)
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R))
    [Smooth f] [IsSeparated f] [QuasiCompact f] :
    ∃ (K : X.OrderedAffineCover) (A : LiftAtlas π f K), Nonempty A.Transitions :=
  exists_liftAtlas_transitions_of_squareZero_aux π hπ hI f

/-- The triple-overlap defect has a degree-two representative, and its class vanishes
exactly when the atlas has a descent cocycle realized by a marked smooth lift.
A marked smooth lift also implies vanishing.
Source: G34 v1.5 §2.1 (moduli setting, checked against source). -/
theorem smooth_lift_obstruction_eq_zero_iff
    {R' R : Type u} [CommRing R'] [CommRing R] (π : R' →+* R)
    (hπ : Function.Surjective π)
    (hI : RingHom.ker π * RingHom.ker π = ⊥)
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)) [Smooth f] [IsSeparated f]
    {K : X.OrderedAffineCover} (A : LiftAtlas π f K) (e : A.Transitions) :
    let C := derivationCech (f ≫ Spec.map (CommRingCat.ofHom π)) (RingHom.ker π) K
    ∃ z : C.cycles 2, e.RepresentsDefect z ∧
      ((C.homologyπ 2).hom z = 0 ↔
        ∃ (e' : A.Transitions) (L : MarkedSmoothLift f π), e'.IsCocycle ∧ e'.Realizes L) ∧
      (Nonempty (MarkedSmoothLift f π) → (C.homologyπ 2).hom z = 0) :=
  smooth_lift_obstruction_eq_zero_iff_aux π hπ hI f A e

/-- Add a representative of a specified degree-one class to the overlap maps of
an existing descent cocycle, with a marked smooth lift realizing the new maps.
Source: G34 v1.5 §2.1 (moduli setting, checked against source). -/
theorem smooth_lift_twist_by_H1
    {R' R : Type u} [CommRing R'] [CommRing R] (π : R' →+* R)
    (hπ : Function.Surjective π)
    (hI : RingHom.ker π * RingHom.ker π = ⊥)
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)) [Smooth f] [IsSeparated f]
    {K : X.OrderedAffineCover} (A : LiftAtlas π f K) (e : A.Transitions) (he : e.IsCocycle)
    (ξ : (derivationCech (f ≫ Spec.map (CommRingCat.ofHom π)) (RingHom.ker π) K).homology 1) :
    let C := derivationCech (f ≫ Spec.map (CommRingCat.ofHom π)) (RingHom.ker π) K
    ∃ (z : C.cycles 1) (e' : A.Transitions) (Y : MarkedSmoothLift f π),
      (C.homologyπ 1).hom z = ξ ∧ e.ChangesBy e' z ∧ e'.IsCocycle ∧ e'.Realizes Y :=
  smooth_lift_twist_by_H1_aux π hπ hI f A e he ξ

#print axioms exists_liftAtlas_transitions_of_squareZero
#print axioms smooth_lift_obstruction_eq_zero_iff
#print axioms smooth_lift_twist_by_H1

end HodgeLean.Foundations.Library.Families.AbelianDeformGluing
